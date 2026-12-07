import Lean
import Lean.Compiler.LCNF.EmitC
import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.IR.Codec
import LeanNative.IR.Bridge
import LeanNative.Transform.EqSat
import LeanNative.Transform.LoopVectorizeOpt
import LeanNative.Transform.Plugins
import LeanNative.Backend.LLVM
import LeanNative.Backend.FastCheck
import LeanNative.Driver.BuildExeHelpers
import LeanNative.Driver.BackendMode
import LeanNative.Driver.HybridFallback

set_option autoImplicit true

namespace LeanNative.IR

open Lean
open Lean.Compiler.LCNF

/-- Decide whether native executable linking uses standalone static `libleanrt.a` + `libInit.a` (`true`)
    or shared `libleanshared` (`false`), failing closed when `--standalone` is explicitly requested
    alongside `--dynamic-runtime`, on Darwin, or when static runtime archives are missing. -/
def resolveStandaloneLinkMode (isDarwin forceStandalone forceDynamic hasStaticLeanRt hasStaticInit : Bool) :
    Except String Bool :=
  if forceStandalone && forceDynamic then
    .error "[lean-native] conflicting flags: `--standalone` and `--dynamic-runtime` cannot be combined"
  else if forceStandalone && isDarwin then
    .error "[lean-native] `--standalone` static runtime linking is not supported on Darwin targets"
  else if forceStandalone && (!hasStaticLeanRt || !hasStaticInit) then
    .error "[lean-native] `--standalone` requested, but static Lean runtime archives (`libleanrt.a`, `libInit.a`) are missing"
  else
    .ok (!isDarwin && !forceDynamic && hasStaticLeanRt && hasStaticInit)

/-- Resolve the Lean 4.36 sysroot path reliably even when `lean` is not on `PATH`.
    When running inside the `lean` binary itself (e.g. an `#eval` during a sandboxed module build
    with a cleared environment), the sysroot is the parent of the running executable's `bin/`. -/
def resolveLeanSysroot : IO System.FilePath := do
  if let some envRoot ← IO.getEnv "LEAN_SYSROOT" then
    if !envRoot.isEmpty then
      return System.FilePath.mk envRoot
  try
    let app ← IO.appPath
    if app.fileStem == some "lean" then
      if let some root := app.parent.bind (·.parent) then
        if ← (root / "lib" / "lean" / "Init.olean").pathExists then
          return root
  catch _ => pure ()
  try
    Lean.findSysroot
  catch _ =>
    let home := (← IO.getEnv "HOME").getD ""
    let candidates := [
      s!"{home}/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/sandboxed-node/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/sandboxed-node/caches/elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.36.0"
    ]
    for c in candidates do
      let p := System.FilePath.mk c
      if ← p.pathExists then
        return p
    return System.FilePath.mk "/var/lib/sandboxed-node/.elan/toolchains/leanprover--lean4---v4.36.0"

/-- When `filePath` (e.g., `SnarkFast/Kernels.lean`) is an umbrella module that re-exports
    domain submodules in `<filePath_without_.lean>/<Sub>.lean` (`Field`, `Ntt`, `Hashes`, `Pcs`),
    inline those local submodule sources (stripping their `import ` headers) so `Lean.Elab.runFrontend`
    elaborates all `@[export]` kernels in a single local LCNF unit. -/
private def expandUmbrellaSubmodules (filePath : String) (raw : String) : IO String := do
  if (System.FilePath.mk filePath).extension != some "lean" then return raw
  let subDir := System.FilePath.mk ((filePath.dropEnd 5).toString)
  if !(← subDir.pathExists) then return raw
  let stem := subDir.fileName.getD ""
  let mut outLines : Array String := #[]
  for line in raw.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if trimmed.startsWith "import " then
      let modPath := (trimmed.drop 7).trimAscii.toString
      let parts := modPath.splitOn "."
      match parts.reverse with
      | leaf :: parent :: _ =>
        let candPath := subDir / s!"{leaf}.lean"
        if parent == stem && (← candPath.pathExists) then
          let subRaw ← IO.FS.readFile candPath
          for subLine in subRaw.splitOn "\n" do
            if !subLine.trimAscii.toString.startsWith "import " then
              outLines := outLines.push subLine
        else
          outLines := outLines.push line
      | _ => outLines := outLines.push line
    else
      outLines := outLines.push line
  return String.intercalate "\n" outLines.toList

/-- Run `Lean.Elab.runFrontend` on `filePath` and execute `act` inside `CoreM`.
    Automatically includes `.lake/build/lib/lean` (populated by `turbo-lean build`'s
    transactional module-DAG publisher) and `build/olean` in the Lean search path. -/
def withElaboratedFrontend {α : Type} (filePath : String) (modName : Lean.Name) (act : Lean.CoreM α) : IO α := do
  let mut extraPaths : Lean.SearchPath := []
  for cand in [".lake/build/lib/lean", "build/olean"] do
    let p := System.FilePath.mk cand
    if ← p.pathExists then
      extraPaths := extraPaths ++ [p]
  Lean.initSearchPath (← resolveLeanSysroot) extraPaths
  let rawInput ← IO.FS.readFile filePath
  let input ← expandUmbrellaSubmodules filePath rawInput
  let opts : Lean.Options := {}
  let some env ← Lean.Elab.runFrontend input opts filePath modName
    | throw <| IO.userError s!"Elaboration failed for {filePath}"
  let coreCtx : Lean.Core.Context := { fileName := filePath, fileMap := filePath.toFileMap, options := opts }
  Prod.fst <$> act.toIO coreCtx { env := env }

private partial def collectWitnessCodeTypeExprs (acc : List Lean.Expr)
    (code : Lean.Compiler.LCNF.Code .impure) : List Lean.Expr :=
  let addExpr (xs : List Lean.Expr) (e : Lean.Expr) := if xs.contains e then xs else xs ++ [e]
  match code with
  | .let decl k => collectWitnessCodeTypeExprs (addExpr acc decl.type) k
  | .jp decl k | .fun decl k _ =>
    let acc1 := decl.params.foldl (fun a p => addExpr a p.type) (addExpr acc decl.type)
    collectWitnessCodeTypeExprs (collectWitnessCodeTypeExprs acc1 decl.value) k
  | .cases c =>
    c.alts.foldl (fun a alt =>
      let a1 := match alt with
        | .alt _ ps _ _ => ps.foldl (fun s p => addExpr s p.type) a
        | _ => a
      collectWitnessCodeTypeExprs a1 alt.getCode) (addExpr acc c.resultType)
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectWitnessCodeTypeExprs acc k
  | .jmp _ _ | .return _ | .unreach _ => acc

private partial def collectWitnessCodeCtorsAndCallees (ctors callees : List Lean.Name)
    (code : Lean.Compiler.LCNF.Code .impure) : List Lean.Name × List Lean.Name :=
  let add (xs : List Lean.Name) (n : Lean.Name) := if xs.contains n then xs else xs ++ [n]
  let onLv (cs fs : List Lean.Name) (lv : Lean.Compiler.LCNF.LetValue .impure) :=
    match lv with
    | .ctor info _ _ | .reuse _ info _ _ _ => (add cs info.name, fs)
    | .fap fn _ _ | .pap fn _ _ => (cs, add fs fn)
    | _ => (cs, fs)
  match code with
  | .let decl k =>
    let (c1, f1) := onLv ctors callees decl.value
    collectWitnessCodeCtorsAndCallees c1 f1 k
  | .jp decl k | .fun decl k _ =>
    let (c1, f1) := collectWitnessCodeCtorsAndCallees ctors callees decl.value
    collectWitnessCodeCtorsAndCallees c1 f1 k
  | .cases c =>
    c.alts.foldl (fun (cs, fs) alt =>
      let cs' := match alt with
        | .ctorAlt info _ _ => add cs info.name
        | .alt cname _ _ _ => add cs cname
        | .default _ => cs
      collectWitnessCodeCtorsAndCallees cs' fs alt.getCode) (ctors, callees)
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectWitnessCodeCtorsAndCallees ctors callees k
  | .jmp _ _ | .return _ | .unreach _ => (ctors, callees)

/-- Compute the set of mangled C symbol names that collide across `declNames` (`count > 1`). -/
private def collidingMangledSymbolsM (declNames : Array Lean.Name) : Lean.CoreM (List String) := do
  let env ← getEnv
  let mut syms : List String := []
  for name in declNames do
    if (← Lean.Compiler.LCNF.getLocalImpureDecl? name).isSome ||
        (← Lean.Compiler.LCNF.getMonoDecl? name).isSome then
      let metaInfo := getLCNFDeclMetadata env name
      syms := syms ++ [metaInfo.mangledSymbol]
  return LeanNative.Backend.LLVM.collidingSymbolNames syms

/-- Compute direct, uncompressed `RealLCNFBridge.lowerRealLCNFDecl` witnesses for original local
    impure LCNF declarations in `declNames` with ZERO trusted prepasses (`PtrEqFusion`,
    `PanicNullaryFusion`, `JpOutline`), ZERO `compressScalarCode` TV compression, and ZERO
    Stage 1D heap/closure lowering. Used by `classifyIngestedStage1BModule` to guarantee only
    declarations directly covered by `lowerRealLCNFDecl_sound_with` receive `.verifiedKernelProof`. -/
def collectDirectStage1BWitnessesM (declNames : Array Lean.Name) (arch : TargetArch) :
    Lean.CoreM (List LNIRDecl) := do
  if arch.isFreestandingEmbedded then
    return []
  let env ← getEnv
  let collidingSyms ← collidingMangledSymbolsM declNames
  let mut witnesses : List LNIRDecl := []
  for name in declNames do
    if let some impureDecl ← Lean.Compiler.LCNF.getLocalImpureDecl? name then
      try
        if ← declUsesSignedScalarLocally impureDecl then
          continue
        let metaInfo := getLCNFDeclMetadata env impureDecl.name
        if metaInfo.isExtern || metaInfo.hasForeignImpl || metaInfo.initReason != .leanBody ||
            collidingSyms.contains metaInfo.mangledSymbol ||
            !(LeanNative.Driver.isSafeUserNativeSymbol metaInfo.mangledSymbol) then
          continue
        match impureDecl.value with
        | .extern _ => continue
        | .code rawC0 =>
          let fused := PanicNullaryFusion.fusePanicNullaryCode {} (PtrEqFusion.fusePtrEqCode rawC0)
          if fused != rawC0 then
            continue
          if jpExpandedSize {} rawC0 > jpExpansionBudget then
            continue
          let initSt : BridgeState := {
            mangledSymbol := metaInfo.mangledSymbol, isSimpleGround := metaInfo.isSimpleGround,
            selfDeclName := impureDecl.name, localDeclNames := declNames,
            papLocalBase := declNames.size, papLibNames? := none,
            libDeclNames := #[], arch := arch,
            allowStage1DHeap := false, allowClosures := false }
          let action : BridgeM (Option LNIRDecl) := do
            let envParamTys ← collectDeclExplicitParamTypesM env impureDecl.name
            let mut paramTypeMap : List (Lean.FVarId × LNIRType) := []
            let mut pIdx : Nat := 0
            for p in impureDecl.params do
              let rawPTy ← lowerBridgeType p.type
              let pTy := recoverParamType false rawPTy envParamTys[pIdx]? arch.isFreestandingEmbedded
              if isSupportedSliceType pTy then
                return none
              paramTypeMap := paramTypeMap ++ [(p.fvarId, pTy)]
              pIdx := pIdx + 1
            let typeExprs := impureDecl.type ::
              (impureDecl.params.toList.map (·.type) ++ collectWitnessCodeTypeExprs [] rawC0)
            let (ctors, callees) := collectWitnessCodeCtorsAndCallees [] [] rawC0
            let ctx ← buildRealBridgeCtxM typeExprs ctors callees paramTypeMap []
            let fuel := codeAstFuel rawC0 + impureDecl.params.size + 64
            match RealLCNFBridge.lowerRealLCNFDecl fuel ctx impureDecl metaInfo.mangledSymbol with
            | .ok rawDecl => return some rawDecl
            | .error _ => return none
          if let some rawDecl := (← action.run initSt).1 then
            witnesses := witnesses ++ [rawDecl]
      catch _ =>
        pure ()
  return witnesses

/-- Collect the elaborated local declaration names matching `ingestAllLocalDecls`. -/
private def collectElaboratedLocalDeclNamesM : Lean.CoreM (Array Lean.Name) := do
  let impureNames ← Lean.Compiler.LCNF.getLocalImpureDecls
  let env ← getEnv
  let filteredImpure := impureNames.filter fun n => !isCompilerGeneratedAuxDecl env n
  let mut rawNames : Array Lean.Name := filteredImpure
  for (name, _) in env.constants.map₂.toList do
    if !rawNames.contains name && !isCompilerGeneratedAuxDecl env name then
      if (← Lean.Compiler.LCNF.getMonoDecl? name).isSome then
        rawNames := rawNames.push name
  expandCompilerAuxDecls rawNames

/-- Elaborate a `.lean` source file and inline local calls while preserving every
    lowered declaration. An ABI symbol's spelling does not establish internal ownership. -/
def ingestLeanSourceFile (filePath : String) (moduleName : String := "LeanNative.FileInput")
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) : IO LNIRModule :=
  normalizeAndInlineLocalDefs <$> withElaboratedFrontend filePath `LeanNativeInput (ingestAllLocalDecls moduleName arch allowRcAdt)

/-- Elaborate a `.lean` source file and classify proved Stage 1B declarations against exact
    direct uncompressed `RealLCNFBridge.lowerRealLCNFDecl` witnesses (excluding TV-compressed
    bodies, `JpOutline` trusted-prepass helpers, and `normalizeAndInlineLocalDefs` rewrites). -/
def ingestLeanSourceFileClassified (filePath : String) (moduleName : String := "LeanNative.FileInput")
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) : IO LNIRModule :=
  withElaboratedFrontend filePath `LeanNativeInput do
    let declNames ← collectElaboratedLocalDeclNamesM
    let rawMod ← ingestAllLocalDecls moduleName arch allowRcAdt
    let mod := normalizeAndInlineLocalDefs rawMod
    let witnesses ←
      if allowRcAdt then pure []
      else collectDirectStage1BWitnessesM declNames arch
    return LeanNative.Driver.classifyIngestedStage1BModule allowRcAdt witnesses mod

/-- Elaborate `filePath` with `Lean.Elab.runFrontend`, extracting both the Lean 4.31 C module code
    (`Lean.Compiler.LCNF.emitC modName`) and the lowered `LNIRModule` via `ingestAllLocalDecls`. -/
def emitLeanCFromSourceFile (filePath : String) (modName : Lean.Name := `Main)
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) : IO (String × LNIRModule) :=
  withElaboratedFrontend filePath modName do
    let mod ← ingestAllLocalDecls modName.toString arch allowRcAdt
    return (← Lean.Compiler.LCNF.emitC modName, mod)

/-- Like `emitLeanCFromSourceFile`, plus exact direct uncompressed `lowerRealLCNFDecl` witnesses
    computed inside the same elaborated environment. -/
def emitLeanCFromSourceFileWithWitnesses (filePath : String) (modName : Lean.Name := `Main)
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) : IO (String × LNIRModule × List LNIRDecl) :=
  withElaboratedFrontend filePath modName do
    let declNames ← collectElaboratedLocalDeclNamesM
    let mod ← ingestAllLocalDecls modName.toString arch allowRcAdt
    let witnesses ←
      if allowRcAdt then pure []
      else collectDirectStage1BWitnessesM declNames arch
    return (← Lean.Compiler.LCNF.emitC modName, mod, witnesses)

/-- P-cert C4/C5 `build-exe` gate (fail closed, checked before any file is written): the Bridge
    already refuses RC-ADT decls without `allowRcAdt`, and by default the LLVM backend accepts no
    heap code, so `build-exe` re-checks `findRcAdtDecl?` on the lowered module and
    `findUnsupportedLLVMCall?` on the optimized one. H3.1 `--allow-rc-adt-llvm` (`allowRcAdt`)
    drops the blanket refusal and applies the RC-ADT leaf gate instead. -/
def buildExeLLVMGate? (rawMod optMod : LNIRModule) (arch : TargetArch := .host)
    (allowRcAdt : Bool := false) : Option String :=
  let rcAdt? := if allowRcAdt then none else rawMod.findRcAdtDecl?
  (rcAdt?.map fun d =>
    s!"[lean-native] build-exe: RC-ADT declaration '{d}' is unsupported by the LLVM backend") <|>
  ((LeanNative.Backend.LLVM.findUnsupportedLLVMCallWith? allowRcAdt optMod arch).map fun (d, c) =>
    s!"[lean-native] build-exe: unsupported external or non-scalar call '{c}' in '{d}'")

/-- Native host-tuning flag for the executable build's clang invocation: Apple
    clang rejects `-march=native` on arm64, so Apple AArch64 hosts
    (`.macosArm64`) take `-mcpu=native`; every other host arch keeps
    `-march=native` (Apple clang accepts it on Intel darwin, and the Linux
    hosts always used it). Keyed on the host `TargetArch` rather than on a
    platform-string probe so the Apple-arm64 branch cannot go silently dead
    now that `TargetArch.host` maps Apple hosts to the macOS members. -/
def nativeTuneFlagFor (hostArch : TargetArch) : String :=
  if hostArch.isApple && hostArch.isAArch64 then "-mcpu=native" else "-march=native"

#guard nativeTuneFlagFor .macosArm64 == "-mcpu=native"
#guard nativeTuneFlagFor .macosX86_64 == "-march=native"
#guard nativeTuneFlagFor .arm64 == "-march=native"
#guard nativeTuneFlagFor .x86_64 == "-march=native"

/-- Elaborate `filePath` with `Lean.Elab.runFrontend` and emit ONLY stock Lean C
    (`Lean.Compiler.LCNF.emitC modName`) plus executable local declaration names, with zero
    Stage 1B / LNIR ingestion (used by `--backend=lake-llvm` so arbitrary `IO` / meta / non-scalar
    programs delegate cleanly to Lean 4's stock C/LLVM backend). -/
def emitStockLeanCFromSourceFile (filePath : String) (modName : Lean.Name := `Main) :
    IO (String × List String) :=
  withElaboratedFrontend filePath modName do
    let cCode ← Lean.Compiler.LCNF.emitC modName
    let impureNames ← Lean.Compiler.LCNF.getLocalImpureDecls
    let env ← getEnv
    let filteredImpure := impureNames.filter fun n => !isCompilerGeneratedAuxDecl env n
    let mut allNames : Array Lean.Name := filteredImpure
    for (name, _) in env.constants.map₂.toList do
      if !allNames.contains name && !isCompilerGeneratedAuxDecl env name then
        if (← Lean.Compiler.LCNF.getMonoDecl? name).isSome then
          allNames := allNames.push name
    return (cCode, allNames.toList.map toString)

/-- Elaborate `filePath` with `Lean.Elab.runFrontend`, emit stock Lean C, and ingest every local
    declaration non-fatally per declaration (used by `--backend=hybrid`), returning direct
    uncompressed `lowerRealLCNFDecl` witnesses alongside the ingested module and fallback list. -/
def emitLeanCHybridFromSourceFileWithWitnesses (filePath : String) (modName : Lean.Name := `Main)
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) :
    IO (String × LNIRModule × List (String × String) × List LNIRDecl) :=
  withElaboratedFrontend filePath modName do
    let cCode ← Lean.Compiler.LCNF.emitC modName
    let declNames ← collectElaboratedLocalDeclNamesM
    let env ← getEnv
    let collidingSyms ← collidingMangledSymbolsM declNames
    let witnesses ←
      if allowRcAdt then pure []
      else collectDirectStage1BWitnessesM declNames arch
    let mut safeEntries : List (Lean.Name × String × LNIRDecl) := []
    let mut fallbacks : List (String × String) := []
    for name in declNames do
      if let some impureDecl ← Lean.Compiler.LCNF.getLocalImpureDecl? name then
        let metaInfo := getLCNFDeclMetadata env impureDecl.name
        if collidingSyms.contains metaInfo.mangledSymbol then
          fallbacks := fallbacks ++ [(name.toString, "duplicate_symbol")]
        else if !(LeanNative.Driver.isSafeUserNativeSymbol metaInfo.mangledSymbol) then
          fallbacks := fallbacks ++ [(name.toString, "reserved_or_unsafe_symbol")]
        else
          try
            let d ← ingestLCNFImpureDecl impureDecl declNames arch allowRcAdt
            if collidingSyms.contains d.name then
              fallbacks := fallbacks ++ [(name.toString, "duplicate_symbol")]
            else if !(LeanNative.Driver.isSafeUserNativeSymbol d.name) then
              fallbacks := fallbacks ++ [(name.toString, "reserved_or_unsafe_symbol")]
            else
              safeEntries := safeEntries ++ [(name, d.name, d)]
          catch e =>
            fallbacks := fallbacks ++ [(name.toString, ← e.toMessageData.toString)]
      else if (← Lean.Compiler.LCNF.getMonoDecl? name).isSome then
        fallbacks := fallbacks ++ [(name.toString, "no_local_impure_lcnf")]
    let dupSafe := LeanNative.Driver.duplicateDeclNames (safeEntries.map (·.2.2))
    let mut uniqueSafe : List (Lean.Name × String × LNIRDecl) := []
    for entry@(n, mangled, _) in safeEntries do
      if dupSafe.contains mangled then
        fallbacks := fallbacks ++ [(n.toString, "duplicate_symbol")]
      else
        uniqueSafe := uniqueSafe ++ [entry]
    if uniqueSafe.isEmpty then
      return (cCode, { moduleName := modName.toString, decls := [] }, fallbacks, witnesses)
    let okDecls := uniqueSafe.map (·.2.2)
    let rawPairs := uniqueSafe.map fun (n, mangled, _) => (n, mangled)
    let rawMod : LNIRModule := { moduleName := modName.toString, decls := okDecls }
    try
      validateIngestedModule rawMod
      let filtered ← filterNonInternalHelperDecls env rawPairs arch (normalizeAndInlineLocalDefs rawMod)
      let keptNames := filtered.decls.map (·.name)
      for (n, mangled) in rawPairs do
        if !keptNames.contains mangled then
          fallbacks := fallbacks ++ [(n.toString, "filtered_non_native_helper")]
      return (cCode, filtered, fallbacks, witnesses)
    catch _ =>
      -- Fallback per-declaration validation using each declaration's exact own `LNIRDecl`
      -- (never looking up by colliding `mangled` symbol name).
      let mut indivDecls : List LNIRDecl := []
      for (n, mangled, d) in uniqueSafe do
        let sub : LNIRModule := { moduleName := modName.toString, decls := [d] }
        try
          validateIngestedModule sub
          let flt ← filterNonInternalHelperDecls env [(n, mangled)] arch (normalizeAndInlineLocalDefs sub)
          indivDecls := indivDecls ++ flt.decls
        catch e =>
          fallbacks := fallbacks ++ [(n.toString, ← e.toMessageData.toString)]
      return (cCode, { moduleName := modName.toString, decls := indivDecls }, fallbacks, witnesses)

def emitLeanCHybridFromSourceFile (filePath : String) (modName : Lean.Name := `Main)
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) :
    IO (String × LNIRModule × List (String × String)) := do
  let (cCode, mod, fallbacks, _) ← emitLeanCHybridFromSourceFileWithWitnesses filePath modName arch allowRcAdt
  return (cCode, mod, fallbacks)

/-- Full LCNF-to-Executable builder with explicit `--backend=lnir|lake-llvm|hybrid` dispatch
    and structured `BackendReceipt` emission. -/
def buildNativeExecutableWithBackend (filePath : String) (outBin : String) (optLevel : String := "-O3")
    (cliArgs : List String := []) : IO (LNIRModule × String × LeanNative.Driver.BackendReceipt) := do
  let backendMode ← IO.ofExcept (LeanNative.Driver.parseBackendModeFlag cliArgs .lnir)
  let sysroot ← resolveLeanSysroot
  let hostArch : TargetArch := .host
  let allowRcAdt := LeanNative.Backend.LLVM.rcAdtLLVMOptIn cliArgs
  let (cCode, rawMod, optMod, receipt) ← match backendMode with
    | .lnir => do
      let (cCode, rawMod0, witnesses) ← emitLeanCFromSourceFileWithWitnesses filePath `Main hostArch allowRcAdt
      let rawMod := LeanNative.Driver.classifyIngestedStage1BModule allowRcAdt witnesses rawMod0
      let (optMod, _) := LeanNative.Transform.runVerifiedKernelPipeline rawMod
      let summaries := LeanNative.Driver.summarizeModuleForBackend rawMod optMod hostArch allowRcAdt .lnir false
      let receipt ← IO.ofExcept (LeanNative.Driver.planBackendDispatch .lnir rawMod.moduleName summaries)
      if let some err := buildExeLLVMGate? rawMod optMod hostArch allowRcAdt then
        throw <| IO.userError err
      pure (cCode, rawMod, optMod, receipt)
    | .lakeLlvm => do
      let (cCode, declNames) ← emitStockLeanCFromSourceFile filePath `Main
      let summaries : List LeanNative.Driver.BackendDeclSummary :=
        declNames.map fun n =>
          { name := n, proved := false, compiledNative := false, fallbackReason? := some "stock_lake_llvm" }
      let receipt ← IO.ofExcept (LeanNative.Driver.planBackendDispatch .lakeLlvm "Main" summaries)
      let emptyMod : LNIRModule := { moduleName := "Main", decls := [] }
      pure (cCode, emptyMod, emptyMod, receipt)
    | .hybrid => do
      let (cCode, rawNativeMod0, ingestFallbacks, witnesses) ←
        emitLeanCHybridFromSourceFileWithWitnesses filePath `Main hostArch allowRcAdt
      let rawNativeMod := LeanNative.Driver.classifyIngestedStage1BModule allowRcAdt witnesses rawNativeMod0
      let (optMod, _) := LeanNative.Transform.runVerifiedKernelPipeline rawNativeMod
      let nativeSummaries := LeanNative.Driver.summarizeModuleForBackend rawNativeMod optMod hostArch allowRcAdt .hybrid true
      let fallbackSummaries : List LeanNative.Driver.BackendDeclSummary :=
        ingestFallbacks.map fun (n, r) =>
          { name := n, proved := false, compiledNative := false, fallbackReason? := some r }
      let receipt ← IO.ofExcept (LeanNative.Driver.planBackendDispatch .hybrid rawNativeMod.moduleName (nativeSummaries ++ fallbackSummaries))
      pure (cCode, rawNativeMod, optMod, receipt)
  let nativeOptMod : LNIRModule :=
    match backendMode with
    | .lnir => optMod
    | .lakeLlvm => { optMod with decls := [] }
    | .hybrid => { optMod with decls := optMod.decls.filter fun d => receipt.compiledDecls.contains d.name }
  let emitLnirNative := backendMode != .lakeLlvm && !nativeOptMod.decls.isEmpty
  if emitLnirNative && backendMode == .hybrid then
    if let some (fn, callee) := LeanNative.Backend.LLVM.findUnsupportedLLVMCallWith? allowRcAdt nativeOptMod hostArch then
      throw <| IO.userError s!"[lean-native] internal invariant violation: hybrid native subset still has unsupported LLVM call '{callee}' in '{fn}'"
  let superoptTgt := LeanNative.Transform.SuperoptTarget.ofTargetArch hostArch
  let batchEnv ← IO.getEnv "SANDBOXED_TELEMETRY_BATCH_ONLY"
  let isBatchOnly := (batchEnv.map (fun s => s.trimAscii.toString) |>.getD "") == "1"
  if !isBatchOnly && emitLnirNative then
    let telCfg ← LeanNative.Backend.FastCheck.TelemetryConfig.probe cliArgs
    if telCfg.enabled then
      let _ ← LeanNative.Transform.emitModuleTelemetryEvents telCfg superoptTgt false rawMod
  let lnirLlPath := s!"{outBin}.lnir.ll"
  let lnirOptLlPath := s!"{outBin}.lnir.opt.ll"
  if emitLnirNative then
    let lnirLlText :=
      if backendMode == .hybrid then
        LeanNative.Driver.HybridFallback.emitHybridLLVMModule nativeOptMod.moduleName nativeOptMod.decls [] hostArch true
      else
        LeanNative.Backend.LLVM.emitLLVMOptimized nativeOptMod hostArch
    IO.FS.writeFile lnirLlPath lnirLlText

  let cPath := s!"{outBin}.lean.c"
  let rawLlPath := s!"{outBin}.raw.ll"
  let optLlPath := s!"{outBin}.opt.ll"
  IO.FS.writeFile cPath cCode

  let incDir := (sysroot / "include").toString
  let clangIncDir := (sysroot / "include" / "clang").toString
  let libDir := (sysroot / "lib" / "lean").toString

  let envRuntime? ← IO.getEnv "LEAN_NATIVE_RUNTIME_C"
  let rtCandidates ← (runtimeShimCandidatePaths envRuntime?).mapM fun p => do
    pure (p, ← (System.FilePath.mk p).pathExists)
  let runtimePath ← match resolveRuntimeShimPath rtCandidates with
    | .ok p => pure p
    | .error msg => throw <| IO.userError msg
  let runtimeDir := ((System.FilePath.mk runtimePath).parent.getD (System.FilePath.mk "runtime")).toString
  let cOptScript : System.FilePath := ((System.FilePath.mk runtimeDir).parent.getD (System.FilePath.mk ".")) / "scripts" / "ln_c_opt.py"
  let cOptPath := if (← cOptScript.pathExists) then cOptScript.toString else "scripts/ln_c_opt.py"
  if (← (System.FilePath.mk cOptPath).pathExists) then
    discard <| IO.Process.output { cmd := "python3", args := #[cOptPath, cPath, cPath] }

  let sysClang : System.FilePath := "/usr/bin/clang"
  let tcClang : System.FilePath := sysroot / "bin" / "clang"
  let clangCmd ←
    if (← sysClang.pathExists) then pure sysClang.toString
    else if (← tcClang.pathExists) then pure tcClang.toString
    else pure "clang"
  let extraIncArgs : Array String :=
    if clangCmd == tcClang.toString then #[s!"-isystem{clangIncDir}"] else #[]

  let isDarwinHost := (System.Platform.target.splitOn "darwin").length > 1 || (System.Platform.target.splitOn "apple").length > 1
  -- Apple clang on arm64 rejects `-march=native`; `nativeTuneFlagFor` picks `-mcpu=native`
  -- there, keyed on `hostArch` (`.macosArm64` on Apple arm64 hosts since the host-mapping flip).
  let nativeTuneFlag := nativeTuneFlagFor hostArch
  let clangEmitOut ← IO.Process.output {
    cmd  := clangCmd
    args := #["-S", "-emit-llvm", optLevel, "-Xclang", "-disable-llvm-passes", "-DNDEBUG", nativeTuneFlag, s!"-I{incDir}", s!"-I{runtimeDir}"] ++ extraIncArgs ++ #[cPath, "-o", rawLlPath]
  }
  if clangEmitOut.exitCode != 0 then
    throw <| IO.userError s!"clang -emit-llvm failed:\n{clangEmitOut.stderr}"

  if emitLnirNative then
    let intrDecls := nativeOptMod.decls.filter fun d =>
      ["l_clmul64Hi", "l_clmul64", "l_gf2Affine", "l_eor3"].any fun s => (d.name.splitOn s).length > 1
    if !intrDecls.isEmpty then
      let intrPath := s!"{outBin}.intr.ll"
      IO.FS.writeFile intrPath ((LeanNative.Backend.LLVM.emitLLVMOptimized { nativeOptMod with decls := intrDecls } hostArch).replace ") #0 {" ") alwaysinline #0 {")
      if (← (System.FilePath.mk "/usr/lib/llvm-18/bin/llvm-link").pathExists) then
        discard <| IO.Process.output { cmd := "/usr/lib/llvm-18/bin/llvm-link", args := #["-S", rawLlPath, s!"--override={intrPath}", "-o", rawLlPath] }
      else
        discard <| IO.Process.output { cmd := "python3", args := #[cOptPath, "--override-ll", rawLlPath, intrPath, rawLlPath] }

  let optBin : System.FilePath := "/usr/lib/llvm-18/bin/opt"
  let hasOptBin ← optBin.pathExists
  let runOptPass (inLl outLl : String) : IO Unit := do
    let mut optExit? : Option UInt32 := none
    let mut optErr : String := ""
    if hasOptBin then
      try
        let out ← IO.Process.output {
          cmd  := optBin.toString
          args := #["-S", "-passes=default<O3>,loop-vectorize,slp-vectorizer", "-vectorize-loops", "-vectorize-slp", inLl, "-o", outLl]
        }
        optExit? := some out.exitCode
        optErr := out.stderr
      catch e =>
        optErr := e.toString
    if hasOptBin && optExit? == some 0 then
      return ()
    let mut clangExit? : Option UInt32 := none
    let mut clangErr : String := optErr
    try
      let clangIrOut ← IO.Process.output {
        cmd  := clangCmd
        args := #["-x", "ir", optLevel, "-S", "-emit-llvm", "-Wno-override-module", inLl, "-o", outLl]
      }
      clangExit? := some clangIrOut.exitCode
      if clangIrOut.exitCode != 0 then
        clangErr := if optErr.isEmpty then clangIrOut.stderr else s!"{optErr}\n{clangIrOut.stderr}"
    catch e =>
      clangErr := if optErr.isEmpty then e.toString else s!"{optErr}\n{e.toString}"
    match checkOptPassOutcome hasOptBin optExit? clangExit? clangErr with
    | .ok _ => return ()
    | .error msg => throw <| IO.userError msg
  runOptPass rawLlPath optLlPath
  if emitLnirNative then
    runOptPass lnirLlPath lnirOptLlPath

  let isDarwin := isDarwinHost
  -- H3.4 (Slice 42, C8): clean ELF linking via `objcopy --weaken-symbols` (no duplicate-definition override flag)!
  -- In `lake-llvm` mode (or hybrid with 0 native decls), delegate cleanly to the stock Lake/LLVM IR object.
  let linkInputs : Array String ← do
    if isDarwin || !emitLnirNative then
      pure #[optLlPath, runtimePath]
    else
      let stockObjPath := s!"{outBin}.stock.o"
      let lnirObjPath := s!"{outBin}.lnir.o"
      let symsPath := s!"{outBin}.lnir.syms"
      let c1 ← IO.Process.output { cmd := clangCmd, args := #["-c", optLevel, "-Wno-override-module", optLlPath, "-o", stockObjPath] }
      if c1.exitCode != 0 then
        throw <| IO.userError s!"clang -c stock IR failed:\n{c1.stderr}"
      let c2 ← IO.Process.output { cmd := clangCmd, args := #["-c", optLevel, "-Wno-override-module", lnirOptLlPath, "-o", lnirObjPath] }
      if c2.exitCode != 0 then
        throw <| IO.userError s!"clang -c LNIR IR failed:\n{c2.stderr}"
      let nmOut ← IO.Process.output { cmd := "nm", args := #["--defined-only", lnirObjPath] }
      if nmOut.exitCode != 0 then
        throw <| IO.userError s!"nm on LNIR object failed:\n{nmOut.stderr}"
      let mut lnirSyms : Array String := #[]
      for line in nmOut.stdout.splitOn "\n" do
        let parts := (line.splitOn " ").filter (!·.isEmpty)
        match parts with
        | [_, "T", sym] =>
          if !sym.startsWith "lean_native_abi_" && !LeanNative.Driver.HybridFallback.isInitOrClosedSymbol sym then
            lnirSyms := lnirSyms.push sym
        | _ => pure ()
      if !lnirSyms.isEmpty then
        IO.FS.writeFile symsPath (String.intercalate "\n" lnirSyms.toList ++ "\n")
        let oc ← IO.Process.output { cmd := "objcopy", args := #[s!"--weaken-symbols={symsPath}", stockObjPath] }
        if oc.exitCode != 0 then
          throw <| IO.userError s!"objcopy --weaken-symbols failed:\n{oc.stderr}"
      pure #[stockObjPath, lnirObjPath, runtimePath]
  let sysLibDir := (sysroot / "lib").toString
  let hasStaticLeanRt ← ((sysroot / "lib" / "lean" / "libleanrt.a").pathExists)
  let hasStaticInit ← ((sysroot / "lib" / "lean" / "libInit.a").pathExists)
  let hasStaticStd ← ((sysroot / "lib" / "lean" / "libStd.a").pathExists)
  let forceDynamic := cliArgs.contains "--dynamic-runtime"
  let forceStandalone := cliArgs.contains "--standalone"
  let useStandaloneStatic ← match resolveStandaloneLinkMode isDarwin forceStandalone forceDynamic hasStaticLeanRt hasStaticInit with
    | .ok mode => pure mode
    | .error msg => throw <| IO.userError msg
  let runtimeLinkFlags : Array String ← do
    if useStandaloneStatic then
      let leanLibDir := sysroot / "lib" / "lean"
      let mut leanArchives := #[(leanLibDir / "libInit.a").toString]
      if hasStaticStd then leanArchives := leanArchives.push (leanLibDir / "libStd.a").toString
      leanArchives := leanArchives.push (leanLibDir / "libleanrt.a").toString
      if (← (leanLibDir / "libleancpp.a").pathExists) then
        leanArchives := leanArchives.push (leanLibDir / "libleancpp.a").toString
      let mut extStatic := #[]
      for cand in #["libgmp.a", "libunwind.a", "libuv.a", "libc++.a", "libc++abi.a"] do
        if (← (sysroot / "lib" / cand).pathExists) then
          extStatic := extStatic.push (sysroot / "lib" / cand).toString
      pure (#[s!"-L{libDir}", s!"-L{sysLibDir}", "-Wl,--gc-sections", "-Wl,--start-group"] ++
        leanArchives ++ extStatic ++ #["-Wl,--end-group", "-lm", "-lpthread", "-ldl", "-lrt"])
    else
      pure #[s!"-L{libDir}", "-lleanshared", s!"-Wl,-rpath,{libDir}", "-lm", "-lpthread", "-ldl"]
  let mut linkOut ← IO.Process.output {
    cmd  := clangCmd
    args := #[optLevel, "-DNDEBUG", nativeTuneFlag, "-Wno-override-module", s!"-I{incDir}", s!"-I{runtimeDir}"] ++
      extraIncArgs ++ linkInputs ++ runtimeLinkFlags ++ #["-o", outBin]
  }
  if linkOut.exitCode != 0 && useStandaloneStatic && !cliArgs.contains "--standalone" then
    linkOut ← IO.Process.output {
      cmd  := clangCmd
      args := #[optLevel, "-DNDEBUG", nativeTuneFlag, "-Wno-override-module", s!"-I{incDir}", s!"-I{runtimeDir}"] ++
        extraIncArgs ++ linkInputs ++ #[s!"-L{libDir}", "-lleanshared", s!"-Wl,-rpath,{libDir}", "-lm", "-lpthread", "-ldl", "-o", outBin]
    }
  if linkOut.exitCode != 0 then
    throw <| IO.userError s!"clang native link failed:\n{linkOut.stderr}"

  return (nativeOptMod, if emitLnirNative then lnirLlPath else optLlPath, receipt)

/-- Backwards-compatible wrapper for `buildNativeExecutableWithBackend`. -/
def buildNativeExecutable (filePath : String) (outBin : String) (optLevel : String := "-O3")
    (cliArgs : List String := []) : IO (LNIRModule × String) := do
  let (mod, llPath, _) ← buildNativeExecutableWithBackend filePath outBin optLevel cliArgs
  return (mod, llPath)

abbrev buildExecutableFromLeanFile := buildNativeExecutable

abbrev collatzStepsDecl : LNIRDecl := LeanNative.IR.Codec.collatzStepsDecl
abbrev tupleAccumSumDecl : LNIRDecl := LeanNative.IR.Codec.tupleAccumSumDecl
abbrev sarrayScaleBiasDecl : LNIRDecl := LeanNative.IR.Codec.sarrayScaleBiasDecl
abbrev dotProductU64Decl : LNIRDecl := LeanNative.IR.Codec.dotProductU64Decl
abbrev saxpyKernelDecl : LNIRDecl := LeanNative.IR.Codec.saxpyKernelDecl
abbrev matmulTiledU64Decl : LNIRDecl := LeanNative.IR.Codec.matmulTiledU64Decl
abbrev mkCollatzStepsDecl : LNIRDecl := LeanNative.IR.Codec.collatzStepsDecl
abbrev mkTupleAccumSumDecl : LNIRDecl := LeanNative.IR.Codec.tupleAccumSumDecl
abbrev mkSArrayScaleBiasDecl : LNIRDecl := LeanNative.IR.Codec.sarrayScaleBiasDecl
abbrev mkDotProductU64Decl : LNIRDecl := LeanNative.IR.Codec.dotProductU64Decl
abbrev mkSaxpyKernelDecl : LNIRDecl := LeanNative.IR.Codec.saxpyKernelDecl
abbrev mkMatmulTiledU64Decl : LNIRDecl := LeanNative.IR.Codec.matmulTiledU64Decl
abbrev mkEvmErc20TransferU256Decl : LNIRDecl := LeanNative.IR.evmErc20TransferU256Decl
abbrev mkEvmMulDivWadU256Decl : LNIRDecl := LeanNative.IR.evmMuldivWadU256Decl
abbrev mkCanonicalBenchmarkModule : LNIRModule := LeanNative.IR.Codec.mkCanonicalBenchmarkModule

end LeanNative.IR
