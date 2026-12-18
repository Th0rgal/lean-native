import Lean
import Lean.Compiler.LCNF.EmitC
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.IR.LCNFIngest
import LeanNative.IR.IngestValidate
import LeanNative.Transform.Pipeline
import LeanNative.Backend.LLVMLower
import LeanNative.Driver.BackendMode

/-!
# Native & Hybrid Object-Linking Executable Builder (`LeanNative.Driver.BuildExe`)

Implements `--backend=lnir|lake-llvm|hybrid` end-to-end compilation:
1. Elaborates `.lean` sources via `Lean.Elab.runFrontend`.
2. Ingests local impure LCNF declarations 1-to-1 into `LNIR0`, applies `Transform.optimizeModule`,
   runs `IngestValidate.validateDecl` on every ingested declaration (a rejected declaration is an
   `ingest_validate_rejected` fallback and fails `--backend=lnir` closed), computes the transitively closed native call-cone fixed point (any native declaration calling a
   `fallback` declaration that is not an extern runtime shim cascades cleanly to `fallback`),
   and lowers supported cones via `LLVMLower.lowerModuleChecked` (verified `LLVMAst` emission only).
3. In `--backend=hybrid`, strips overridden `LEAN_EXPORT` function definitions in `stock.c` down to
   `extern` forward declarations (`stripOverriddenCDefs`) before compiling `stock.o` (eliminating
   both intra-TU C inlining on ELF/Mach-O and duplicate strong definitions on macOS, with `0`
   `-Wl,--allow-multiple-definition`), compiles `LNIR0` `.ll` + `runtime/lean_native_rt.c` (with
   validated `--lto=off|thin`), verifies exact symbol sets on both `stock.o` and `lnir.o` via `nm`,
   and links against Lean's runtime.
4. In `--backend=lnir` (zero-`EmitC`), classification fails closed unless every declaration —
   including the stock entry `_lean_main` — lowers natively with no `initFallbacks`,
   `isInitOrClosedSym` decls, or `constReads`; no `stock.c`/`stock.o` is emitted or compiled at all,
   `driver_main.c` initializes the Lean runtime directly (`initialize_Init(1)`, no
   `initialize_Main`) and dispatches the native `_lean_main` in `lnir.o` through `lean_run_main`,
   returning the exact `UInt32` exit code, and only `driver_main.o` + `lnir.o` are linked.
-/

namespace LeanNative.Driver.BuildExe

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Transform
open LeanNative.Backend.LLVMLower

/-- Locate the active Lean 4.36 toolchain sysroot reliably across hosted and managed-VM environments. -/
def resolveLeanSysroot : IO System.FilePath := do
  if let some envRoot ← IO.getEnv "LEAN_SYSROOT" then
    if !envRoot.isEmpty then
      return System.FilePath.mk envRoot
  try
    let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
    if out.exitCode == 0 && !out.stdout.trimAscii.isEmpty then
      return System.FilePath.mk out.stdout.trimAscii.toString
  catch _ => pure ()
  try
    Lean.findSysroot
  catch _ =>
    let home := (← IO.getEnv "HOME").getD ""
    for cand in [
      s!"{home}/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/sandboxed-node/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.36.0"
    ] do
      let p := System.FilePath.mk cand
      if ← p.pathExists then return p
    return System.FilePath.mk s!"{home}/.elan/toolchains/leanprover--lean4---v4.36.0"

/-- Locate `runtime/lean_native_rt.c` relative to CWD or relative to the `lean-native` executable binary. -/
def resolveRuntimeCPath : IO System.FilePath := do
  let cwdPath := System.FilePath.mk "runtime/lean_native_rt.c"
  if ← cwdPath.pathExists then
    return cwdPath
  try
    let app ← IO.appPath
    if let some binDir := app.parent then
      for cand in [
        binDir / ".." / ".." / ".." / "runtime" / "lean_native_rt.c",
        binDir / ".." / "runtime" / "lean_native_rt.c",
        binDir / "runtime" / "lean_native_rt.c"
      ] do
        if ← cand.pathExists then return cand
  catch _ => pure ()
  throw <| IO.userError "[lean-native] runtime/lean_native_rt.c not found relative to CWD or binary path"

/-- Elaborate `filePath` and execute `act` inside `CoreM`. -/
def withElaboratedFile {α : Type} (filePath : String) (modName : Lean.Name := `Main)
    (act : Lean.CoreM α) : IO α := do
  let sysroot ← resolveLeanSysroot
  let mut extra : Lean.SearchPath := []
  for d in [".lake/build/lib/lean", "build/olean"] do
    let p := System.FilePath.mk d
    if ← p.pathExists then extra := extra ++ [p]
  Lean.initSearchPath sysroot extra
  let src ← IO.FS.readFile filePath
  let opts : Lean.Options := {}
  let some env ← Lean.Elab.runFrontend src opts filePath modName
    | throw <| IO.userError s!"[lean-native] elaboration failed for {filePath}"
  let ctx : Lean.Core.Context := { fileName := filePath, fileMap := src.toFileMap, options := opts }
  Prod.fst <$> act.toIO ctx { env := env }

/-- Net `{` (`+1`) minus `}` (`-1`) count on one C source line, ignoring braces inside `"..."` or `'...'`. -/
def braceDeltaOfCLine (line : String) : Int :=
  let rec go : List Char → Bool → Bool → Int → Int
    | [], _, _, acc => acc
    | '\\' :: _ :: rest, inStr, inChr, acc =>
      if inStr || inChr then go rest inStr inChr acc else go rest inStr inChr acc
    | '"' :: rest, inStr, false, acc => go rest (!inStr) false acc
    | '\'' :: rest, false, inChr, acc => go rest false (!inChr) acc
    | '{' :: rest, false, false, acc => go rest false false (acc + 1)
    | '}' :: rest, false, false, acc => go rest false false (acc - 1)
    | _ :: rest, inStr, inChr, acc => go rest inStr inChr acc
  go line.toList false false 0

/-- Extract `<sym>` from a top-level `EmitC` function definition header `LEAN_EXPORT <retType> <sym>(...){`. -/
def extractExportedDefSym? (line : String) : Option String :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "LEAN_EXPORT " || !trimmed.endsWith "{" then none
  else
    match trimmed.splitOn "(" with
    | [] | [_] => none
    | beforeParen :: _ =>
      let toks := (beforeParen.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
      match toks.reverse with
      | rawSym :: _ =>
        let sym := String.ofList (rawSym.toList.dropWhile (· == '*'))
        if sym.isEmpty then none else some sym
      | [] => none

/-- Strip function bodies of `overridden` declarations from `EmitC`-generated `stock.c`, replacing
    each `LEAN_EXPORT <ret> <sym>(<params>){ ... }` definition with `LEAN_EXPORT <ret> <sym>(<params>);`.
    This guarantees `clang -O2` or `-O3` cannot intra-TU inline stock C bodies into `_lean_main` or callers
    and works identically on Linux ELF and macOS Mach-O with zero duplicate strong definitions. -/
def stripOverriddenCDefs (stockC : String) (overridden : List String) : String :=
  if overridden.isEmpty then stockC
  else
    let rec loop : List String → Int → List String → List String
      | [], _, acc => acc.reverse
      | line :: rest, depth, acc =>
        if depth > 0 then
          let nextDepth := depth + braceDeltaOfCLine line
          loop rest (if nextDepth ≤ 0 then 0 else nextDepth) acc
        else
          match extractExportedDefSym? line with
          | some sym =>
            if overridden.contains sym then
              let trimmed := line.trimAscii.toString
              let proto := String.ofList trimmed.toList.dropLast ++ ";"
              let initDepth := braceDeltaOfCLine line
              loop rest (if initDepth ≤ 0 then 0 else initDepth) (proto :: acc)
            else
              loop rest 0 (line :: acc)
          | none =>
            loop rest 0 (line :: acc)
    String.intercalate "\n" (loop (stockC.splitOn "\n") 0 [])

/-- `stock.c` wrappers for the nullary constants the native declarations read:
    `LEAN_EXPORT <cType> __lnir_const_<sym>(void) { return <EmitC reference>; }`. Appended after the
    `EmitC` output, so `static` ground values and once-cells are in scope. -/
def constReadWrappers (m : LNIR0.Module) : String :=
  let used := m.decls.flatMap (·.body.callees)
  let lines := m.constReads.filterMap fun (wrapper, cTy, cExpr) =>
    if used.contains wrapper then some s!"LEAN_EXPORT {cTy} {wrapper}(void) \{ return {cExpr}; }"
    else none
  if lines.isEmpty then "" else "\n" ++ String.intercalate "\n" lines ++ "\n"

/-- Parse `nm` output lines into exact `(typeChar, normalizedSymbolName)` pairs (stripping Darwin leading `_`). -/
def parseNmSymbols (nmOut : String) (isDarwin : Bool := false) : List (String × String) :=
  (nmOut.splitOn "\n").filterMap fun line =>
    let toks := (line.trimAscii.toString.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
    let norm (s : String) : String :=
      if isDarwin && s.startsWith "_" then (s.drop 1).toString else s
    match toks with
    | [_, ty, sym] => some (ty, norm sym)
    | [ty, sym] => some (ty, norm sym)
    | _ => none

/-- Compute the closed native call-cone fixed point: any declaration that fails `LLVMLower.lowerModuleChecked`
    or calls an unresolved symbol cascades cleanly to `fallback` so zero `@llvm.trap` stubs are emitted.
    A callee resolves when it is a registered runtime shim, a native declaration, or an `externSigs` symbol
    (a sibling left in `stock.o` or an imported Lean function, both `LEAN_EXPORT` in `EmitC` output).
    `moduleOk` is the whole-module acceptance check, `lowerModuleChecked` unless a caller (the census)
    trades the parser-backed roundtrip for `assembleModule`. -/
def closeNativeCone (arch : TargetArch) (externSigs : List (String × List LNIRType × LNIRType) := [])
    (moduleOk : LNIR0.Module → Bool := fun m => (lowerModuleChecked m arch).isSome) :
    Nat → List LNIR0.Decl → List (String × String) → (List LNIR0.Decl × List (String × String))
  | 0, decls, fbs => (decls, fbs)
  | fuel + 1, decls, fbs =>
    let nativeNames := decls.map (·.name)
    let resolves (c : String) : Bool :=
      (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
      nativeNames.contains c || externSigs.any (·.1 == c)
    let validHere (d : LNIR0.Decl) : Bool :=
      !isInitOrClosedSym d.name &&
      d.name != "_lean_main" &&
      d.body.callees.all resolves
    let (kept, dropped) := decls.partition validHere
    if dropped.isEmpty then
      -- Drop declarations `lowerDeclToFn` rejects before the whole-module check, so the
      -- parser-backed `lowerModuleChecked` runs once on the fixed point, not once per round.
      let keptSigs := kept.map fun d => (d.name, d.params.map (·.ty), d.retTy)
      let (declOk, declBad) := kept.partition fun d =>
        (lowerDeclToFn keptSigs d (externSigs := externSigs)).isSome
      if !declBad.isEmpty then
        closeNativeCone arch externSigs moduleOk fuel declOk
          (fbs ++ declBad.map (fun d => (d.name, "llvm_decl_lower_rejected")))
      else
      if moduleOk { moduleName := "cone", decls := kept, externSigs := externSigs } then (kept, fbs)
      else
        let allSigs := kept.map fun d => (d.name, d.params.map (·.ty), d.retTy)
        let (indivOk, indivBad) := kept.partition fun d =>
          (lowerDeclToFn allSigs d (externSigs := externSigs)).isSome
        if indivBad.isEmpty then ([], fbs ++ kept.map (fun d => (d.name, "llvm_module_lower_rejected")))
        else closeNativeCone arch externSigs moduleOk fuel indivOk
          (fbs ++ indivBad.map (fun d => (d.name, "llvm_decl_lower_rejected")))
    else
      let newFbs := fbs ++ dropped.map (fun d => (d.name, "calls_fallback_or_entry"))
      closeNativeCone arch externSigs moduleOk fuel kept newFbs

/-- Classify an already-ingested `LNIR0.Module` under `mode`, returning `(closedModule, receipt)`. -/
def classifyFromIngested (filePath : String) (rawMod : LNIR0.Module)
    (initFallbacks : List (String × String)) (mode : BackendMode)
    (arch : TargetArch := .x86_64) (ltoMode : String := "off") :
    IO (LNIR0.Module × BackendReceipt) := do
  match mode with
  | .lakeLlvm =>
    let allNames := rawMod.decls.map (·.name) ++ initFallbacks.map (·.1)
    let summaries := allNames.map fun n =>
      { name := n, proved := false, compiledNative := false, fallbackReason? := some "stock_lake_llvm" : BackendDeclSummary }
    let recp ← IO.ofExcept (planBackendDispatch .lakeLlvm filePath summaries ltoMode)
    return ({ moduleName := filePath, decls := [] }, recp)
  | .lnir =>
    let optMod := optimizeModuleCore rawMod
    let pureMod : LNIR0.Module := { optMod with externSigs := [], constReads := [] }
    let allSigs := pureMod.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
    let localNames := pureMod.decls.map (·.name)
    let resolvesPure (c : String) : Bool :=
      (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
      localNames.contains c
    let hasValidMain : Bool :=
      match pureMod.decls.find? (·.name == "_lean_main") with
      | some md => md.params.length ≤ 1
      | none => false
    let modOk := hasValidMain && rawMod.constReads.isEmpty && (lowerModuleChecked pureMod arch).isSome
    let mut summaries : List BackendDeclSummary := []
    for (fbName, fbWhy) in initFallbacks do
      summaries := summaries ++ [{ name := fbName, proved := false, compiledNative := false, fallbackReason? := some fbWhy }]
    if !hasValidMain then
      summaries := summaries ++ [{
        name := "_lean_main", proved := false, compiledNative := false,
        fallbackReason? := some "lnir_missing_or_unsupported_main_entry"
      }]
    for d in pureMod.decls do
      let ok := !isInitOrClosedSym d.name && modOk &&
        d.body.callees.all resolvesPure &&
        (lowerDeclToFn allSigs d (externSigs := [])).isSome
      summaries := summaries ++ [{
        name := d.name
        proved := ok
        compiledNative := ok
        fallbackReason? := if ok then none else some "lnir_unsupported_entry_or_construct"
      }]
    let recp ← IO.ofExcept (planBackendDispatch .lnir filePath summaries ltoMode)
    return (pureMod, recp)
  | .hybrid =>
    let optMod := optimizeModuleCore rawMod
    let (closedDecls, allFallbacks) :=
      closeNativeCone arch optMod.externSigs (fun m => (lowerModuleChecked m arch).isSome)
        (optMod.decls.length + 1) optMod.decls initFallbacks
    let closedMod : LNIR0.Module :=
      { moduleName := filePath, decls := closedDecls, externSigs := optMod.externSigs,
        constReads := rawMod.constReads }
    let nativeSummaries := closedDecls.map fun d =>
      { name := d.name, proved := true, compiledNative := true, fallbackReason? := none : BackendDeclSummary }
    let fbSummaries := allFallbacks.map fun (n, r) =>
      { name := n, proved := false, compiledNative := false, fallbackReason? := some r : BackendDeclSummary }
    let recp ← IO.ofExcept (planBackendDispatch .hybrid filePath (nativeSummaries ++ fbSummaries) ltoMode)
    return (closedMod, recp)

/-- Ingest the elaborated module and run `IngestValidate.validateDecl` on every declaration. A
    rejected declaration leaves the module as an `ingest_validate_rejected` fallback, so it is never
    proved or compiled; under `--backend=lnir` (or `strict`) it throws. `mutate` corrupts the ingest
    output before validation (negative tests only). -/
def ingestValidatedForMode (filePath : String) (mode : BackendMode) (strict : Bool := false)
    (mutate : LNIR0.Module → LNIR0.Module := id) : CoreM (LNIR0.Module × List (String × String)) := do
  let (rawMod, fallbacks, rejected) ← IngestValidate.ingestValidatedModule filePath "" mutate
  if (strict || mode == .lnir) && !rejected.isEmpty then
    throwError s!"[lean-native] fail-closed: ingest validation rejected {rejected}"
  return (rawMod, fallbacks)

/-- Inspect and classify a `.lean` source file under `mode`, returning `(closedModule, receipt, emittedC)`. -/
def classifyAndEmitSource (filePath : String) (mode : BackendMode) (arch : TargetArch := .x86_64)
    (ltoMode : String := "off") (strict : Bool := false) (mutate : LNIR0.Module → LNIR0.Module := id) :
    IO (LNIR0.Module × BackendReceipt × String) := do
  withElaboratedFile filePath `Main do
    if mode == .lnir then
      let env ← Lean.getEnv
      if env.header.imports.any (fun imp => imp.module != `Init) then
        Lean.throwError "[lean-native] --backend=lnir standalone driver supports only Init imports"
    -- Zero-EmitC `--backend=lnir`: no `EmitC` stock C is generated at all (`stockC = ""`).
    let cOut ← if mode == .lnir then pure "" else Lean.Compiler.LCNF.emitC `Main
    let (rawMod, initFallbacks) ← ingestValidatedForMode filePath mode strict mutate
    let (closedMod, recp) ← classifyFromIngested filePath rawMod initFallbacks mode arch ltoMode
    return (closedMod, recp, cOut)

/-- Pick an available C/LLVM compiler (`clang` preferred for `.ll` and ThinLTO; bundled toolchain `clang` checked first). -/
def resolveClangBin (sysroot : System.FilePath) : IO String := do
  let bundled := sysroot / "bin" / "clang"
  if ← bundled.pathExists then return bundled.toString
  for cand in ["clang", "clang-18", "clang-19"] do
    let probe ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cand}"] }
    if probe.exitCode == 0 && !probe.stdout.trimAscii.isEmpty then
      return probe.stdout.trimAscii.toString
  throw <| IO.userError "[lean-native] clang not found in Lean sysroot or PATH"

def runCheckedCmd (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"[lean-native] command failed ({cmd} {args.toList}): {out.stderr}"
  return out.stdout

/-- Zero-EmitC `--backend=lnir` process entry (`driver_main.c`). Initializes the Lean runtime
    directly (`lean_initialize_runtime_module` + `initialize_Init(1)` — no `initialize_Main` from a
    stock `EmitC` `main.c`), then hands control to `lean_run_main(&run_main, argc, argv)` where the
    `run_main` shim invokes the natively-lowered `_lean_main` in `lnir.o` (building its `List String`
    argument as `lean_alloc_ctor(1,2,0)` nodes of `lean_mk_string(argv[i])` when the ingested `main`
    takes 1 parameter). `main` returns `(int)lean_unbox_uint32(lean_io_result_get_value(res))`: the
    exact `UInt32` exit code for `IO UInt32`, and `0` for `IO Unit` (`Unit.unit` is `lean_box(0)`). -/
def lnirDriverMainC (arityOne : Bool) : String :=
  let mainDecl : String :=
    if arityOne then "extern lean_object * _lean_main(lean_object * args);\n"
    else "extern lean_object * _lean_main(void);\n"
  let runMain : String :=
    if arityOne then
      "static lean_object * run_main(int argc, char ** argv) {\n" ++
      "  lean_object * lst = lean_box(0);\n" ++
      "  int i = argc;\n" ++
      "  while (i > 1) {\n" ++
      "    lean_object * node;\n" ++
      "    i--;\n" ++
      "    node = lean_alloc_ctor(1, 2, 0);\n" ++
      "    lean_ctor_set(node, 0, lean_mk_string(argv[i]));\n" ++
      "    lean_ctor_set(node, 1, lst);\n" ++
      "    lst = node;\n" ++
      "  }\n" ++
      "  return _lean_main(lst);\n" ++
      "}\n"
    else
      "static lean_object * run_main(int argc, char ** argv) {\n" ++
      "  (void)argc;\n" ++
      "  (void)argv;\n" ++
      "  return _lean_main();\n" ++
      "}\n"
  let runRes : String :=
    "  lean_object * mres = lean_run_main(&run_main, argc, argv);\n" ++
    "  lean_finalize_task_manager();\n" ++
    "  if (lean_io_result_is_ok(mres)) {\n" ++
    "    int code = (int)lean_unbox_uint32(lean_io_result_get_value(mres));\n" ++
    "    lean_dec_ref(mres);\n" ++
    "    return code;\n" ++
    "  }\n" ++
    "  lean_io_result_show_error(mres);\n" ++
    "  lean_dec_ref(mres);\n" ++
    "  return 1;\n"
  "#include <lean/lean.h>\n" ++
  "extern void lean_initialize_runtime_module(void);\n" ++
  "extern void lean_io_mark_end_initialization(void);\n" ++
  "extern void lean_init_task_manager(void);\n" ++
  "extern void lean_finalize_task_manager(void);\n" ++
  "extern lean_object * initialize_Init(uint8_t builtin);\n" ++
  mainDecl ++
  "char ** lean_setup_args(int argc, char ** argv);\n" ++
  runMain ++
  "int main(int argc, char ** argv) {\n" ++
  "  argv = lean_setup_args(argc, argv);\n" ++
  "  lean_initialize_runtime_module();\n" ++
  "  lean_object * res = initialize_Init(1);\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  if (!lean_io_result_is_ok(res)) {\n" ++
  "    lean_io_result_show_error(res);\n" ++
  "    lean_dec_ref(res);\n" ++
  "    lean_finalize_task_manager();\n" ++
  "    return 1;\n" ++
  "  }\n" ++
  "  lean_dec_ref(res);\n" ++
  "  lean_init_task_manager();\n" ++
  runRes ++
  "}\n"

/-- Compile and link an already-classified `(nativeMod, receipt, stockC)` bundle to a native binary at `outBin`. -/
def buildExecutableFromClassified (nativeMod : LNIR0.Module) (receipt : BackendReceipt)
    (stockC outBin : String) (arch : TargetArch := TargetArch.hostDefault)
    (optFlag : String := "-O3") (ltoMode : String := "off") :
    IO (LNIR0.Module × String × BackendReceipt) := do
  if ltoMode != "off" && ltoMode != "thin" then
    throw <| IO.userError s!"[lean-native] invalid --lto value '{ltoMode}' (expected 'off' or 'thin')"
  let sysroot ← resolveLeanSysroot
  let clangBin ← resolveClangBin sysroot
  let includeDir := (sysroot / "include").toString
  let clangBuiltinInc := sysroot / "include" / "clang"
  let bundledIncFlags : Array String :=
    if clangBin == (sysroot / "bin" / "clang").toString && (← clangBuiltinInc.pathExists) then
      #["-isystem", clangBuiltinInc.toString]
    else #[]
  let libLeanDir := (sysroot / "lib" / "lean").toString
  let nonce ← IO.monoNanosNow
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let workDir := System.FilePath.mk s!"{tmpBase}/lean-native-build-{nonce}"
  IO.FS.createDirAll workDir
  try
    let overriddenNames := nativeMod.decls.map (·.name)
    let stockCPath := (workDir / "stock.c").toString
    let mainWrapperPath := (workDir / "driver_main.c").toString
    let stockObj := (workDir / "stock.o").toString
    let mainObj := (workDir / "driver_main.o").toString
    let llOutPath := s!"{outBin}.lnir.ll"
    let mut linkInputs : Array String := #[]
    let mut stockHasMain := false
    if receipt.mode == .lnir then
      -- Zero-EmitC `--backend=lnir`: neither `stock.c` nor `stock.o` is emitted or compiled. The
      -- stock entry `_lean_main` lowered natively (see `classifyFromIngested`), so `driver_main.c`
      -- initializes the Lean runtime directly (`initialize_Init(1)`, no `initialize_Main`) and
      -- dispatches `_lean_main` in `lnir.o` through `lean_run_main`.
      let arityOne ←
        match nativeMod.decls.find? (fun d => d.name == "_lean_main") with
        | some md =>
          if md.params.length == 1 then pure true
          else if md.params.length == 0 then pure false
          else throw <| IO.userError "[lean-native] --backend=lnir requires _lean_main with arity 0 or 1"
        | none => throw <| IO.userError "[lean-native] --backend=lnir requires compiled native _lean_main"
      IO.FS.writeFile mainWrapperPath (lnirDriverMainC arityOne)
      let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[mainWrapperPath, "-o", mainObj])
      linkInputs := #[mainObj]
    else
      let effectiveStockC := stripOverriddenCDefs stockC overriddenNames ++
        constReadWrappers nativeMod
      IO.FS.writeFile stockCPath effectiveStockC
      IO.FS.writeFile mainWrapperPath (
        "#include <lean/lean.h>\n" ++
        "extern void lean_initialize_runtime_module(void);\n" ++
        "extern void lean_initialize(void);\n" ++
        "extern void lean_io_mark_end_initialization(void);\n" ++
        "extern void lean_init_task_manager(void);\n" ++
        "extern void lean_finalize_task_manager(void);\n" ++
        "extern lean_object * initialize_Main(uint8_t builtin);\n" ++
        "extern lean_object * _lean_main(void);\n" ++
        "char ** lean_setup_args(int argc, char ** argv);\n" ++
        "int main(int argc, char ** argv) {\n" ++
        "  argv = lean_setup_args(argc, argv);\n" ++
        "  lean_initialize_runtime_module();\n" ++
        "  lean_set_panic_messages(false);\n" ++
        "  lean_object * res = initialize_Main(1);\n" ++
        "  lean_io_mark_end_initialization();\n" ++
        "  if (lean_io_result_is_ok(res)) {\n" ++
        "    lean_dec_ref(res);\n" ++
        "    lean_init_task_manager();\n" ++
        "    res = _lean_main();\n" ++
        "  }\n" ++
        "  lean_finalize_task_manager();\n" ++
        "  if (lean_io_result_is_ok(res)) {\n" ++
        "    lean_dec_ref(res);\n" ++
        "    return 0;\n" ++
        "  } else {\n" ++
        "    lean_io_result_show_error(res);\n" ++
        "    lean_dec_ref(res);\n" ++
        "    return 1;\n" ++
        "  }\n" ++
        "}\n"
      )
      stockHasMain := (effectiveStockC.splitOn "\nint main(").length > 1 || effectiveStockC.startsWith "int main("
      let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[stockCPath, "-o", stockObj])
      if !stockHasMain then
        let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[mainWrapperPath, "-o", mainObj])
      linkInputs := if stockHasMain then #[stockObj] else #[mainObj, stockObj]

    let ltoFlags : Array String := if ltoMode == "thin" then #["-flto=thin"] else #[]

    if !nativeMod.decls.isEmpty then
      let some llText := LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? nativeMod arch
        | throw <| IO.userError "[lean-native] verified LLVMLower failed on closed native cone"
      IO.FS.writeFile llOutPath llText
      let lnirObj := (workDir / "lnir.o").toString
      let rtSrc ← resolveRuntimeCPath
      -- The `lean_native_rt_*` shims are one-line `lean.h` `static inline` wrappers. Linked as a
      -- separate object, every Nat/RC/box op in a native cone becomes an out-of-line call that stock
      -- `EmitC` inlines, so the native cone is slower than the code it replaces. Link the runtime as
      -- builtin bitcode into `lnir.o` instead: shims are inlined and internalized (no `T` symbols), so
      -- no separate `lean_native_rt.o` is linked.
      let rtBc := (workDir / "lean_native_rt.bc").toString
      let _ ← runCheckedCmd clangBin (#["-c", "-emit-llvm", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[rtSrc.toString, "-o", rtBc])
      let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-x", "ir", llOutPath,
        "-Xclang", "-mlink-builtin-bitcode", "-Xclang", rtBc, "-o", lnirObj] ++ ltoFlags)
      -- Verify exact token-level `nm` symbols: `stock.o` keeps 0 overridden definitions (hybrid
      -- only), and `lnir.o` (when not bitcode LTO) defines every native decl as `T` with 0
      -- init/closed symbols leaked.
      if receipt.mode != .lnir then
        let nmArgsStock := if arch.isDarwin then #["-g", stockObj] else #["--defined-only", stockObj]
        let stockSyms := parseNmSymbols (← runCheckedCmd "nm" nmArgsStock) arch.isDarwin
        for d in nativeMod.decls do
          if stockSyms.any (fun (ty, s) => ty != "U" && ty != "u" && s == d.name) then
            throw <| IO.userError s!"[lean-native] stock.o still defines overridden symbol {d.name}"
      if ltoMode == "off" then
        let nmArgsLnir := if arch.isDarwin then #["-g", lnirObj] else #["--defined-only", lnirObj]
        let lnirSyms := parseNmSymbols (← runCheckedCmd "nm" nmArgsLnir) arch.isDarwin
        for d in nativeMod.decls do
          if !lnirSyms.any (fun (ty, s) => ty == "T" && s == d.name) then
            throw <| IO.userError s!"[lean-native] nm verification failed: expected exact T symbol {d.name} in lnir.o"
        for (ty, s) in lnirSyms do
          if ty != "U" && ty != "u" && isInitOrClosedSym s then
            throw <| IO.userError s!"[lean-native] forbidden init/closed symbol {s} leaked into lnir.o"
        if receipt.mode == .lnir then
          let undefSyms := parseNmSymbols (← runCheckedCmd "nm" #["-u", lnirObj]) arch.isDarwin
          for (_, s) in undefSyms do
            if s.startsWith "l_" then
              throw <| IO.userError s!"[lean-native] --backend=lnir lnir.o references external stock-EmitC Lean symbol {s}"
      linkInputs :=
        if receipt.mode == .lnir then #[mainObj, lnirObj]
        else (if stockHasMain then #[] else #[mainObj]) ++ #[lnirObj, stockObj]

    let linkArgs : Array String :=
      #[optFlag] ++ ltoFlags ++ linkInputs ++
      #[s!"-L{libLeanDir}", s!"-Wl,-rpath,{libLeanDir}", "-lleanshared", "-lm", "-lpthread", "-ldl", "-o", outBin]
    let _ ← runCheckedCmd clangBin linkArgs
    return (nativeMod, llOutPath, receipt)
  finally
    match ← IO.getEnv "LEAN_NATIVE_KEEP_WORK_DIR" with | some d => try IO.FS.rename workDir d catch _ => pure () | none => try IO.FS.removeDirAll workDir catch _ => pure ()

/-- Compile and link a `.lean` source file to a native binary at `outBin` under `mode`. -/
def buildExecutable (filePath outBin : String) (mode : BackendMode)
    (arch : TargetArch := TargetArch.hostDefault) (optFlag : String := "-O3")
    (ltoMode : String := "off") : IO (LNIR0.Module × String × BackendReceipt) := do
  let (nativeMod, receipt, stockC) ← classifyAndEmitSource filePath mode arch ltoMode
  buildExecutableFromClassified nativeMod receipt stockC outBin arch optFlag ltoMode

end LeanNative.Driver.BuildExe
