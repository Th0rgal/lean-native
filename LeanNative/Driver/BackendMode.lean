import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.IR.Codec
import LeanNative.Backend.LLVM
import LeanNative.Driver.HybridFallback

/-!
# Backend Mode Interoperability (`--backend=lnir|lake-llvm|hybrid`)

Explicit backend selection and structured receipt generation for `lean-native`:
- `lnir`: verified `LCNF → LNIR → Target-IR` native pipeline (fail-closed on unsupported declarations).
- `lake-llvm`: delegates cleanly to Lean 4's stock Lake/LLVM C/LLVM backend.
- `hybrid`: compiles supported declarations through verified `lnir` and falls back per-decl to
  stock Lake/LLVM for unsupported ABI constructs, emitting a structured JSON receipt
  (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`).

Zero `sorryAx`: usable from both `lean-native-core` and `lean-native`.
-/

namespace LeanNative.Driver

open LeanNative.IR

/-- Explicit backend compilation mode selected via `--backend=lnir|lake-llvm|hybrid`. -/
inductive BackendMode where
  | lnir
  | lakeLlvm
  | hybrid
  deriving Repr, DecidableEq, Inhabited, BEq

namespace BackendMode

def toCliString : BackendMode → String
  | .lnir => "lnir"
  | .lakeLlvm => "lake-llvm"
  | .hybrid => "hybrid"

instance : ToString BackendMode := ⟨BackendMode.toCliString⟩

def parse? (s : String) : Option BackendMode :=
  match s.trimAscii.toString with
  | "lnir" => some .lnir
  | "lake-llvm" => some .lakeLlvm
  | "hybrid" => some .hybrid
  | _ => none

end BackendMode

/-- Parse `--backend=<mode>` or `--backend <mode>` from CLI arguments.
    Fails closed on missing values, unknown backend names, or conflicting repeated flags. -/
def parseBackendModeFlag (args : List String) (defaultMode : BackendMode := .lnir) :
    Except String BackendMode :=
  let rec go : List String → Option BackendMode → Except String BackendMode
    | [], acc => .ok (acc.getD defaultMode)
    | a :: rest, acc =>
      if a.startsWith "--backend=" then
        let raw := (a.drop 10).toString
        match BackendMode.parse? raw with
        | none =>
          .error s!"[lean-native] unknown --backend value '{raw}' (expected: lnir | lake-llvm | hybrid)"
        | some m =>
          match acc with
          | some prev =>
            if prev == m then go rest acc
            else .error s!"[lean-native] conflicting --backend flags: '{prev}' vs '{m}'"
          | none => go rest (some m)
      else if a == "--backend" then
        match rest with
        | [] =>
          .error "[lean-native] --backend requires a value (lnir | lake-llvm | hybrid)"
        | v :: tail =>
          if v.startsWith "-" then
            .error s!"[lean-native] --backend requires a value (lnir | lake-llvm | hybrid), got flag '{v}'"
          else
            match BackendMode.parse? v with
            | none =>
              .error s!"[lean-native] unknown --backend value '{v}' (expected: lnir | lake-llvm | hybrid)"
            | some m =>
              match acc with
              | some prev =>
                if prev == m then go tail acc
                else .error s!"[lean-native] conflicting --backend flags: '{prev}' vs '{m}'"
              | none => go tail (some m)
      else
        go rest acc
  go args none

/-- Per-declaration backend eligibility record used to compute deterministic dispatch plans
    and structured receipts across `lnir`, `lake-llvm`, and `hybrid` modes. -/
structure BackendDeclSummary where
  name : String
  proved : Bool
  compiledNative : Bool
  fallbackReason? : Option String := none
  deriving Repr, DecidableEq, Inhabited, BEq

def BackendDeclSummary.isSupportedNative (d : BackendDeclSummary) : Bool :=
  d.compiledNative && d.fallbackReason?.isNone

/-- Structured dispatch receipt for `--backend=lnir|lake-llvm|hybrid`.
    `fullyProvedClosure` is true iff the closure is non-empty, has zero stock fallbacks,
    every compiled declaration is kernel-proved, and the backend is not stock `lake-llvm`. -/
structure BackendReceipt where
  mode : BackendMode
  moduleName : String
  provedDecls : List String
  compiledDecls : List String
  fallbackDecls : List String
  fullyProvedClosure : Bool
  deriving Repr, DecidableEq, Inhabited, BEq

private def jsonStrArray (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map fun s => s!"\"{LeanNative.IR.jsonEscape s}\"") ++ "]"

def BackendReceipt.toJson (r : BackendReceipt) : String :=
  s!"\{\"backend\":\"{r.mode.toCliString}\"," ++
  s!"\"module\":\"{LeanNative.IR.jsonEscape r.moduleName}\"," ++
  s!"\"proved_decls\":{jsonStrArray r.provedDecls}," ++
  s!"\"compiled_decls\":{jsonStrArray r.compiledDecls}," ++
  s!"\"fallback_decls\":{jsonStrArray r.fallbackDecls}," ++
  s!"\"proved_count\":{r.provedDecls.length}," ++
  s!"\"compiled_count\":{r.compiledDecls.length}," ++
  s!"\"fallback_count\":{r.fallbackDecls.length}," ++
  s!"\"fully_proved_closure\":{r.fullyProvedClosure}}"

/-- Compute the deterministic dispatch plan and receipt for `mode` over `decls`.
    - `lnir`: fails closed if any declaration is unsupported natively.
    - `lakeLlvm`: delegates all declarations cleanly to stock Lake/LLVM (`fully_proved_closure = false`).
    - `hybrid`: compiles supported declarations through verified `lnir` and routes unsupported
      declarations to stock Lake/LLVM fallback. -/
def planBackendDispatch (mode : BackendMode) (moduleName : String)
    (decls : List BackendDeclSummary) : Except String BackendReceipt :=
  match mode with
  | .lnir =>
    let unsupported := decls.filter fun d => !d.isSupportedNative
    if !unsupported.isEmpty then
      let names := String.intercalate ", " (unsupported.map (·.name))
      .error s!"[lean-native] --backend=lnir rejected unsupported declaration(s): {names}"
    else
      let compiled := decls.map (·.name)
      let proved := (decls.filter (·.proved)).map (·.name)
      .ok {
        mode := .lnir
        moduleName
        provedDecls := proved
        compiledDecls := compiled
        fallbackDecls := []
        fullyProvedClosure := !compiled.isEmpty && proved.length == compiled.length
      }
  | .lakeLlvm =>
    .ok {
      mode := .lakeLlvm
      moduleName
      provedDecls := []
      compiledDecls := []
      fallbackDecls := decls.map (·.name)
      fullyProvedClosure := false
    }
  | .hybrid =>
    let nativeDecls := decls.filter BackendDeclSummary.isSupportedNative
    let fallback := decls.filter fun d => !d.isSupportedNative
    let compiled := nativeDecls.map (·.name)
    let proved := (nativeDecls.filter (·.proved)).map (·.name)
    let fallbackNames := fallback.map (·.name)
    .ok {
      mode := .hybrid
      moduleName
      provedDecls := proved
      compiledDecls := compiled
      fallbackDecls := fallbackNames
      fullyProvedClosure :=
        fallbackNames.isEmpty && !compiled.isEmpty && proved.length == compiled.length
    }

/-- Reserved C / LLVM / Lean runtime entrypoints and helper names that a user declaration
    must never claim as its lowered native symbol (`WholeModuleClosure.isSafeLocalSym` plus
    `LLVM.lean` pre-defined runtime helpers, `leansys_select_isa`, LLVM intrinsics, libc,
    and process entrypoints). -/
def reservedUserNativeSymbols : List String :=
  ["main", "run_main", "malloc", "free", "abort", "memcpy", "memset", "memcmp", "exit"]

/-- Canonical safety predicate for a lowered user native symbol name:
    - satisfies `WholeModuleClosure.isSafeLocalSym` (`!sym.isEmpty && !sym.startsWith "lean_"`),
    - excludes `_lean_*` (`_lean_main`, `_lean_native_lib_*`), `leansys_*`, `llvm.*`,
    - excludes Lean module init / closed-const symbols (`HybridFallback.isInitOrClosedSymbol`),
    - excludes reserved libc / process entrypoint symbols (`reservedUserNativeSymbols`). -/
def isSafeUserNativeSymbol (sym : String) : Bool :=
  let san := LeanNative.Backend.LLVM.sanitizeSymbol sym
  !sym.isEmpty &&
  !sym.startsWith "lean_" && !san.startsWith "lean_" &&
  !sym.startsWith "_lean_" && !san.startsWith "_lean_" &&
  !sym.startsWith "leansys_" && !san.startsWith "leansys_" &&
  !sym.startsWith "llvm." && !san.startsWith "llvm." &&
  !LeanNative.Driver.HybridFallback.isInitOrClosedSymbol sym &&
  !LeanNative.Driver.HybridFallback.isInitOrClosedSymbol san &&
  !(reservedUserNativeSymbols.contains sym) &&
  !(reservedUserNativeSymbols.contains san)

/-- Return all declaration names appearing more than once in `decls`. -/
def duplicateDeclNames (decls : List LNIRDecl) : List String :=
  let names := decls.map (·.name)
  (names.filter fun nm => (names.filter (· == nm)).length > 1).eraseDups

/-- Fail-closed module symbol hygiene check: rejects duplicate lowered symbols and reserved/unsafe
    user native symbols (preventing `WholeModuleClosure` Mutant M3 interception, LLVM redefinition
    crashes, and `llvm.trap()` miscompiles). -/
def checkModuleSymbolsSafeAndDistinct (m : LNIRModule) (allowClosureWrappers : Bool := false) :
    Option String :=
  match duplicateDeclNames m.decls with
  | dup :: _ =>
    some s!"duplicate lowered symbol '{dup}' in module '{m.moduleName}'"
  | [] =>
    match m.decls.find? fun d =>
      !isSafeUserNativeSymbol d.name &&
      !(allowClosureWrappers && LeanNative.Backend.LLVM.isClosureBoxedWrapperName d.name) with
    | some bad =>
      some s!"reserved or unsafe user symbol '{bad.name}' in module '{m.moduleName}'"
    | none => none

private def isPureStage1BScalarType : LNIRType → Bool
  | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .unit => true
  | .tuple fs => !fs.isEmpty && fs.all fun f =>
      match f with
      | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .unit => true
      | _ => false
  | _ => false

/-- Exhaustive positive Stage-1B binary-operator whitelist (no catch-all). -/
private def binOpIsPureStage1B : BinOp → Bool
  | .add | .sub | .mul | .div | .mod | .bitAnd | .bitOr | .bitXor
  | .shl | .shr | .sar | .eq | .lt | .le => true
  | .addChecked256 | .subChecked256 | .mulChecked256
  | .clmul64 | .clmul64Hi | .gf2Affine | .eor3 => false

/-- Exhaustive positive Stage-1B unary-operator whitelist (no catch-all). -/
private def unaryOpIsPureStage1B : UnaryOp → Bool
  | .not | .neg => true
  | .clz256 => false

private def scalarIsPureStage1B : ScalarExpr → Bool
  | .constU64 _ | .constBool _ | .var _ => true
  | .binOp op lhs rhs => binOpIsPureStage1B op && scalarIsPureStage1B lhs && scalarIsPureStage1B rhs
  | .unaryOp op arg => unaryOpIsPureStage1B op && scalarIsPureStage1B arg
  | .select c t e => scalarIsPureStage1B c && scalarIsPureStage1B t && scalarIsPureStage1B e
  | .fma a b c => scalarIsPureStage1B a && scalarIsPureStage1B b && scalarIsPureStage1B c

/-- Exhaustive positive Stage-1B expression whitelist (no catch-all): explicitly rejects
    `.constU256`, `.mulDivDown`, `.mulDivUp`, `.storageLoad`, `.storageStore`, heap/RC/ctor,
    `sarray`/raw-memory, boxing, and `@[extern]` calls. -/
private def exprIsPureStage1B : LNIRExpr → Bool
  | .scalar se => scalarIsPureStage1B se
  | .mkTuple _ | .projTuple _ _ => true
  | .call callee _ retTy isExt => !isExt && isSafeUserNativeSymbol callee && isPureStage1BScalarType retTy
  | .constU256 _ | .mulDivDown _ _ _ | .mulDivUp _ _ _
  | .storageLoad _ _ | .storageStore _ _ _
  | .allocCtor _ _ _ | .ctorGetObj _ _ | .ctorGetScalar _ _ _
  | .isExclusive _ | .sarrayLen _ | .sarrayDataPtr _ _ | .sarrayEnsureExclusive _ _
  | .sarrayGet _ _ _ | .sarraySet _ _ _ _ | .rawLoad _ _ _
  | .boxScalar _ _ | .unboxScalar _ _ => false

/-- Exhaustive positive Stage-1B code whitelist (no catch-all): explicitly rejects `.rawStore`,
    `.incRef`, `.decRef`, `.seqFor`, and `.parFor`. -/
private def codeIsPureStage1B : LNIRCode → Bool
  | .letBind _ ty rhs k => isPureStage1BScalarType ty && exprIsPureStage1B rhs && codeIsPureStage1B k
  | .ite _ t e => codeIsPureStage1B t && codeIsPureStage1B e
  | .ret _ | .unreachable => true
  | .rawStore _ _ _ _ _ | .incRef _ _ _ | .decRef _ _ _
  | .seqFor _ _ _ _ _ _ _ _ | .parFor _ _ _ _ _ _ => false

/-- Stamp `.verifiedKernelProof` (`A_L3`) on LCNF-ingested `.lean` declarations ONLY when an exact
    direct uncompressed `RealLCNFBridge.lowerRealLCNFDecl` witness `w ∈ directWitnesses` matches
    `(d.params, d.retTy, d.body)` verbatim — excluding TV-compressed (`compressScalarCode`) bodies,
    `JpOutline` trusted-prepass declarations/synthesized helpers, `normalizeAndInlineLocalDefs`
    rewrites, unsafe/reserved or colliding symbols, Stage 1D RC-ADT, `@[extern]`/runtime shims,
    slices, EVM/256-bit/GPU-parallel ops, and GF-SIMD intrinsics. -/
def classifyIngestedStage1BDecl (allowRcAdt : Bool) (directWitnesses : List LNIRDecl)
    (d : LNIRDecl) (dupNames : List String := []) : LNIRDecl :=
  let witnessMatches :=
    match directWitnesses.filter (fun w => w.name == d.name) with
    | [w] => d.params == w.params && d.retTy == w.retTy && d.body == w.body
    | _ => false
  let eligible :=
    !allowRcAdt &&
    isSafeUserNativeSymbol d.name &&
    !(dupNames.contains d.name) &&
    witnessMatches &&
    d.assurance == .tested &&
    !d.containsRcAdt &&
    d.params.all (fun p => isPureStage1BScalarType p.ty) &&
    isPureStage1BScalarType d.retTy &&
    codeIsPureStage1B d.body
  if eligible then { d with assurance := .verifiedKernelProof } else d

def classifyIngestedStage1BModule (allowRcAdt : Bool) (directWitnesses : List LNIRDecl) (m : LNIRModule) : LNIRModule :=
  let dupNames := (duplicateDeclNames m.decls ++ duplicateDeclNames directWitnesses).eraseDups
  { m with decls := m.decls.map (classifyIngestedStage1BDecl allowRcAdt directWitnesses · dupNames) }

/-- Collect every call `(callee, isExtern)` appearing anywhere inside an `LNIRCode` block. -/
private def collectAllCalls : LNIRCode → List (String × Bool)
  | .letBind _ _ (.call callee _ _ isExt) k => (callee, isExt) :: collectAllCalls k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    collectAllCalls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => collectAllCalls t ++ collectAllCalls e
  | .ret _ | .unreachable => []

/-- Monotone greatest fixed point for `proved_decls`: starting from natively-compilable
    declarations that are intrinsically kernel-proved (`A_L3`, zero RC-ADT, safe unique symbol),
    iteratively removes any declaration that calls an `@[extern]` function, an unsafe/reserved
    symbol, or any callee outside the current proved subset. -/
private def pruneProvedClosure : Nat → List LNIRDecl → List LNIRDecl
  | 0, cands => cands
  | fuel + 1, cands =>
    let provedNames := cands.map (·.name)
    let next := cands.filter fun d =>
      isSafeUserNativeSymbol d.name &&
      (collectAllCalls d.body).all fun (callee, isExt) =>
        !isExt && isSafeUserNativeSymbol callee && provedNames.contains callee
    if next.length == cands.length then cands
    else pruneProvedClosure fuel next

/-- Monotone callee-closure fixed point: repeatedly prunes candidate declarations whose
    LLVM calls are unsupported relative to `{ optMod with decls := cands }` (or, in hybrid mode,
    whose bodies contain raw scalar-to-pointer coercions against the candidate signature table)
    until the candidate set stabilizes. Guarantees that if a sibling callee `f` falls back,
    every caller `g` of `f` also falls back rather than lowering to `@llvm.trap()` when `f` is
    omitted from the native LLVM module. -/
private def pruneCalleeClosure (optMod : LNIRModule) (arch : TargetArch) (allowRcAdt : Bool)
    (checkHybridCoercion : Bool) : Nat → List LNIRDecl → List LNIRDecl
  | 0, cands => cands
  | fuel + 1, cands =>
    let allModNames := optMod.decls.map (·.name)
    let candNames := cands.map (·.name)
    let candMod : LNIRModule := { optMod with decls := cands }
    let localSigs := LeanNative.Backend.LLVM.localScalarSigsOfModule candMod
    let cDecls := LeanNative.Backend.LLVM.closureBoxedDeclsOfModule candMod
    let sigMap : Std.HashMap String (List LNIRType × LNIRType) :=
      if checkHybridCoercion then
        localSigs.foldl (fun acc (nm, ps, r) => acc.insert nm (ps, r)) {}
      else {}
    let next := cands.filter fun d =>
      let callErr? :=
        if !allowRcAdt then
          LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl localSigs d arch
        else
          LeanNative.Backend.LLVM.findUnsupportedRcAdtLLVMInDecl localSigs d arch cDecls
      let callsDroppedSibling :=
        (collectAllCalls d.body).any fun (callee, isExt) =>
          !isExt && allModNames.contains callee && !candNames.contains callee
      let coercionBad := checkHybridCoercion &&
        LeanNative.Driver.HybridFallback.declHasScalarToPtrCoercion sigMap d
      callErr?.isNone && !callsDroppedSibling && !coercionBad
    if next.length == cands.length then cands
    else pruneCalleeClosure optMod arch allowRcAdt checkHybridCoercion fuel next

/-- Classify every declaration in an `LNIRModule` for LLVM native eligibility under
    `(arch, allowRcAdt, mode, checkStockLinkAbi)`.
    - `proved` (`isProved`): strictly requires `.verifiedKernelProof` (`A_L3`) on BOTH raw and
      optimized declarations and zero RC-ADT (anti-laundering).
    - `compiledNative` (`isCompilableNative`): allows `.verifiedKernelProof` (`A_L3`), plus
      `A_L2` (`translationValidated`) under `.hybrid` and opted-in RC-ADT when `allowRcAdt = true`
      (with `proved = false` and `fully_proved_closure = false`). Never accepts `A_L1`
      (`unverifiedFallback`), `.unsupported`, or unopted RC-ADT; under `.lnir` without
      `allowRcAdt`, rejects any non-`A_L3` declaration fail-closed.
    - Under `.hybrid`, also applies `HybridFallback` ABI/layout guards (`isInitOrClosedSymbol`,
      `codeHasCtorScalarLayout`, `declHasScalarToPtrCoercion`, and full `hybridDeclAbiReason?`
      when `checkStockLinkAbi = true`) before computing the monotone callee-closure fixed point. -/
def summarizeModuleForBackend (rawMod optMod : LNIRModule)
    (arch : TargetArch := .host) (allowRcAdt : Bool := false)
    (mode : BackendMode := .lnir) (checkStockLinkAbi : Bool := false) : List BackendDeclSummary :=
  let isHybrid := mode == .hybrid
  let dupNames := (duplicateDeclNames rawMod.decls ++ duplicateDeclNames optMod.decls).eraseDups
  let intrinsicCheck (d : LNIRDecl) : Bool × Option String × Option String × Option String × Option String :=
    let symbolReject? : Option String :=
      if dupNames.contains d.name then some "duplicate_symbol"
      else if !isSafeUserNativeSymbol d.name &&
          !(allowRcAdt && LeanNative.Backend.LLVM.isClosureBoxedWrapperName d.name) then
        some "reserved_or_unsafe_symbol"
      else none
    let rawDecl? :=
      match rawMod.decls.filter fun rd => rd.name == d.name with
      | [rd] => some rd
      | _ => none
    let singleRaw : LNIRModule :=
      { rawMod with decls := match rawDecl? with | some rd => [rd] | none => [d] }
    let hasRcAdt := singleRaw.findRcAdtDecl?.isSome
    let rcReject? : Option String :=
      if allowRcAdt || !hasRcAdt then none
      else some "rc_adt_requires_opt_in"
    let rawAssurance? := rawDecl?.map (·.assurance)
    let rawVerified := rawAssurance? == some .verifiedKernelProof
    let optVerified := d.assurance == .verifiedKernelProof
    let laundered := optVerified && !rawVerified
    let rawCompilableOptInRc :=
      rawAssurance? == some .verifiedKernelProof ||
      rawAssurance? == some .translationValidated ||
      rawAssurance? == some .tested
    let optCompilableOptInRc :=
      d.assurance == .verifiedKernelProof ||
      d.assurance == .translationValidated ||
      d.assurance == .tested
    let hybridL2Ok :=
      isHybrid &&
      (rawAssurance? == some .verifiedKernelProof || rawAssurance? == some .translationValidated) &&
      d.assurance == .translationValidated
    let optInRcOk :=
      allowRcAdt && hasRcAdt && !laundered && rawCompilableOptInRc && optCompilableOptInRc
    let assuranceCompilable :=
      (rawVerified && optVerified) || hybridL2Ok || optInRcOk
    let assuranceReject? : Option String :=
      if assuranceCompilable then none
      else
        let rawTag := (rawAssurance?.map toString).getD "MissingRawDecl"
        some s!"unproved_assurance:raw={rawTag},opt={d.assurance}"
    let hybridAbiReject? : Option String :=
      if !isHybrid then none
      else if LeanNative.Driver.HybridFallback.isInitOrClosedSymbol d.name then
        some "init_or_closed_const"
      else if checkStockLinkAbi then
        LeanNative.Driver.HybridFallback.hybridDeclAbiReason? d
      else if LeanNative.Driver.HybridFallback.codeHasCtorScalarLayout d.body then
        some "ctor_scalar_layout_abi"
      else none
    let safeProved :=
      symbolReject?.isNone && isSafeUserNativeSymbol d.name && rawVerified && optVerified && !hasRcAdt
    (safeProved, symbolReject?, rcReject?, assuranceReject?, hybridAbiReject?)
  let initialCands := optMod.decls.filter fun d =>
    let (_, symbolReject?, rcReject?, assuranceReject?, hybridAbiReject?) := intrinsicCheck d
    symbolReject?.isNone && rcReject?.isNone && assuranceReject?.isNone && hybridAbiReject?.isNone
  let checkHybridCoercion := isHybrid && (checkStockLinkAbi || allowRcAdt)
  let closedDecls :=
    pruneCalleeClosure optMod arch allowRcAdt checkHybridCoercion (optMod.decls.length + 1) initialCands
  let closedMod : LNIRModule := { optMod with decls := closedDecls }
  let closedLocalSigs := LeanNative.Backend.LLVM.localScalarSigsOfModule closedMod
  let closedCDecls := LeanNative.Backend.LLVM.closureBoxedDeclsOfModule closedMod
  let closedSigMap : Std.HashMap String (List LNIRType × LNIRType) :=
    if checkHybridCoercion then
      closedLocalSigs.foldl (fun acc (nm, ps, r) => acc.insert nm (ps, r)) {}
    else {}
  let closedNames := closedDecls.map (·.name)
  let initialProvedCands := closedDecls.filter fun d =>
    let (intrinsicallyProved, _, _, _, _) := intrinsicCheck d
    intrinsicallyProved
  let provedClosedDecls :=
    pruneProvedClosure (closedDecls.length + 1) initialProvedCands
  let provedClosedNames := provedClosedDecls.map (·.name)
  optMod.decls.map fun d =>
    let (intrinsicallyProved, symbolReject?, rcReject?, assuranceReject?, hybridAbiReject?) := intrinsicCheck d
    let callReject? : Option String :=
      if !allowRcAdt then
        (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl closedLocalSigs d arch).map
          fun callee => s!"unsupported_llvm_call:{callee}"
      else
        (LeanNative.Backend.LLVM.findUnsupportedRcAdtLLVMInDecl closedLocalSigs d arch closedCDecls).map
          fun callee => s!"unsupported_llvm_call:{callee}"
    let coercionReject? : Option String :=
      if checkHybridCoercion && LeanNative.Driver.HybridFallback.declHasScalarToPtrCoercion closedSigMap d then
        some "scalar_to_ptr_coercion_abi"
      else none
    let closureReject? : Option String :=
      if closedNames.contains d.name then none else some "callee_closure_pruned"
    let reason? :=
      symbolReject? <|> rcReject? <|> hybridAbiReject? <|>
      coercionReject? <|> callReject? <|> assuranceReject? <|> closureReject?
    let ok := reason?.isNone
    let isProved := ok && intrinsicallyProved && provedClosedNames.contains d.name
    {
      name := d.name
      proved := isProved
      compiledNative := ok
      fallbackReason? := reason?
    }

/-- Plain-Lean invariant: `.lnir` mode never emits fallback declarations when it succeeds. -/
theorem lnir_mode_zero_fallback (modName : String) (decls : List BackendDeclSummary)
    (r : BackendReceipt) (h : planBackendDispatch .lnir modName decls = .ok r) :
    r.fallbackDecls = [] := by
  simp only [planBackendDispatch] at h
  by_cases hne : !(decls.filter fun d => !d.isSupportedNative).isEmpty
  · simp [hne] at h
  · simp [hne] at h
    rw [← h]

/-- Plain-Lean invariant: `.lakeLlvm` delegation never claims `fullyProvedClosure = true`. -/
theorem lakeLlvm_mode_never_fully_proved (modName : String) (decls : List BackendDeclSummary)
    (r : BackendReceipt) (h : planBackendDispatch .lakeLlvm modName decls = .ok r) :
    r.fullyProvedClosure = false := by
  simp only [planBackendDispatch] at h
  injection h with hr
  rw [← hr]

private theorem filter_partition_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := filter_partition_length p xs
    cases hb : p x <;> simp [hb, List.length_cons] <;> omega

/-- Plain-Lean invariant: `.hybrid` mode partitions every declaration into compiled or fallback. -/
theorem hybrid_mode_partition_counts (modName : String) (decls : List BackendDeclSummary)
    (r : BackendReceipt) (h : planBackendDispatch .hybrid modName decls = .ok r) :
    r.compiledDecls.length + r.fallbackDecls.length = decls.length := by
  simp only [planBackendDispatch] at h
  injection h with hr
  rw [← hr]
  simp only [List.length_map]
  exact filter_partition_length BackendDeclSummary.isSupportedNative decls

end LeanNative.Driver
