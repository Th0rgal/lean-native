import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.IR.Codec
import LeanNative.Backend.LLVM

/-!
# Backend Mode Interoperability (`--backend=lnir|lake-llvm|hybrid`)

Explicit backend selection and structured receipt generation for `lean-native`:
- `lnir`: verified `LCNF → LNIR → Target-IR` native pipeline (fail-closed on unsupported declarations).
- `lake-llvm`: delegates cleanly to Lean 4's stock Lake/LLVM C/LLVM backend.
- `hybrid`: compiles supported declarations through verified `lnir` and falls back per-decl to
  stock Lake/LLVM for unsupported ABI constructs, emitting a structured JSON receipt
  (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`).

Zero `import Lean`, zero `sorryAx`: usable from both `lean-native-core` and `lean-native`.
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

/-- Monotone callee-closure fixed point: repeatedly prunes candidate declarations whose
    LLVM calls are unsupported relative to `{ optMod with decls := cands }` until the set
    stabilizes. Guarantees that if a sibling callee `f` falls back (due to assurance, RC-ADT,
    or an unsupported external call), every caller `g` of `f` also falls back rather than
    lowering to `@llvm.trap()` when `f` is omitted from the native LLVM module. -/
private def pruneCalleeClosure (optMod : LNIRModule) (arch : TargetArch) (allowRcAdt : Bool) :
    Nat → List LNIRDecl → List LNIRDecl
  | 0, cands => cands
  | fuel + 1, cands =>
    let candMod : LNIRModule := { optMod with decls := cands }
    let localSigs := LeanNative.Backend.LLVM.localScalarSigsOfModule candMod
    let cDecls := LeanNative.Backend.LLVM.closureBoxedDeclsOfModule candMod
    let next := cands.filter fun d =>
      let callErr? :=
        if !allowRcAdt then
          LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl localSigs d arch
        else
          LeanNative.Backend.LLVM.findUnsupportedRcAdtLLVMInDecl localSigs d arch cDecls
      callErr?.isNone
    if next.length == cands.length then cands
    else pruneCalleeClosure optMod arch allowRcAdt fuel next

/-- Classify every declaration in an `LNIRModule` for LLVM native eligibility under
    `(arch, allowRcAdt)`. Refuses assurance laundering by requiring both raw and optimized
    declarations to carry `.verifiedKernelProof` (`A_L3`), then computes the greatest
    callee-closed native subset via `pruneCalleeClosure` so sibling calls among proved
    declarations succeed while callers of fallback declarations also fall back cleanly. -/
def summarizeModuleForBackend (rawMod optMod : LNIRModule)
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) : List BackendDeclSummary :=
  let intrinsicCheck (d : LNIRDecl) : Bool × Option String × Option String :=
    let rawDecl? := rawMod.decls.find? fun rd => rd.name == d.name
    let singleRaw : LNIRModule :=
      { rawMod with decls := match rawDecl? with | some rd => [rd] | none => [d] }
    let hasRcAdt := singleRaw.findRcAdtDecl?.isSome
    let rcReject? : Option String :=
      if allowRcAdt || !hasRcAdt then none
      else some "rc_adt_requires_opt_in"
    let rawVerified := (rawDecl?.map (·.assurance == .verifiedKernelProof)).getD false
    let optVerified := d.assurance == .verifiedKernelProof
    let assuranceReject? : Option String :=
      if rawVerified && optVerified then none
      else
        let rawTag := (rawDecl?.map (toString ·.assurance)).getD "MissingRawDecl"
        some s!"unproved_assurance:raw={rawTag},opt={d.assurance}"
    (rawVerified && optVerified && !hasRcAdt, rcReject?, assuranceReject?)
  let initialCands := optMod.decls.filter fun d =>
    let (_, rcReject?, assuranceReject?) := intrinsicCheck d
    rcReject?.isNone && assuranceReject?.isNone
  let closedDecls :=
    pruneCalleeClosure optMod arch allowRcAdt (optMod.decls.length + 1) initialCands
  let closedMod : LNIRModule := { optMod with decls := closedDecls }
  let closedLocalSigs := LeanNative.Backend.LLVM.localScalarSigsOfModule closedMod
  let closedCDecls := LeanNative.Backend.LLVM.closureBoxedDeclsOfModule closedMod
  let closedNames := closedDecls.map (·.name)
  optMod.decls.map fun d =>
    let (intrinsicallyProved, rcReject?, assuranceReject?) := intrinsicCheck d
    let callReject? : Option String :=
      if !allowRcAdt then
        (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl closedLocalSigs d arch).map
          fun callee => s!"unsupported_llvm_call:{callee}"
      else
        (LeanNative.Backend.LLVM.findUnsupportedRcAdtLLVMInDecl closedLocalSigs d arch closedCDecls).map
          fun callee => s!"unsupported_llvm_call:{callee}"
    let closureReject? : Option String :=
      if closedNames.contains d.name then none else some "callee_closure_pruned"
    let reason? := rcReject? <|> callReject? <|> assuranceReject? <|> closureReject?
    let ok := reason?.isNone
    let isProved := ok && intrinsicallyProved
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
