import LeanNative.Backend.ExtAttrs

/-!
# Backend Mode & Structured Dispatch Receipts (`LeanNative.Driver.BackendMode`)

Models `--backend=lnir|lake-llvm|hybrid` and enforces disjoint declaration accounting:
- `proved_decls` (`ast_roundtrip_verified_decls`): declarations lowered exclusively through the
  `ppModule_roundtrip`-verified `LCNF → LNIR0 → LLVMAst` path (`0` unverified string emission,
  `0` `@llvm.trap` stubs, `RuntimeAbi`-checked externs; per-cone `OmniEval`/`VeIR` semantic
  equivalence certificates are emitted separately by `lean-native optimize` into `certs/`).
- `compiled_decls`: declarations compiled natively via `LNIR0`.
- `fallback_decls`: declarations delegated to stock Lake/LLVM (init/closed constants, closures, `IO`/`Float` wrappers, `unsafe`).
- `fully_proved_closure`: `true` iff `mode != .lakeLlvm`, `!compiledDecls.isEmpty`, `fallbackDecls.isEmpty`, and `provedDecls.length == compiledDecls.length`.
- `policy_excluded_fallbacks` / `unexplained_fallbacks`: the Wave 1 row-4 split of `fallback_decls`. Only two
  classes are excluded, each by name and with a stated reason (`FallbackClass`): the stock entry `_lean_main`
  and declarations the elaborated environment marks `unsafe` (stock backend by policy). Everything else is
  `unexplained` and fails `row4_gate_holds`.
-/

namespace LeanNative.Driver

inductive BackendMode where
  | lnir
  | lakeLlvm
  | hybrid
  deriving Repr, DecidableEq, Inhabited, BEq

namespace BackendMode

def asString : BackendMode → String
  | .lnir     => "lnir"
  | .lakeLlvm => "lake-llvm"
  | .hybrid   => "hybrid"

instance : ToString BackendMode := ⟨asString⟩

def parse? : String → Option BackendMode
  | "lnir" => some .lnir
  | "lake-llvm" | "lake_llvm" | "stock" => some .lakeLlvm
  | "hybrid" => some .hybrid
  | _ => none

end BackendMode

/-- Parse `--backend=<mode>` or `--backend <mode>` from CLI arguments, failing closed on unknown values. -/
def parseBackendModeArgs (args : List String) (defaultMode : BackendMode := .lnir) :
    Except String BackendMode :=
  let rec go : List String → Option BackendMode → Except String BackendMode
    | [], acc => .ok (acc.getD defaultMode)
    | "--backend" :: val :: rest, _ =>
      match BackendMode.parse? val with
      | some m => go rest (some m)
      | none => .error s!"[lean-native] invalid --backend value '{val}' (expected lnir, lake-llvm, or hybrid)"
    | ["--backend"], _ =>
      .error "[lean-native] --backend requires a mode argument (lnir, lake-llvm, or hybrid)"
    | tok :: rest, acc =>
      if tok.startsWith "--backend=" then
        let val := (tok.drop 10).toString
        match BackendMode.parse? val with
        | some m => go rest (some m)
        | none => .error s!"[lean-native] invalid --backend value '{val}' (expected lnir, lake-llvm, or hybrid)"
      else
        go rest acc
  go args none

structure BackendDeclSummary where
  name            : String
  proved          : Bool
  compiledNative  : Bool
  fallbackReason? : Option String := none
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The stock C entry symbol. `BuildExe.closeNativeCone` drops it by design (`d.name != "_lean_main"`):
    process entry, argument setup, and `IO` result handling stay in the stock `driver_main.c`. -/
def stockEntrySym : String := "_lean_main"

/-- How one `fallback_decls` entry is accounted for by the Wave 1 row-4 predicate. -/
inductive FallbackClass where
  | stockEntry
  | unsafeByPolicy
  | unexplained
  deriving Repr, DecidableEq, Inhabited, BEq

namespace FallbackClass

def asString : FallbackClass → String
  | .stockEntry     => "stock_entry"
  | .unsafeByPolicy => "unsafe_by_policy"
  | .unexplained    => "unexplained"

instance : ToString FallbackClass := ⟨asString⟩

end FallbackClass

/-- Classify fallback symbol `sym` against the two named exclusions: the stock entry, and any symbol in
    `unsafeSyms` (supplied by the caller from the elaborated environment's `ConstantInfo.isUnsafe`). -/
def classifyFallback (unsafeSyms : List String) (sym : String) : FallbackClass :=
  if sym == stockEntrySym then .stockEntry
  else if unsafeSyms.contains sym then .unsafeByPolicy
  else .unexplained

structure BackendReceipt where
  mode               : BackendMode
  moduleName         : String
  ltoMode            : String := "off"
  provedDecls        : List String
  compiledDecls      : List String
  fallbackDecls      : List String
  fullyProvedClosure : Bool
  policyExcludedFallbacks : List (String × FallbackClass) := []
  unexplainedFallbacks    : List String := []
  deriving Repr, DecidableEq, Inhabited, BEq

namespace BackendReceipt

/-- Re-split `fallbackDecls` into the two named policy classes and the unexplained remainder. -/
def withPolicy (r : BackendReceipt) (unsafeSyms : List String) : BackendReceipt :=
  let classified := r.fallbackDecls.map fun n => (n, classifyFallback unsafeSyms n)
  { r with
    policyExcludedFallbacks := classified.filter (fun (_, c) => c != .unexplained)
    unexplainedFallbacks := classified.filterMap fun (n, c) => if c == .unexplained then some n else none }

/-- The amended Wave 1 row-4 predicate: at least one declaration is claimed proved, and no fallback is
    outside the two named policy classes. -/
def row4GateHolds (r : BackendReceipt) : Bool :=
  !r.provedDecls.isEmpty && r.unexplainedFallbacks.isEmpty

private def escJson (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else acc.push c

private def strArrJson (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map fun s => s!"\"{escJson s}\"") ++ "]"

private def classArrJson (xs : List (String × FallbackClass)) : String :=
  "[" ++ String.intercalate ","
    (xs.map fun (n, c) => s!"\{\"name\":\"{escJson n}\",\"class\":\"{c.asString}\"}") ++ "]"

def toJson (r : BackendReceipt) : String :=
  s!"\{\"backend\":\"{r.mode.asString}\"," ++
  s!"\"module\":\"{escJson r.moduleName}\"," ++
  s!"\"lto_mode\":\"{escJson r.ltoMode}\"," ++
  s!"\"proved_decls\":{strArrJson r.provedDecls}," ++
  s!"\"ast_roundtrip_verified_decls\":{strArrJson r.provedDecls}," ++
  s!"\"compiled_decls\":{strArrJson r.compiledDecls}," ++
  s!"\"fallback_decls\":{strArrJson r.fallbackDecls}," ++
  s!"\"proved_count\":{r.provedDecls.length}," ++
  s!"\"compiled_count\":{r.compiledDecls.length}," ++
  s!"\"fallback_count\":{r.fallbackDecls.length}," ++
  s!"\"fully_proved_closure\":{r.fullyProvedClosure}," ++
  s!"\"policy_excluded_fallbacks\":{classArrJson r.policyExcludedFallbacks}," ++
  s!"\"unexplained_fallbacks\":{strArrJson r.unexplainedFallbacks}," ++
  s!"\"policy_excluded_fallback_count\":{r.policyExcludedFallbacks.length}," ++
  s!"\"unexplained_fallback_count\":{r.unexplainedFallbacks.length}," ++
  s!"\"row4_gate_holds\":{r.row4GateHolds}}"

end BackendReceipt

/-- Wrap a constructed receipt in `Except`, applying the fail-closed default policy (only the stock
    entry is excluded when the caller supplies no environment-derived `unsafe` symbols). -/
private def mkReceipt (r : BackendReceipt) : Except String BackendReceipt := .ok (r.withPolicy [])

/-- Construct a fail-closed `BackendReceipt` from per-declaration classification summaries. -/
def planBackendDispatch (mode : BackendMode) (moduleName : String)
    (decls : List BackendDeclSummary) (ltoMode : String := "off") : Except String BackendReceipt :=
  if ltoMode != "off" && ltoMode != "thin" then
    .error s!"[lean-native] invalid --lto value '{ltoMode}' (expected 'off' or 'thin')"
  else match mode with
  | .lakeLlvm =>
    let fb := decls.map (·.name)
    mkReceipt {
      mode := .lakeLlvm
      moduleName := moduleName
      ltoMode := ltoMode
      provedDecls := []
      compiledDecls := []
      fallbackDecls := fb
      fullyProvedClosure := false
    }
  | .lnir =>
    let fallbacks := decls.filter (!·.compiledNative)
    if let fb :: _ := fallbacks then
      let why := fb.fallbackReason?.getD "unsupported_construct"
      .error s!"[lean-native] --backend=lnir fail-closed: declaration '{fb.name}' cannot lower natively ({why})"
    else
      let proved := (decls.filter (·.proved)).map (·.name)
      let compiled := (decls.filter (·.compiledNative)).map (·.name)
      let full := !compiled.isEmpty && proved.length == compiled.length
      mkReceipt {
        mode := .lnir
        moduleName := moduleName
        ltoMode := ltoMode
        provedDecls := proved
        compiledDecls := compiled
        fallbackDecls := []
        fullyProvedClosure := full
      }
  | .hybrid =>
    let proved := (decls.filter (fun d => d.compiledNative && d.proved)).map (·.name)
    let compiled := (decls.filter (·.compiledNative)).map (·.name)
    let fallback := (decls.filter (!·.compiledNative)).map (·.name)
    let full := !compiled.isEmpty && fallback.isEmpty && proved.length == compiled.length
    mkReceipt {
      mode := .hybrid
      moduleName := moduleName
      ltoMode := ltoMode
      provedDecls := proved
      compiledDecls := compiled
      fallbackDecls := fallback
      fullyProvedClosure := full
    }

end LeanNative.Driver
