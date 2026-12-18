import Wave3Dogfood.ReceiptGate
import Wave3Dogfood.SdfLayout

/-!
# Rejection tests for the dogfood audit and receipt gate (`Wave3Dogfood.AuditRejectionTests`)

Compile-time probes for `LeanNative.Proofs.csimpRootViolations` and
`#verify_lean_native_axioms for`, the audit behind `Wave3Dogfood.Audit*`:

1. Positive control: the registered `SdfLayout` theorem is accepted, so the rejections below are
   not vacuous.
2. A forged `@[csimp]` theorem with the statement of `sdfRoundedRect16_csimp` and a proof that is
   the escape-hatch constant of an unfinished proof is rejected.
3. A forged `@[csimp]` theorem that reaches, through an auxiliary lemma, an axiom shaped like the
   one the native-evaluation tactic emits (`<decl>._native.native_decide.ax_1_1`) is rejected.
4. A theorem that exists but is not tagged `@[csimp]`, a missing theorem, a non-theorem, and a
   duplicate root are rejected.
5. A `@[csimp]` theorem of the audited module that is absent from the registry is reported.
6. The command fails closed on a module that is not imported and on a module with no registry
   entry.

7. Receipt gate (`Wave3Dogfood.ReceiptGate.checkReceipt`) on mutated copies of the recorded
   `receipts.json`: a forged digest, a forged `work_units`, a cleared `digests_matched` flag, a
   non-zero `error_count` and `runs < 11` all fail the real `benchmarkGate`; a receipt whose
   `base_commit` is the superseded one (an ancestor of the task head) is rejected as stale, as is a
   receipt checked against a different kernel source; forged medians and a forged `csimp` list are
   rejected. The unmodified receipt is accepted, so none of these is vacuous.

8. Receipt target set (`ReceiptGate.checkTargetSet`): the recorded rows in reversed and rotated
   order are accepted; a forged second `SdfLayout` row placed after the valid one (and before it,
   and an identical copy), a second row for a target other than the audited one, a missing contract
   target, a row for an unknown target, and malformed rows (no `target`, non-string `target`, a
   non-object row, a non-array or absent `targets`) are rejected. `runs` that disagrees with the
   recorded sample counts and a zero timing sample that leaves every median unchanged are rejected.

The forged declarations of (2) and (3) are built as kernel terms and added inside
`withoutModifyingEnv`, so this module's compiled environment contains neither of them: no proof
escape hatch, no extra axiom, and no native evaluation is ever written in source or persisted. The
last probe checks that non-persistence.
-/

namespace Wave3Dogfood.AuditRejection

open Lean Meta LeanNative.Proofs

def refKernel : Name := `Wave3Dogfood.Sdf.sdfRoundedRect16Ref
def optKernel : Name := `Wave3Dogfood.Sdf.sdfRoundedRect16Opt
def realCsimp : Name := `Wave3Dogfood.Sdf.sdfRoundedRect16_csimp

def forgedUnfinished : Name := `Wave3Dogfood.AuditRejection.Forged.unfinished_csimp
def forgedNative : Name := `Wave3Dogfood.AuditRejection.Forged.native_csimp
def forgedNativeLemma : Name := `Wave3Dogfood.AuditRejection.Forged.nativeLemma
def forgedNativeAxiom : Name := forgedNativeLemma ++ `_native.native_decide.ax_1_1

/-- Add a declaration through the kernel only (no elaborator, no linter, no attribute). -/
def kernelAdd (decl : Declaration) : CoreM Unit := do
  let env ← getEnv
  setEnv (← ofExceptKernelException (env.addDeclCore 0 8192 decl none))

/-- `@sdfRoundedRect16Ref = @sdfRoundedRect16Opt`, the statement of the real `@[csimp]` theorem. -/
def csimpStatement : MetaM Expr := do
  mkEq (← mkConstWithFreshMVarLevels refKernel) (← mkConstWithFreshMVarLevels optKernel)

def hasNeedle (vs : List String) (needle : String) : Bool :=
  vs.any fun v => (v.splitOn needle).length > 1

def expectRejected (label : String) (roots : List Name) (needle : String) : CoreM Unit := do
  let vs ← csimpRootViolations roots
  unless hasNeedle vs needle do
    throwError "{label}: expected a violation containing `{needle}`, found {vs}"

-- 1. Positive control.
run_cmd Elab.Command.liftCoreM do
  let vs ← csimpRootViolations [realCsimp]
  unless vs.isEmpty do
    throwError "positive control: the registered theorem should be accepted, found {vs}"

-- 2. Forged `@[csimp]` theorem proved by the unfinished-proof escape hatch.
run_cmd Elab.Command.liftTermElabM do
  let stmt ← instantiateMVars (← csimpStatement)
  let escapeHatch : Name := `sorryAx
  withoutModifyingEnv do
    kernelAdd <| .thmDecl {
      name := forgedUnfinished, levelParams := [], type := stmt
      value := mkApp2 (mkConst escapeHatch [Level.zero]) stmt (toExpr false) }
    Compiler.CSimp.add forgedUnfinished .global
    expectRejected "forged unfinished proof" [forgedUnfinished]
      s!"{forgedUnfinished} depends on non-standard axiom {escapeHatch}"
    -- The real theorem next to the forged one does not mask it.
    expectRejected "forged unfinished proof next to a clean root" [realCsimp, forgedUnfinished]
      s!"{forgedUnfinished} depends on non-standard axiom {escapeHatch}"

-- 3. Forged `@[csimp]` theorem reaching a native-evaluation axiom through an auxiliary lemma.
run_cmd Elab.Command.liftTermElabM do
  let stmt ← instantiateMVars (← csimpStatement)
  let prop ← mkLt (mkNatLit 10) (mkNatLit 20)
  let dec ← mkDecide prop
  let axType ← mkEq dec (mkConst ``Bool.true)
  withoutModifyingEnv do
    kernelAdd <| .axiomDecl { name := forgedNativeAxiom, levelParams := [], type := axType, isUnsafe := false }
    kernelAdd <| .thmDecl {
      name := forgedNativeLemma, levelParams := [], type := prop
      value := ← mkAppM ``of_decide_eq_true #[mkConst forgedNativeAxiom] }
    kernelAdd <| .thmDecl {
      name := forgedNative, levelParams := [], type := stmt
      value := mkApp (mkLambda `h .default prop (mkConst realCsimp)) (mkConst forgedNativeLemma) }
    Compiler.CSimp.add forgedNative .global
    expectRejected "forged native evaluation" [forgedNative]
      s!"{forgedNative} depends on non-standard axiom {forgedNativeAxiom}"
    expectRejected "forged native evaluation (cone walk)" [forgedNative]
      s!"{forgedNativeAxiom} (unregistered axiom-grade declaration)"

-- 4. Untagged, missing, non-theorem and duplicate roots.
run_cmd Elab.Command.liftCoreM do
  expectRejected "untagged theorem" [`Wave3Dogfood.Sdf.isqrt_mul_self]
    "Wave3Dogfood.Sdf.isqrt_mul_self is not tagged @[csimp]"
  expectRejected "missing theorem" [`Wave3Dogfood.Sdf.noSuchTheorem_csimp]
    "missing theorem Wave3Dogfood.Sdf.noSuchTheorem_csimp"
  expectRejected "non-theorem root" [optKernel] s!"{optKernel} is not a theorem"
  expectRejected "duplicate root" [realCsimp, realCsimp] s!"duplicate theorem {realCsimp}"

-- 5. An unregistered `@[csimp]` theorem of the audited module is reported.
run_cmd do
  let env ← getEnv
  let mod := `Wave3Dogfood.SdfLayout
  let registered := (dogfoodCsimpTheorems.filter (·.1 == mod)).map (·.2)
  unless registered == [realCsimp] do
    throwError "registry pin: expected exactly {realCsimp} for {mod}, found {registered}"
  unless unregisteredCsimp env mod registered == [] do
    throwError "registry completeness: {mod} has unregistered @[csimp] theorems"
  unless unregisteredCsimp env mod [] == [realCsimp] do
    throwError "unregistered probe: dropping the registry entry should report {realCsimp}"

-- 6. The command fails closed on unknown or unregistered modules.
/-- error: [AxiomAudit] module Wave3Dogfood.Xxh64Slice is not imported -/
#guard_msgs in
#verify_lean_native_axioms for Wave3Dogfood.Xxh64Slice

/-- error: [AxiomAudit] no @[csimp] theorem registered for module LeanNative.Proofs.AxiomCone -/
#guard_msgs in
#verify_lean_native_axioms for LeanNative.Proofs.AxiomCone

-- Non-persistence: none of the forged declarations survived `withoutModifyingEnv`.
run_cmd do
  let env ← getEnv
  for n in [forgedUnfinished, forgedNative, forgedNativeLemma, forgedNativeAxiom] do
    if env.contains n then
      throwError "non-persistence: forged declaration {n} leaked into the environment"
  let tagged := (Compiler.CSimp.ext.getState env).thmNames
  if tagged.contains forgedUnfinished || tagged.contains forgedNative then
    throwError "non-persistence: a forged theorem is still tagged @[csimp]"

-- 7. Receipt gate: forged digest, stale receipt and forged statistics.
def mapTarget (doc : Json) (target : String) (f : Json → Json) : Json :=
  match doc.getObjValAs? (Array Json) "targets" with
  | .ok ts => doc.setObjVal! "targets" <| .arr <| ts.map fun t =>
      if (t.getObjValAs? String "target").toOption == some target then f t else t
  | .error _ => doc

/-- Base commit of the superseded receipt: an ancestor of `ReceiptGate.taskHead`. -/
def supersededBase : String := "95f5ca9608d0d9904e58d7c761e6820519228bcc"

run_cmd do
  let receipt ← ReceiptGate.readSibling "receipts.json"
  let src ← ReceiptGate.readSibling "SdfLayout.lean"
  let doc ← match Json.parse receipt with
    | .ok d => pure d
    | .error e => throwError "receipt gate: receipts.json does not parse: {e}"
  let run (d : Json) (kernelSrc : String := src) :=
    ReceiptGate.checkReceipt "SdfLayout" kernelSrc d.compress [realCsimp]
  match run doc with
  | .ok gate => unless gate.passed do throwError "receipt gate: positive control did not pass"
  | .error e => throwError "receipt gate: the recorded receipt should be accepted: {e}"
  let expect (label needle : String) (r : Except String LeanNative.Driver.Optimize.BenchGateDecision) :
      Elab.Command.CommandElabM Unit :=
    match r with
    | .ok _ => throwError "receipt gate: {label} was accepted"
    | .error e =>
      unless hasNeedle [e] needle do
        throwError "receipt gate: {label} should fail with `{needle}`, got: {e}"
  let onSdf (f : Json → Json) := mapTarget doc "SdfLayout" f
  let digest ← match (onSdf id).getObjValAs? (Array Json) "targets" with
    | .ok ts => pure <| (ts.filterMap fun t =>
        if (t.getObjValAs? String "target").toOption == some "SdfLayout" then
          (t.getObjValAs? Nat "digest").toOption else none)[0]?.getD 0
    | .error e => throwError "receipt gate: {e}"
  unless digest == 16670035283432416697 do
    throwError "receipt gate: the recorded SdfLayout digest is not the contract digest"
  expect "a forged digest" "benchmarkGate rejected the receipt: digest mismatch"
    (run (onSdf (·.setObjVal! "digest" (toJson (digest + 1)))))
  expect "a cleared digests_matched flag" "benchmarkGate rejected the receipt: digest mismatch"
    (run (onSdf (·.setObjVal! "digests_matched" (toJson false))))
  expect "a forged work_units" "benchmarkGate rejected the receipt: work_units mismatch"
    (run (onSdf (·.setObjVal! "work_units" (toJson (976097 : Nat)))))
  expect "a non-zero error_count" "benchmarkGate rejected the receipt: error_count 1 != 0"
    (run (onSdf (·.setObjVal! "error_count" (toJson (1 : Nat)))))
  expect "runs < 11" "benchmarkGate rejected the receipt: runs 10 < 11"
    (run (onSdf (·.setObjVal! "runs" (toJson (10 : Nat)))))
  expect "a forged median" "recorded ab_opt_median_ns does not match the raw samples"
    (run (onSdf (·.setObjVal! "ab_opt_median_ns" (toJson (1 : Nat)))))
  expect "a forged gain" "recorded ab_gain_permille does not match the raw samples"
    (run (onSdf (·.setObjVal! "ab_gain_permille" (toJson (999 : Nat)))))
  expect "a forged csimp list" "differs from the audited registry"
    (run (onSdf (·.setObjVal! "csimp" (toJson ([] : List String)))))
  let envJson ← match doc.getObjVal? "environment" with
    | .ok e => pure e
    | .error e => throwError "receipt gate: {e}"
  expect "a stale receipt (superseded base_commit)" s!"stale receipt: base_commit {supersededBase}"
    (run (doc.setObjVal! "environment" (envJson.setObjVal! "base_commit" (toJson supersededBase))))
  expect "a receipt measured on modified sources" "stale receipt: the kernel sources differed"
    (run (doc.setObjVal! "environment"
      (envJson.setObjVal! "kernel_sources_match_base_commit" (toJson false))))
  expect "a receipt for another kernel text" "stale receipt: SdfLayout.lean differs"
    (run doc (src ++ "\n"))
  expect "a widened axiom list" "is not the audited pure-kernel set"
    (run (doc.setObjVal! "axioms" (toJson ["propext", "Classical.choice", "Quot.sound", "extra"])))

-- 8. Receipt target set: exact contract targets, once each, in any order; sample consistency.
def mapTargets (doc : Json) (f : Array Json → Array Json) : Json :=
  match doc.getObjValAs? (Array Json) "targets" with
  | .ok ts => doc.setObjVal! "targets" (.arr (f ts))
  | .error _ => doc

run_cmd do
  let receipt ← ReceiptGate.readSibling "receipts.json"
  let src ← ReceiptGate.readSibling "SdfLayout.lean"
  let doc ← match Json.parse receipt with
    | .ok d => pure d
    | .error e => throwError "target set: receipts.json does not parse: {e}"
  let run (d : Json) := ReceiptGate.checkReceipt "SdfLayout" src d.compress [realCsimp]
  let accept (label : String) (d : Json) : Elab.Command.CommandElabM Unit :=
    match run d with
    | .ok gate => unless gate.passed do throwError "target set: {label} did not pass the gate"
    | .error e => throwError "target set: {label} should be accepted: {e}"
  let expect (label needle : String) (d : Json) : Elab.Command.CommandElabM Unit :=
    match run d with
    | .ok _ => throwError "target set: {label} was accepted"
    | .error e =>
      unless hasNeedle [e] needle do
        throwError "target set: {label} should fail with `{needle}`, got: {e}"
  let rows ← match doc.getObjValAs? (Array Json) "targets" with
    | .ok ts => pure ts
    | .error e => throwError "target set: {e}"
  let rowOf (target : String) : Elab.Command.CommandElabM Json :=
    match rows.find? fun t => (t.getObjValAs? String "target").toOption == some target with
    | some t => pure t
    | none => throwError "target set: the recorded receipt has no {target} row"
  let sdf ← rowOf "SdfLayout"
  let xxh ← rowOf "Xxh64Slice"
  let notTarget (target : String) (t : Json) : Bool :=
    (t.getObjValAs? String "target").toOption != some target
  -- The pins are pairwise distinct and the recorded receipt has exactly one row per pin.
  unless ReceiptGate.contractTargets == ["Xxh64Slice", "JsonTape", "SdfLayout"] do
    throwError "target set: unexpected contract targets {ReceiptGate.contractTargets}"
  unless rows.size == 3 do
    throwError "target set: the recorded receipt should have 3 rows, found {rows.size}"
  -- Positive controls: order is irrelevant.
  accept "the recorded receipt" doc
  accept "the reversed receipt" (mapTargets doc (·.reverse))
  accept "the rotated receipt" (mapTargets doc fun ts => ts.extract 1 ts.size ++ ts.extract 0 1)
  -- Duplicates. The first one is the forgery a first-match lookup lets through: the valid row
  -- comes first and a second `SdfLayout` row with a forged digest and gain follows it.
  let forgedSdf := (sdf.setObjVal! "digest" (toJson (1 : Nat))).setObjVal! "ab_gain_permille"
    (toJson (999 : Nat))
  expect "a forged duplicate row after the valid row" "duplicate receipt row for target SdfLayout"
    (mapTargets doc (·.push forgedSdf))
  expect "a forged duplicate row before the valid row" "duplicate receipt row for target SdfLayout"
    (mapTargets doc (#[forgedSdf] ++ ·))
  expect "an identical duplicate row" "duplicate receipt row for target SdfLayout"
    (mapTargets doc (·.push sdf))
  expect "a duplicate row of another target" "duplicate receipt row for target Xxh64Slice"
    (mapTargets doc (·.push (xxh.setObjVal! "digest" (toJson (1 : Nat)))))
  -- Missing contract targets, including one that this module does not audit itself.
  expect "a missing audited target" "missing receipt row for contract target SdfLayout"
    (mapTargets doc (·.filter (notTarget "SdfLayout")))
  expect "a missing sibling target" "missing receipt row for contract target Xxh64Slice"
    (mapTargets doc (·.filter (notTarget "Xxh64Slice")))
  expect "an empty target list" "missing receipt row for contract target Xxh64Slice"
    (mapTargets doc fun _ => #[])
  -- Unknown targets: an extra row, and a contract row renamed (unknown is reported first).
  expect "an extra row for an unknown target" "unknown receipt target Forged"
    (mapTargets doc (·.push (sdf.setObjVal! "target" (toJson "Forged"))))
  expect "a contract row renamed to an unknown target" "unknown receipt target sdflayout"
    (mapTargets doc (·.map fun t =>
      if notTarget "Xxh64Slice" t then t else t.setObjVal! "target" (toJson "sdflayout")))
  -- Malformed rows and a malformed `targets` field.
  expect "a row without a target" "malformed receipt row 3"
    (mapTargets doc (·.push (Json.mkObj [("digest", toJson (1 : Nat))])))
  expect "a row with a non-string target" "malformed receipt row 3"
    (mapTargets doc (·.push (sdf.setObjVal! "target" (toJson (7 : Nat)))))
  expect "a non-object row" "malformed receipt row 0: not an object"
    (mapTargets doc (#[toJson "SdfLayout"] ++ ·))
  match run (doc.setObjVal! "targets" (toJson "SdfLayout")) with
  | .ok _ => throwError "target set: a non-array targets field was accepted"
  | .error _ => pure ()
  match run (doc.setObjVal! "targets" Json.null) with
  | .ok _ => throwError "target set: a null targets field was accepted"
  | .error _ => pure ()
  -- `runs` against the recorded sample counts (the gate itself only needs `runs >= 11`).
  expect "runs above the sample counts" "runs 12 does not match the sample counts (aa 11, ab 11)"
    (mapTarget doc "SdfLayout" (·.setObjVal! "runs" (toJson (12 : Nat))))
  -- A zero sample below the median leaves every recomputed statistic unchanged.
  let ab ← match sdf.getObjValAs? (List (Nat × Nat)) "ab_pairs_ns",
      sdf.getObjValAs? Nat "ab_opt_median_ns" with
    | .ok ab, .ok med =>
      match ab.findIdx? (·.2 < med) with
      | some i => pure (ab.mapIdx fun j p => if j == i then (p.1, 0) else p)
      | none => throwError "target set: no A/B sample below the median"
    | _, _ => throwError "target set: the SdfLayout samples do not parse"
  expect "a zero timing sample" "a raw timing sample is not positive"
    (mapTarget doc "SdfLayout" (·.setObjVal! "ab_pairs_ns" (toJson ab)))

end Wave3Dogfood.AuditRejection
