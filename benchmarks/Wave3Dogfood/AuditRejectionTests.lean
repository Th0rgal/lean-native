import Wave3Dogfood.ReceiptGate
import Wave3Dogfood.SdfLayout

/-!
# Rejection tests for the dogfood audit and receipt gate (`Wave3Dogfood.AuditRejectionTests`)

Compile-time probes for `LeanNative.Proofs.csimpRootViolations` and
`#verify_lean_native_axioms for`, the audit behind `Wave3Dogfood.Audit*`:

1. Positive control: the registered `SdfLayout` theorem is accepted, so the rejections below are
   not vacuous.
2. Pure screen (`LeanNative.Proofs.csimpAxiomViolations`, the function `csimpRootViolations`
   applies to the result of `Lean.collectAxioms`) on hypothetical collected lists: the audited set
   and the list really collected for the registered theorem are accepted; any other name is
   reported, alone, next to the audited set, twice, and when it only resembles an audited name.
3. A theorem that exists but is not tagged `@[csimp]`, a missing theorem, a non-theorem, and a
   duplicate root are rejected.
4. A `@[csimp]` theorem of the audited module that is absent from the registry is reported.
5. The command fails closed on a module that is not imported and on a module with no registry
   entry.

6. Receipt gate (`Wave3Dogfood.ReceiptGate.checkReceipt`) on mutated copies of the recorded
   `receipts.json`: a forged digest, a forged `work_units`, a cleared `digests_matched` flag, a
   non-zero `error_count` and `runs < 11` all fail the real `benchmarkGate`; a receipt whose
   `base_commit` is an earlier one (an ancestor of the frozen kernel baseline) is rejected as
   stale, as is a receipt checked against a different kernel source; forged medians, a forged gain,
   a forged `speedup_x1000` and a forged `csimp` list are rejected. The unmodified receipt is accepted, so none of these is vacuous.

7. Receipt target set (`ReceiptGate.checkTargetSet`): the recorded rows in reversed and rotated
   order are accepted; a forged second `SdfLayout` row placed after the valid one (and before it,
   and an identical copy), a second row for a target other than the audited one, a missing contract
   target, a row for an unknown target, and malformed rows (no `target`, non-string `target`, a
   non-object row, a non-array or absent `targets`) are rejected. `runs` that disagrees with the
   recorded sample counts and a zero timing sample that leaves every median unchanged are rejected.

Every name in (2) is a plain `Name` value handed to the screen: this module declares nothing
beyond its own test helpers and proves nothing. Rejection of a real kernel file whose `@[csimp]`
proof is left unfinished, or goes through native evaluation, is exercised on mutated copies kept
outside the repository; `README.md` records the commands and the audit's output.
-/

namespace Wave3Dogfood.AuditRejection

open Lean LeanNative.Proofs

def optKernel : Name := `Wave3Dogfood.Sdf.sdfRoundedRect16Opt
def realCsimp : Name := `Wave3Dogfood.Sdf.sdfRoundedRect16_csimp

/-- Names outside the audited set, as `Lean.collectAxioms` could return them. None is declared. -/
def strayUnfinished : Name := `Wave3Dogfood.AuditRejection.Hypothetical.unfinishedProof
def strayNative : Name := `Wave3Dogfood.AuditRejection.Hypothetical.nativeLemma.evaluated.ax_1_1
def strayLocal : Name := `Wave3Dogfood.AuditRejection.Hypothetical.localAssumption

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

-- 2. Pure screen on hypothetical collected lists.
run_cmd Elab.Command.liftCoreM do
  let screen (axs : List Name) : List String := csimpAxiomViolations realCsimp axs.toArray
  let msg (ax : Name) : String := s!"{realCsimp} depends on non-standard axiom {ax}"
  let expect (label : String) (axs : List Name) (want : List String) : CoreM Unit := do
    unless screen axs == want do
      throwError "pure screen: {label}: expected {want}, found {screen axs}"
  unless allowedPureAxioms == [``propext, ``Classical.choice, ``Quot.sound] do
    throwError "pure screen: unexpected audited set {allowedPureAxioms}"
  -- Accepted: nothing collected, the audited set in any order, and the real collection.
  expect "no dependency" [] []
  expect "the audited set" allowedPureAxioms []
  expect "the audited set reversed" allowedPureAxioms.reverse []
  let collected ← Lean.collectAxioms realCsimp
  expect "the list collected for the registered theorem" collected.toList []
  -- Rejected: any other name, wherever it sits and however often.
  expect "an unfinished-proof dependency" [strayUnfinished] [msg strayUnfinished]
  expect "a native-evaluation dependency" [strayNative] [msg strayNative]
  expect "a local assumption" [strayLocal] [msg strayLocal]
  expect "a stray name after the audited set" (allowedPureAxioms ++ [strayUnfinished])
    [msg strayUnfinished]
  expect "a stray name before the audited set" (strayNative :: allowedPureAxioms) [msg strayNative]
  expect "a stray name inside the audited set" [``propext, strayLocal, ``Quot.sound] [msg strayLocal]
  expect "a stray name added to the real collection" (collected.toList ++ [strayUnfinished])
    [msg strayUnfinished]
  expect "several stray names, in collection order" [strayNative, ``propext, strayUnfinished, strayLocal]
    [msg strayNative, msg strayUnfinished, msg strayLocal]
  expect "a repeated stray name" [strayLocal, strayLocal] [msg strayLocal, msg strayLocal]
  -- Rejected: names that only resemble an audited one.
  for near in [`Wave3Dogfood.AuditRejection.propext, `propext.extra, `Classical.choice', `Classical,
      `choice, `Quot.sound.sound, `Quot, Name.anonymous] do
    expect s!"the look-alike {near}" (allowedPureAxioms ++ [near]) [msg near]
  -- The violation names the theorem it was collected for.
  unless csimpAxiomViolations optKernel #[strayLocal] ==
      [s!"{optKernel} depends on non-standard axiom {strayLocal}"] do
    throwError "pure screen: the violation should name the screened theorem"

-- 3. Untagged, missing, non-theorem and duplicate roots.
run_cmd Elab.Command.liftCoreM do
  expectRejected "untagged theorem" [`Wave3Dogfood.Sdf.isqrt_mul_self]
    "Wave3Dogfood.Sdf.isqrt_mul_self is not tagged @[csimp]"
  expectRejected "missing theorem" [`Wave3Dogfood.Sdf.noSuchTheorem_csimp]
    "missing theorem Wave3Dogfood.Sdf.noSuchTheorem_csimp"
  expectRejected "non-theorem root" [optKernel] s!"{optKernel} is not a theorem"
  expectRejected "duplicate root" [realCsimp, realCsimp] s!"duplicate theorem {realCsimp}"

-- 4. An unregistered `@[csimp]` theorem of the audited module is reported.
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

-- 5. The command fails closed on unknown or unregistered modules.
/-- error: [AxiomAudit] module Wave3Dogfood.Xxh64Slice is not imported -/
#guard_msgs in
#verify_lean_native_axioms for Wave3Dogfood.Xxh64Slice

/-- error: [AxiomAudit] no @[csimp] theorem registered for module LeanNative.Proofs.AxiomCone -/
#guard_msgs in
#verify_lean_native_axioms for LeanNative.Proofs.AxiomCone

-- 6. Receipt gate: forged digest, stale receipt and forged statistics.
def mapTarget (doc : Json) (target : String) (f : Json → Json) : Json :=
  match doc.getObjValAs? (Array Json) "targets" with
  | .ok ts => doc.setObjVal! "targets" <| .arr <| ts.map fun t =>
      if (t.getObjValAs? String "target").toOption == some target then f t else t
  | .error _ => doc

/-- Base commit of an earlier receipt: an ancestor of the frozen kernel baseline
`ReceiptGate.taskHead`. -/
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
  -- `speedup_x1000` is recomputed from the raw A/B medians, like the gain.
  let speedup ← match (onSdf id).getObjValAs? (Array Json) "targets" with
    | .ok ts => pure <| (ts.filterMap fun t =>
        if (t.getObjValAs? String "target").toOption == some "SdfLayout" then
          (t.getObjValAs? Nat "speedup_x1000").toOption else none)[0]?
    | .error e => throwError "receipt gate: {e}"
  let some speedup := speedup
    | throwError "receipt gate: the recorded SdfLayout row has no speedup_x1000"
  for (label, forged) in [("a forged speedup (one above)", speedup + 1),
      ("a forged speedup (one below)", speedup - 1), ("a forged speedup (inflated)", 9999),
      ("a forged speedup (zero)", 0)] do
    expect label "recorded speedup_x1000 does not match the raw samples"
      (run (onSdf (·.setObjVal! "speedup_x1000" (toJson forged))))
  expect "a non-numeric speedup" "Natural number expected"
    (run (onSdf (·.setObjVal! "speedup_x1000" (toJson "1.5"))))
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

-- 7. Receipt target set: exact contract targets, once each, in any order; sample consistency.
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
