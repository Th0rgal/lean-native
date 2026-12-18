import LeanNative.Driver.Optimize
import LeanNative.Proofs.AxiomAudit

/-!
# Build-time gate for the recorded dogfood receipt (`Wave3Dogfood.ReceiptGate`)

`#verify_wave3_receipt M` re-checks `benchmarks/Wave3Dogfood/receipts.json` for the kernel module
`M` whenever the opt-in `Wave3Dogfood` library is built:

* `environment.base_commit` is the frozen kernel baseline (`taskHead`): a receipt measured at any
  other commit is stale;
* `source_hash64` is the hash of the kernel source that is being built, so a receipt measured on a
  different kernel text is stale;
* the `targets` array is exactly the contract target set (`contractPins`), each target once, in
  any order: a malformed row, a row for an unknown target, a second row for a target and a missing
  contract target are all refused (`checkTargetSet`), so no row of the receipt is left unread;
* the receipt's `csimp` list is exactly the set audited by `#verify_lean_native_axioms for M`;
* every raw timing sample is positive; medians, spread, gain and `speedup_x1000` are recomputed
  from the raw samples with `Optimize.medianNat` and must equal the recorded ones;
* `work_units` and `digest` equal the contract values (`contractPins`), and the real
  `Optimize.benchmarkGate` passes on the recomputed statistics;
* `runs` equals the number of A/A pairs and of A/B pairs actually recorded.

The lakefile declares `receipts.json` as an `input_file` that the library `needs`, so editing the
receipt rebuilds these checks. `source_hash64` is Lean's 64-bit `String` hash: it binds the receipt
to the kernel text it was measured on and is not a cryptographic commitment (`source_sha256` is
recorded for that and is not checked here). Commit ancestry is not consulted: any `base_commit`
other than `taskHead` is refused.

`taskHead` is a frozen baseline, not the head of the branch that carries this file. It names the
commit whose three kernel sources (`Xxh64Slice.lean`, `JsonTape.lean`, `SdfLayout.lean`) were
measured, and the gate ties the receipt to it through `base_commit`,
`kernel_sources_match_base_commit` and `source_hash64`. The signed integration head is a later
commit that adds the audit, this gate, the runner and the receipt on top of that baseline without
touching the kernel sources; it is not recorded in the receipt and this gate does not check it.
Moving `taskHead` requires a new measurement at the new baseline.
-/

namespace Wave3Dogfood.ReceiptGate

open Lean Elab Command LeanNative.Driver.Optimize

/-- Frozen baseline of the measured kernels: the commit whose kernel sources the recorded receipt
must have been measured on (`environment.base_commit`). The name is the TASK-G1-005 contract's
"task head"; it is not the signed integration head, which is a later commit and is not checked
here. -/
def taskHead : String := "cc03c414cec0312346b60649b23f394e28ae5af3"

/-- `(target, work_units, digest)` fixed by the TASK-G1-005 contract. -/
def contractPins : List (String × Nat × Nat) :=
  [ ("Xxh64Slice", 12288, 14426894524807665714)
  , ("JsonTape", 81920, 13948681426310292037)
  , ("SdfLayout", 976096, 16670035283432416697) ]

/-- Receipt-wide checks: freshness against the frozen kernel baseline `taskHead`, and the
audited axiom set. -/
def checkEnvelope (doc : Json) : Except String Unit := do
  let env ← doc.getObjVal? "environment"
  let base ← env.getObjValAs? String "base_commit"
  unless base == taskHead do
    throw s!"stale receipt: base_commit {base} is not the frozen kernel baseline {taskHead}"
  unless (← env.getObjValAs? Bool "kernel_sources_match_base_commit") do
    throw "stale receipt: the kernel sources differed from base_commit when it was measured"
  let axioms ← doc.getObjValAs? (List String) "axioms"
  unless axioms == LeanNative.Proofs.allowedPureAxioms.map toString do
    throw s!"axiom list {axioms} is not the audited pure-kernel set"

/-- Names of the contract targets, in contract order. -/
def contractTargets : List String := contractPins.map (·.1)

/-- The `targets` array must be exactly the contract target set: every row is an object with a
string `target`, that target is a contract target, no target has two rows, and no contract target
is missing. Row order is irrelevant. Returns the rows keyed by target, each key unique. -/
def checkTargetSet (doc : Json) : Except String (List (String × Json)) := do
  let ts ← doc.getObjValAs? (Array Json) "targets"
  let mut rows : List (String × Json) := []
  for t in ts do
    let i := rows.length
    let name ← match t with
      | .obj _ =>
        match t.getObjValAs? String "target" with
        | .ok n => pure n
        | .error e => throw s!"malformed receipt row {i}: {e}"
      | _ => throw s!"malformed receipt row {i}: not an object"
    unless contractTargets.contains name do
      throw s!"unknown receipt target {name} (row {i}): not a contract target"
    if rows.any (·.1 == name) then
      throw s!"duplicate receipt row for target {name} (row {i})"
    rows := rows ++ [(name, t)]
  for c in contractTargets do
    unless rows.any (·.1 == c) do
      throw s!"missing receipt row for contract target {c}"
  return rows

/-- Per-target checks; returns the decision of the real `benchmarkGate` on recomputed statistics. -/
def checkTarget (target kernelSrc : String) (registered : List Name) (doc : Json) :
    Except String BenchGateDecision := do
  let [(_, wu, dig)] := contractPins.filter (·.1 == target)
    | throw s!"no unique contract pin for target {target}"
  let rows ← checkTargetSet doc
  let [(_, t)] := rows.filter (·.1 == target)
    | throw s!"no unique receipt row for target {target}"
  let nat (k : String) : Except String Nat := t.getObjValAs? Nat k
  let csimp ← t.getObjValAs? (List String) "csimp"
  let reg := registered.map toString
  unless csimp.length == reg.length && csimp.all reg.contains && reg.all csimp.contains do
    throw s!"{target}: csimp list {csimp} differs from the audited registry {reg}"
  unless (← nat "source_hash64") == (hash kernelSrc).toNat do
    throw s!"stale receipt: {target}.lean differs from the source that was measured"
  let aa ← t.getObjValAs? (List (Nat × Nat)) "aa_pairs_ns"
  let ab ← t.getObjValAs? (List (Nat × Nat)) "ab_pairs_ns"
  unless (aa ++ ab).all fun (a, b) => a > 0 && b > 0 do
    throw s!"{target}: a raw timing sample is not positive"
  let aa1 := medianNat (aa.map Prod.fst)
  let aa2 := medianNat (aa.map Prod.snd)
  let spread := absDiffNat aa1 aa2 * 1000 / max 1 (min aa1 aa2)
  let abRef := medianNat (ab.map Prod.fst)
  let abOpt := medianNat (ab.map Prod.snd)
  let gain := if abRef > abOpt then (abRef - abOpt) * 1000 / max 1 abRef else 0
  for (k, v) in [("aa_pairs", aa.length), ("ab_samples", ab.length), ("aa_ref1_median_ns", aa1),
      ("aa_ref2_median_ns", aa2), ("ab_ref_median_ns", abRef), ("ab_opt_median_ns", abOpt),
      ("aa_spread_permille", spread), ("ab_gain_permille", gain),
      ("speedup_x1000", abRef * 1000 / max 1 abOpt)] do
    unless (← nat k) == v do
      throw s!"{target}: recorded {k} does not match the raw samples (recomputed {v})"
  let gate := benchmarkGate {
    runs := ← nat "runs", aaPairCount := aa.length, abSampleCount := ab.length
    errorCount := ← nat "error_count"
    workUnitsMatched := (← t.getObjValAs? Bool "work_units_matched") && (← nat "work_units") == wu
    digestsMatched := (← t.getObjValAs? Bool "digests_matched") && (← nat "digest") == dig
    abGainPermille := gain, aaSpreadPermille := spread }
  unless gate.passed do
    throw s!"{target}: benchmarkGate rejected the receipt: {gate.reason}"
  let runs ← nat "runs"
  unless runs == aa.length && runs == ab.length do
    throw s!"{target}: runs {runs} does not match the sample counts (aa {aa.length}, ab {ab.length})"
  unless (← t.getObjValAs? Bool "gate_passed") do
    throw s!"{target}: the receipt records gate_passed = false"
  return gate

/-- Envelope and target checks on the receipt text. -/
def checkReceipt (target kernelSrc receipt : String) (registered : List Name) :
    Except String BenchGateDecision := do
  let doc ← Json.parse receipt
  checkEnvelope doc
  checkTarget target kernelSrc registered doc

/-- Read a file of `benchmarks/Wave3Dogfood`: next to the file being elaborated, else relative to
the working directory (the repository root under `lake`). -/
def readSibling (name : String) : CommandElabM String := do
  let here := (System.FilePath.mk (← getFileName)).parent.map (· / name)
  for p in here.toList ++ [System.FilePath.mk "benchmarks" / "Wave3Dogfood" / name] do
    if ← p.pathExists then return ← IO.FS.readFile p
  throwError "[ReceiptGate] cannot read benchmarks/Wave3Dogfood/{name}"

/-- `#verify_wave3_receipt M` gates the recorded receipt for the imported kernel module `M`. -/
elab "#verify_wave3_receipt " mod:ident : command => do
  let modName := mod.getId
  if ((← getEnv).getModuleIdx? modName).isNone then
    throwError "[ReceiptGate] module {modName} is not imported"
  let target := modName.getString!
  let registered := (LeanNative.Proofs.dogfoodCsimpTheorems.filter (·.1 == modName)).map (·.2)
  let receipt ← readSibling "receipts.json"
  match checkReceipt target (← readSibling s!"{target}.lean") receipt registered with
  | .error e => throwError "[ReceiptGate] {e}"
  | .ok gate =>
    logInfo m!"[ReceiptGate] {target}: receipt measured at the frozen kernel baseline {taskHead} passes benchmarkGate ({gate.reason}), contract work_units/digest matched"

end Wave3Dogfood.ReceiptGate
