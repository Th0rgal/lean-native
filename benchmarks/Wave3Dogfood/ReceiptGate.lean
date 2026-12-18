import LeanNative.Driver.Optimize
import LeanNative.Proofs.AxiomAudit

/-!
# Build-time gate for the recorded dogfood receipt (`Wave3Dogfood.ReceiptGate`)

`#verify_wave3_receipt M` re-checks `benchmarks/Wave3Dogfood/receipts.json` for the kernel module
`M` whenever the opt-in `Wave3Dogfood` library is built:

* `environment.base_commit` is the task head (`taskHead`): a receipt measured at any other commit
  is stale;
* `source_hash64` is the hash of the kernel source that is being built, so a receipt measured on a
  different kernel text is stale;
* the receipt's `csimp` list is exactly the set audited by `#verify_lean_native_axioms for M`;
* medians, spread and gain are recomputed from the raw samples with `Optimize.medianNat` and must
  equal the recorded ones;
* `work_units` and `digest` equal the contract values (`contractPins`), and the real
  `Optimize.benchmarkGate` passes on the recomputed statistics.

The lakefile declares `receipts.json` as an `input_file` that the library `needs`, so editing the
receipt rebuilds these checks. `source_hash64` is Lean's 64-bit `String` hash: it binds the receipt
to the kernel text it was measured on and is not a cryptographic commitment (`source_sha256` is
recorded for that and is not checked here). Commit ancestry is not consulted: any `base_commit`
other than `taskHead` is refused.
-/

namespace Wave3Dogfood.ReceiptGate

open Lean Elab Command LeanNative.Driver.Optimize

/-- Commit the recorded receipt must have been measured at (the TASK-G1-005 task head). -/
def taskHead : String := "cc03c414cec0312346b60649b23f394e28ae5af3"

/-- `(target, work_units, digest)` fixed by the TASK-G1-005 contract. -/
def contractPins : List (String × Nat × Nat) :=
  [ ("Xxh64Slice", 12288, 14426894524807665714)
  , ("JsonTape", 81920, 13948681426310292037)
  , ("SdfLayout", 976096, 16670035283432416697) ]

/-- Receipt-wide checks: freshness against `taskHead` and the audited axiom set. -/
def checkEnvelope (doc : Json) : Except String Unit := do
  let env ← doc.getObjVal? "environment"
  let base ← env.getObjValAs? String "base_commit"
  unless base == taskHead do
    throw s!"stale receipt: base_commit {base} is not the task head {taskHead}"
  unless (← env.getObjValAs? Bool "kernel_sources_match_base_commit") do
    throw "stale receipt: the kernel sources differed from base_commit when it was measured"
  let axioms ← doc.getObjValAs? (List String) "axioms"
  unless axioms == LeanNative.Proofs.allowedPureAxioms.map toString do
    throw s!"axiom list {axioms} is not the audited pure-kernel set"

/-- Per-target checks; returns the decision of the real `benchmarkGate` on recomputed statistics. -/
def checkTarget (target kernelSrc : String) (registered : List Name) (doc : Json) :
    Except String BenchGateDecision := do
  let some (_, wu, dig) := contractPins.find? (·.1 == target)
    | throw s!"no contract pin for target {target}"
  let ts ← doc.getObjValAs? (Array Json) "targets"
  let some t := ts.find? fun t => (t.getObjValAs? String "target").toOption == some target
    | throw s!"no receipt for target {target}"
  let nat (k : String) : Except String Nat := t.getObjValAs? Nat k
  let csimp ← t.getObjValAs? (List String) "csimp"
  let reg := registered.map toString
  unless csimp.length == reg.length && csimp.all reg.contains && reg.all csimp.contains do
    throw s!"{target}: csimp list {csimp} differs from the audited registry {reg}"
  unless (← nat "source_hash64") == (hash kernelSrc).toNat do
    throw s!"stale receipt: {target}.lean differs from the source that was measured"
  let aa ← t.getObjValAs? (List (Nat × Nat)) "aa_pairs_ns"
  let ab ← t.getObjValAs? (List (Nat × Nat)) "ab_pairs_ns"
  let aa1 := medianNat (aa.map Prod.fst)
  let aa2 := medianNat (aa.map Prod.snd)
  let spread := absDiffNat aa1 aa2 * 1000 / max 1 (min aa1 aa2)
  let abRef := medianNat (ab.map Prod.fst)
  let abOpt := medianNat (ab.map Prod.snd)
  let gain := if abRef > abOpt then (abRef - abOpt) * 1000 / max 1 abRef else 0
  for (k, v) in [("aa_pairs", aa.length), ("ab_samples", ab.length), ("aa_ref1_median_ns", aa1),
      ("aa_ref2_median_ns", aa2), ("ab_ref_median_ns", abRef), ("ab_opt_median_ns", abOpt),
      ("aa_spread_permille", spread), ("ab_gain_permille", gain)] do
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
    logInfo m!"[ReceiptGate] {target}: receipt at {taskHead} passes benchmarkGate ({gate.reason}), contract work_units/digest matched"

end Wave3Dogfood.ReceiptGate
