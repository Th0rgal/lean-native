import LeanNative
import LeanNative.Transform.WordPeephole
import LeanNative.Driver.Optimize

/-!
# Wave 3 Acceptance Gate (2) Regression Suite (`LeanNative.Tests.Wave3GateTests`)

Pure `#guard` checks of the `lean-native optimize` proof-admission gate:
a rewrite that fails fast-check never reaches benchmarking, and one without a benchmark win
(`N ≥ 11`, `ab_gain_permille ≥ 2 * aa_spread_permille`, `error_count = 0`) never reaches proof.
-/

namespace LeanNative.Tests.Wave3Gate

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.FastCheck
open LeanNative.Driver.Optimize

def winInput : BenchGateInput := {
  runs := 11, aaPairCount := 11, abSampleCount := 11, errorCount := 0,
  workUnitsMatched := true, digestsMatched := true, abGainPermille := 120, aaSpreadPermille := 50 }

#guard minBenchmarkRuns == 11

#guard (benchmarkGate winInput).passed
#guard (benchmarkGate winInput).runsOk && (benchmarkGate winInput).beatsControl2x
#guard (benchmarkGate winInput).reason == "ok"

#guard !(benchmarkGate { winInput with runs := 10 }).passed
#guard !(benchmarkGate { winInput with runs := 10 }).runsOk
#guard !(benchmarkGate { winInput with aaPairCount := 10 }).passed
#guard !(benchmarkGate { winInput with abSampleCount := 1 }).passed

#guard !(benchmarkGate { winInput with errorCount := 1 }).passed
#guard !(benchmarkGate { winInput with errorCount := 1 }).beatsControl2x
#guard !(benchmarkGate { winInput with workUnitsMatched := false }).passed
#guard !(benchmarkGate { winInput with digestsMatched := false }).passed

#guard !(benchmarkGate { winInput with abGainPermille := 99 }).passed
#guard (benchmarkGate { winInput with abGainPermille := 100 }).passed
#guard !(benchmarkGate { winInput with abGainPermille := 0, aaSpreadPermille := 0 }).passed

def mul8Decl : Decl := {
  name := "l_mul8"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 8#64)
      (.letOp 2 (.scalar .i64) (.mul .i64) [0, 1]
        (.ret 2))
}

def mul8Opt : Decl := WordPeephole.runDecl mul8Decl

def mul8Fc : FastCheckResult String := fastCheckDeclPair mul8Decl mul8Opt

def skippedFc : FastCheckResult String := { passed := true, samplesTested := 0, counterexample? := none }

def refutedFc : FastCheckResult String := { passed := false, samplesTested := 3, counterexample? := some "sample_2" }

#guard mul8Fc.passed && mul8Fc.samplesTested > 0
#guard !Decl.exactEq mul8Decl mul8Opt

#guard coneCertEligible mul8Decl mul8Opt mul8Fc
#guard !coneCertEligible mul8Decl mul8Decl (fastCheckDeclPair mul8Decl mul8Decl)
#guard !coneCertEligible mul8Decl mul8Opt skippedFc
#guard !coneCertEligible mul8Decl mul8Opt refutedFc

def triples : List (Decl × Decl × FastCheckResult String) :=
  [(mul8Decl, mul8Opt, mul8Fc), ({ mul8Decl with name := "l_same" }, { mul8Decl with name := "l_same" }, mul8Fc),
   ({ mul8Decl with name := "l_skip" }, mul8Opt, skippedFc)]

#guard (selectCertCandidates (benchmarkGate winInput) triples).map (·.1.name) == ["l_mul8"]
#guard (selectCertCandidates (benchmarkGate { winInput with runs := 10 }) triples).isEmpty
#guard (selectCertCandidates (benchmarkGate { winInput with errorCount := 2 }) triples).isEmpty
#guard (selectCertCandidates (benchmarkGate { winInput with abGainPermille := 40 }) triples).isEmpty

/-! ## End-to-end `runOptimizeWith` regression (fake ingest + fake benchmark, real filesystem)

Kills the pipeline mutants "emit regardless of gate", "drop the `runs < 11` rejection",
"drop stale-artifact deletion" and "delete before checking every path": once stale clearing succeeds,
each rejecting exit path leaves none of the six previous-run artifacts (the hardcoded `artifactPaths`
below), only a benchmark win emits certificates, and a directory or an inspection error at any artifact
path fails the run before anything is deleted. -/

def gateModule : Module := { moduleName := "GateFixture", decls := [mul8Decl] }

def fakeBench (refNs optNs : Nat) (calls : IO.Ref Nat) :
    Module → List (String × String) → String → Nat → IO BenchOutcome := fun _ _ _ runs => do
  calls.modify (· + 1)
  let aa := (List.range runs).map fun _ => (1000, 1000)
  let ab := (List.range runs).map fun r =>
    { round := r, refNs := refNs, optNs := optNs, workUnitsRef := 7, workUnitsOpt := 7,
      digestRef := 42, digestOpt := 42, errorCount := 0 : BenchSample }
  return (aa, 0, ab)

/-- The six artifact paths, hardcoded independently of `optimizeArtifactPaths` (receipt first). -/
def artifactPaths (outDir : System.FilePath) (stem : String) : List System.FilePath :=
  [outDir / "certs" / "receipts.json", outDir / (stem ++ "Optimized.lean"),
   outDir / "certs" / "Certs" / (stem ++ "Cert.lean"), outDir / "certs" / "Certs.lean",
   outDir / "certs" / "lakefile.lean", outDir / "certs" / "lean-toolchain"]

#guard (optimizeArtifactPaths "o" "S").map (·.toString) == (artifactPaths "o" "S").map (·.toString)
#guard (artifactPaths "o" "S").map (·.toString) ==
  ["o/certs/receipts.json", "o/SOptimized.lean", "o/certs/Certs/SCert.lean", "o/certs/Certs.lean",
   "o/certs/lakefile.lean", "o/certs/lean-toolchain"]

def seedStale (outDir : System.FilePath) (stem : String) : IO Unit := do
  IO.FS.createDirAll (outDir / "certs" / "Certs")
  for path in artifactPaths outDir stem do
    IO.FS.writeFile path "-- stale: @[csimp] theorem old_csimp; \"certified_cone_count\":2\n"

def artifactExists (path : System.FilePath) : IO Bool :=
  (do let _ ← path.symlinkMetadata; pure true).catchExceptions (fun _ => pure false)

def anyArtifactExists (outDir : System.FilePath) (stem : String) : IO Bool :=
  (artifactPaths outDir stem).anyM artifactExists

def countArtifacts (outDir : System.FilePath) (stem : String) : IO Nat :=
  (artifactPaths outDir stem).foldlM (fun n p => do pure (if ← artifactExists p then n + 1 else n)) 0

def isStale (path : System.FilePath) : IO Bool := do
  pure (((← IO.FS.readFile path).splitOn "old_csimp").length == 2)

/-- Fake benchmark with configurable per-sample digests and errors and A/A pairs. -/
def fakeBenchWith (refNs optNs : Nat) (aa : Nat × Nat) (digOpt : UInt64) (sampleErr : Nat)
    (calls : IO.Ref Nat) : Module → List (String × String) → String → Nat → IO BenchOutcome :=
  fun _ _ _ runs => do
    calls.modify (· + 1)
    let ab := (List.range runs).map fun r =>
      { round := r, refNs := refNs, optNs := optNs, workUnitsRef := 7, workUnitsOpt := 7,
        digestRef := 42, digestOpt := digOpt, errorCount := sampleErr : BenchSample }
    return ((List.range runs).map fun _ => aa, 0, ab)

/-- Fake benchmark with per-round A/B samples and a fixed A/A error count. -/
def fakeBenchRounds (sample : Nat → BenchSample) (aaErrors : Nat) (calls : IO.Ref Nat) :
    Module → List (String × String) → String → Nat → IO BenchOutcome :=
  fun _ _ _ runs => do
    calls.modify (· + 1)
    return ((List.range runs).map fun _ => (1000, 1000), aaErrors, (List.range runs).map sample)

def winSample (r : Nat) : BenchSample :=
  { round := r, refNs := 1000, optNs := 500, workUnitsRef := 7, workUnitsOpt := 7,
    digestRef := 42, digestOpt := 42, errorCount := 0 }

/-- A rejected run with no emitted certificate and a fresh receipt (stale files gone). -/
def checkRejected (label : String) (outDir : System.FilePath) (stem : String)
    (r : OptimizeRunReceipt) : IO Unit := do
  unless !r.gatePassed && !r.certsEmitted && r.certifiedConeCount == 0 && r.certCandidateCount == 1 do
    throw <| IO.userError s!"[Wave3Gate e2e] FAIL {label}: gate fields ({r.gateReason})"
  unless !(← artifactExists (outDir / (stem ++ "Optimized.lean"))) &&
      !(← artifactExists (outDir / "certs" / "Certs" / (stem ++ "Cert.lean"))) &&
      !(← artifactExists (outDir / "certs" / "Certs.lean")) do
    throw <| IO.userError s!"[Wave3Gate e2e] FAIL {label}: certificate artifact present"
  unless !(← isStale (outDir / "certs" / "receipts.json")) do
    throw <| IO.userError s!"[Wave3Gate e2e] FAIL {label}: stale receipts.json"

def expectThrows (label : String) (act : IO Unit) : IO Unit := do
  let threw ← (do act; pure false).catchExceptions (fun _ => pure true)
  unless threw do throw <| IO.userError s!"[Wave3Gate e2e] {label}: expected rejection"

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"[Wave3Gate e2e] FAIL {label}"

def gateE2E : IO Unit := do
  let root ← IO.FS.createTempDir
  try
    let src := (root / "GateFixture.lean").toString
    let stem := optimizeSourceStem src
    let ingestOk : IO (Module × List (String × String) × String) := pure (gateModule, [], "")
    let calls ← IO.mkRef 0

    -- (a) runs < 11: rejected before ingest/bench, stale artifacts removed
    let outA := root / "a"
    seedStale outA stem
    expectThrows "runs=10" do
      let _ ← runOptimizeWith src outA 10 ingestOk (fakeBench 1000 500 calls)
    check "runs<11 clears stale artifacts" !(← anyArtifactExists outA stem)
    check "runs<11 never benchmarks" ((← calls.get) == 0)

    -- (b) ingestion / elaboration failure: stale artifacts removed
    let outB := root / "b"
    seedStale outB stem
    expectThrows "ingest failure" do
      let _ ← runOptimizeWith src outB 11 (throw <| IO.userError "elab failed") (fakeBench 1000 500 calls)
    check "ingest failure clears stale artifacts" !(← anyArtifactExists outB stem)

    -- (c) dangling symlink at a stale path is removed
    let outC := root / "c"
    seedStale outC stem
    let stage1 := outC / s!"{stem}Optimized.lean"
    IO.FS.removeFile stage1
    let ln ← IO.Process.output { cmd := "ln", args := #["-s", (root / "missing-target").toString, stage1.toString] }
    check "ln -s" (ln.exitCode == 0)
    expectThrows "runs=5" do
      let _ ← runOptimizeWith src outC 5 ingestOk (fakeBench 1000 500 calls)
    check "dangling symlink removed" !(← anyArtifactExists outC stem)

    -- (d) benchmark loss: benchmarked, gate fails, no certificate, receipt reports 0 certs
    let outD := root / "d"
    seedStale outD stem
    let rLoss ← runOptimizeWith src outD 11 ingestOk (fakeBench 1000 1500 calls)
    check "loss benchmarked once" ((← calls.get) == 1)
    check "loss gate fields" (!rLoss.gatePassed && !rLoss.beatsControl2x && !rLoss.certsEmitted &&
      rLoss.certifiedConeCount == 0 && rLoss.certCandidateCount == 1 && rLoss.gateRunsOk)
    check "loss leaves no Stage-1" !(← (outD / s!"{stem}Optimized.lean").pathExists)
    check "loss leaves no Stage-2" !(← (outD / "certs" / "Certs" / s!"{stem}Cert.lean").pathExists)
    let lossJson ← IO.FS.readFile (outD / "certs" / "receipts.json")
    check "loss receipt is fresh" ((lossJson.splitOn "\"certified_cone_count\":0").length == 2 &&
      (lossJson.splitOn "\"certs_emitted\":false").length == 2)

    -- (e) gain below 2x A/A spread: gate fails, no certificate
    let outE := root / "e"
    let rNoise ← runOptimizeWith src outE 11 ingestOk (fun m f c n => do
      let (_, e, ab) ← fakeBench 1000 990 calls m f c n
      return ((List.range n).map fun _ => (1000, 1020), e, ab))
    check "noise gate fails" (!rNoise.gatePassed && rNoise.certifiedConeCount == 0 &&
      !(← (outE / s!"{stem}Optimized.lean").pathExists))

    -- (f) no candidate: nothing benchmarked, distinct reason, no error count
    let outF := root / "f"
    let before ← calls.get
    let rNone ← runOptimizeWith src outF 11
      (pure ({ moduleName := "GateFixture", decls := [{ mul8Decl with name := "l_id", body := .ret 0 }] }, [], ""))
      (fakeBench 1000 500 calls)
    check "no-candidate not benchmarked" ((← calls.get) == before)
    check "no-candidate receipt" (rNone.errorCount == 0 && rNone.gateRunsOk && !rNone.gatePassed &&
      rNone.certifiedConeCount == 0 && rNone.gateReason.startsWith "not_benchmarked")

    -- (g) benchmark win: certificates emitted after the benchmark for the changed cone only
    let outG := root / "g"
    seedStale outG stem
    let rWin ← runOptimizeWith src outG 11 ingestOk (fakeBench 1000 500 calls)
    check "win gate fields" (rWin.gatePassed && rWin.beatsControl2x && rWin.certsEmitted &&
      rWin.certifiedConeCount == 1 && rWin.abGainPermille == 500)
    let stage1Txt ← IO.FS.readFile (outG / s!"{stem}Optimized.lean")
    check "win Stage-1 has fresh csimp" ((stage1Txt.splitOn "@[csimp] theorem mul8_csimp").length == 2 &&
      (stage1Txt.splitOn "old_csimp").length == 1)
    check "win Stage-2 cert" (← (outG / "certs" / "Certs" / s!"{stem}Cert.lean").pathExists)

    -- (h) refutation by threshold: positive gain (10‰) below 2 * A/A spread (20‰ → 40‰)
    let outH := root / "h"
    seedStale outH stem
    let rLow ← runOptimizeWith src outH 11 ingestOk (fakeBenchWith 1000 990 (1000, 1020) 42 0 calls)
    checkRejected "gain below threshold" outH stem rLow
    check "gain below threshold reason" (rLow.abGainPermille == 10 && rLow.aaSpreadPermille == 20 &&
      rLow.gateRunsOk && rLow.gateReason.startsWith "ab_gain_permille 10 < 2 * aa_spread_permille 20")

    -- (i) benchmark error: per-sample error counts fail the gate even with a large win
    let outI := root / "i"
    seedStale outI stem
    let rErr ← runOptimizeWith src outI 11 ingestOk (fakeBenchWith 1000 500 (1000, 1000) 42 1 calls)
    checkRejected "bench sample error" outI stem rErr
    check "bench sample error count" (rErr.errorCount == 11 && rErr.gateReason == "error_count 11 != 0")

    -- (j) benchmark action throws: run fails, stale artifacts already cleared, no certificate
    let outJ := root / "j"
    seedStale outJ stem
    expectThrows "bench throws" do
      let _ ← runOptimizeWith src outJ 11 ingestOk (fun _ _ _ _ => throw <| IO.userError "bench crashed")
    check "bench throw leaves no artifact" !(← anyArtifactExists outJ stem)

    -- (k) digest mismatch: optimized binary's digest differs from the reference
    let outK := root / "k"
    seedStale outK stem
    let rDig ← runOptimizeWith src outK 11 ingestOk (fakeBenchWith 1000 500 (1000, 1000) 43 0 calls)
    checkRejected "digest mismatch" outK stem rDig
    check "digest mismatch fields" (!rDig.digestsMatched && rDig.errorCount == 1)

    -- (l) N < 11 for every N in 0..10: rejected before ingest and benchmark, stale artifacts cleared
    for n in List.range 11 do
      let outL := root / s!"l{n}"
      seedStale outL stem
      let ingested ← IO.mkRef false
      let before ← calls.get
      expectThrows s!"runs={n}" do
        let _ ← runOptimizeWith src outL n (do ingested.set true; ingestOk) (fakeBench 1000 500 calls)
      check s!"runs={n} never ingests" !(← ingested.get)
      check s!"runs={n} never benchmarks" ((← calls.get) == before)
      check s!"runs={n} clears stale artifacts" !(← anyArtifactExists outL stem)

    -- (m) a directory at any one artifact path: run fails and the other five stale files survive
    for k in List.range 6 do
      let outM := root / s!"m{k}"
      seedStale outM stem
      let dirPath := (artifactPaths outM stem)[k]!
      IO.FS.removeFile dirPath
      IO.FS.createDirAll dirPath
      let ingested ← IO.mkRef false
      expectThrows s!"directory at artifact {k}" do
        let _ ← runOptimizeWith src outM 11 (do ingested.set true; ingestOk) (fakeBench 1000 500 calls)
      check s!"directory {k}: never ingests" !(← ingested.get)
      check s!"directory {k}: nothing deleted" ((← countArtifacts outM stem) == 6)
      for p in artifactPaths outM stem do
        if p != dirPath then check s!"directory {k}: {p} still stale" (← isStale p)

    -- (n) non-NotFound IO error (EACCES on `certs/`): run fails and Stage-1 is not deleted
    let outN := root / "n"
    seedStale outN stem
    let certsDir := outN / "certs"
    let chmod ← IO.Process.output { cmd := "chmod", args := #["000", certsDir.toString] }
    check "chmod 000" (chmod.exitCode == 0)
    let denied ← (do let _ ← (certsDir / "Certs.lean").symlinkMetadata; pure false).catchExceptions
      (fun e => pure (match e with | .permissionDenied .. => true | _ => false))
    try
      if denied then
        let outcome ← (do let _ ← runOptimizeWith src outN 11 ingestOk (fakeBench 1000 500 calls); pure "succeeded")
          |>.catchExceptions (fun e => pure (match e with
            | .permissionDenied .. => "permissionDenied" | _ => s!"other error: {e}"))
        check s!"(n) EACCES: run fails with permissionDenied (got {outcome})" (outcome == "permissionDenied")
        check "(n) EACCES: Stage-1 not deleted" (← isStale (outN / (stem ++ "Optimized.lean")))
      else
        IO.println "[Wave3Gate e2e] SKIP (n) EACCES: chmod 000 on certs/ did not deny access (running as root?)"
    finally
      let _ ← IO.Process.output { cmd := "chmod", args := #["755", certsDir.toString] }

    -- (o) a second source stem: stale artifacts of that stem are cleared and a win emits under it
    let src2 := (root / "OtherStem.lean").toString
    let stem2 := optimizeSourceStem src2
    check "(o) second stem" (stem2 == "OtherStem")
    let outO := root / "o"
    seedStale outO stem2
    expectThrows "(o) runs=10 second stem" do
      let _ ← runOptimizeWith src2 outO 10 ingestOk (fakeBench 1000 500 calls)
    check "(o) second stem: stale artifacts cleared" !(← anyArtifactExists outO stem2)
    let rO ← runOptimizeWith src2 outO 11 ingestOk (fakeBench 1000 500 calls)
    check "(o) second stem: win emits" (rO.gatePassed && rO.certifiedConeCount == 1)
    check "(o) second stem: Stage-1 under stem" (← (outO / "OtherStemOptimized.lean").pathExists)
    check "(o) second stem: Stage-2 under stem" (← (outO / "certs" / "Certs" / "OtherStemCert.lean").pathExists)
    check "(o) second stem: no fixture-stem artifact" !(← (outO / s!"{stem}Optimized.lean").pathExists)

    -- (p) per-sample digests agree within each round but differ across rounds
    let outP := root / "p"
    seedStale outP stem
    let rP ← runOptimizeWith src outP 11 ingestOk
      (fakeBenchRounds (fun r => { winSample r with digestRef := r.toUInt64, digestOpt := r.toUInt64 }) 0 calls)
    checkRejected "(p) cross-sample digest drift" outP stem rP
    check "(p) cross-sample digest drift fields" (!rP.digestsMatched && rP.errorCount == 1)

    -- (q) work units mismatch (ref vs opt), then drift across rounds
    let outQ := root / "q"
    seedStale outQ stem
    let rQ ← runOptimizeWith src outQ 11 ingestOk
      (fakeBenchRounds (fun r => { winSample r with workUnitsOpt := 8 }) 0 calls)
    checkRejected "(q) work units mismatch" outQ stem rQ
    check "(q) work units mismatch fields" (!rQ.workUnitsMatched && rQ.errorCount == 0 &&
      rQ.gateReason == "work_units mismatch")
    let outQ2 := root / "q2"
    let rQ2 ← runOptimizeWith src outQ2 11 ingestOk
      (fakeBenchRounds (fun r => { winSample r with workUnitsRef := r.toUInt64, workUnitsOpt := r.toUInt64 }) 0 calls)
    checkRejected "(q) cross-sample work units drift" outQ2 stem rQ2
    check "(q) cross-sample work units drift fields" (!rQ2.workUnitsMatched && rQ2.gateReason == "work_units mismatch")

    -- (r) non-zero A/A errors fail the gate even with a clean A/B win
    let outR := root / "r"
    seedStale outR stem
    let rR ← runOptimizeWith src outR 11 ingestOk (fakeBenchRounds winSample 2 calls)
    checkRejected "(r) A/A errors" outR stem rR
    check "(r) A/A errors fields" (rR.errorCount == 2 && rR.gateReason == "error_count 2 != 0")
  finally
    IO.FS.removeDirAll root

#eval gateE2E

end LeanNative.Tests.Wave3Gate
