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

Kills the pipeline mutants "emit regardless of gate", "drop the `runs < 11` rejection" and
"drop stale-artifact deletion": every rejecting exit path must leave no Stage-1/2 artifact and no stale
`receipts.json`, and only a benchmark win emits certificates. -/

def gateModule : Module := { moduleName := "GateFixture", decls := [mul8Decl] }

def fakeBench (refNs optNs : Nat) (calls : IO.Ref Nat) :
    Module → List (String × String) → String → Nat → IO BenchOutcome := fun _ _ _ runs => do
  calls.modify (· + 1)
  let aa := (List.range runs).map fun _ => (1000, 1000)
  let ab := (List.range runs).map fun r =>
    { round := r, refNs := refNs, optNs := optNs, workUnitsRef := 7, workUnitsOpt := 7,
      digestRef := 42, digestOpt := 42, errorCount := 0 : BenchSample }
  return (aa, 0, ab)

def seedStale (outDir : System.FilePath) (stem : String) : IO Unit := do
  IO.FS.createDirAll (outDir / "certs" / "Certs")
  for path in optimizeArtifactPaths outDir stem do
    IO.FS.writeFile path "-- stale: @[csimp] theorem old_csimp; \"certified_cone_count\":2\n"

def anyArtifactExists (outDir : System.FilePath) (stem : String) : IO Bool :=
  (optimizeArtifactPaths outDir stem).anyM fun path =>
    (do let _ ← path.symlinkMetadata; pure true).catchExceptions (fun _ => pure false)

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
  finally
    IO.FS.removeDirAll root

#eval gateE2E

end LeanNative.Tests.Wave3Gate
