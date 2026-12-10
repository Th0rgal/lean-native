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

end LeanNative.Tests.Wave3Gate
