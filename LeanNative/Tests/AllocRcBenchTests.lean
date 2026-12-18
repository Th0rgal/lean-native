import LeanNative
import LeanNative.Driver.Optimize
import LeanNative.Driver.BuildExe
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole

/-!
# Allocation and RC stress workload suite (`LeanNative.Tests.AllocRcBenchTests`)

Compile-time `#guard` checks for:
1. The deterministic `<work_units> <error_count> <digest>` contract of the workload via
   `parseBenchStdout` and the reference digest.
2. The default four-pass pipeline (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`)
   on `LNIR0` allocation/RC cones: `PerceusReuse` fuses `rcDec slot 1 + alloc` into `.reuse` and
   cancels a read-only borrow pair; `UnboxScalarTuple` removes a `box -> unbox` roundtrip and folds
   a local scalar tuple projection into a `copy`; a workload-style `i64` cone is reduced by the
   pipeline and `fastCheckDeclPair` agrees.
3. Gate rejection contracts: a mutated workload with a different digest and `error_count > 0`,
   a run reporting `error_count > 0`, and a candidate that is only faster to compile while its
   runtime median is not better (`abGainPermille = 0`) are all rejected.
-/

namespace LeanNative.Tests.AllocRcBench

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Driver
open LeanNative.Driver.Optimize
open LeanNative.Driver.BuildExe
open LeanNative.Backend.FastCheck

/-! ## 1. Printed output contract -/

/-- Deterministic reference digest printed by `benchmarks/workloads/AllocRcBench.lean`. -/
def referenceDigest : UInt64 := 16837391766592355134

def referenceLine : String := "16012800 0 16837391766592355134\n"

def mutatedLine : String := "16012800 1 12040937274653705842\n"

def parsedReference : UInt64 × Nat × UInt64 := parseBenchStdout referenceLine

def parsedMutant : UInt64 × Nat × UInt64 := parseBenchStdout mutatedLine

#guard parsedReference = (16012800, 0, referenceDigest)
#guard parsedReference.2.1 == 0
#guard parsedReference.2.2 == referenceDigest
-- A mutated workload that silently boxes a value reports `error_count = 1` and a different digest.
#guard parsedMutant.2.1 == 1
#guard parsedMutant.2.2 != referenceDigest
#guard parsedMutant != parsedReference
-- Garbage stdout fails closed (`errorCount + 1`).
#guard (parseBenchStdout "not a digest\n").2.1 == 1

/-! ## 2. Default four-pass pipeline on allocation / RC cones -/

mutual

/-- Number of `.reuse` nodes in one alternative body. -/
def reuseCountAlt (n : Nat) : Alt Code → Nat
  | .ctorAlt _ _ _ b => n + reuseCount b
  | .litAlt _ b => n + reuseCount b

/-- Number of `.reuse` nodes in `c`. -/
def reuseCount : Code → Nat
  | .letLit _ _ _ k => reuseCount k
  | .letOp _ _ _ _ k => reuseCount k
  | .alloc _ _ _ _ k => reuseCount k
  | .reuse _ _ _ _ _ k => reuseCount k + 1
  | .rcInc _ _ k => reuseCount k
  | .rcDec _ _ k => reuseCount k
  | .call _ _ _ _ k => reuseCount k
  | .cases _ alts def? =>
    alts.foldl (init := 0) reuseCountAlt +
      (match def? with | some d => reuseCount d | none => 0)
  | .jp _ _ body k => reuseCount body + reuseCount k
  | .jmp .. | .ret _ | .unreachable => 0
  | .guard _ x y => reuseCount x + reuseCount y

end

def rcReuseBody : Code :=
  .rcDec 1 1 (.alloc 2 0 [] [(0, .i64)] (.ret 2))

#guard reuseCount rcReuseBody == 0
#guard
  let c' := PerceusReuse.perceusCode [0, 1, 2] rcReuseBody
  Code.exactEq c' (.reuse 2 1 0 [] [(0, .i64)] (.ret 2)) && reuseCount c' == 1

-- Without the `.obj` type fact the slot is scalar and must NOT fuse into `.reuse`.
#guard
  let cS := PerceusReuse.perceusCode [] rcReuseBody
  Code.exactEq cS rcReuseBody

-- Read-only borrow pair (`rcInc x 1; projScalar; rcDec x 1`) is cancelled by `PerceusReuse`.
def rcBorrowBody : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1 (.ret 1)))

#guard
  Code.exactEq (PerceusReuse.perceusCode [0] rcBorrowBody)
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0] (.ret 1))

-- `UnboxScalarTuple` removes an immediate `box .i32 -> unbox .i32` roundtrip.
def boxUnboxDecl : Decl := {
  name := "box_unbox_roundtrip_i32"
  params := [{ id := 0, name := "x", ty := .scalar .i32 }]
  retTy := .scalar .i32
  body :=
    .letOp 1 .obj (.box .i32) [0]
      (.letOp 2 (.scalar .i32) (.unbox .i32) [1] (.ret 2))
}

#guard
  Code.exactEq (UnboxScalarTuple.runDecl boxUnboxDecl).body
    (.letOp 2 (.scalar .i32) .copy [0] (.ret 2))

-- `UnboxScalarTuple` folds a non-escaping scalar tuple allocation and projection into a `copy`.
def tupleProjDecl : Decl := {
  name := "tuple_proj_non_escaping"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .alloc 1 0 [] [(0, .i64)]
      (.letOp 2 (.scalar .i64) (.projScalar 0 .i64) [1]
        (.rcDec 1 1 (.ret 2)))
}

#guard
  Code.exactEq (UnboxScalarTuple.runDecl tupleProjDecl).body
    (.letOp 2 (.scalar .i64) .copy [0] (.ret 2))

-- A `i64` cone with the workload's straight-line arithmetic roundtrip: `WordPeephole` removes
-- the `+ 0`, and `fastCheckDeclPair` agrees.
def hotConeDecl : Decl := {
  name := "alloc_rc_cone"
  params := [
    { id := 0, name := "x", ty := .scalar .i64 },
    { id := 1, name := "k", ty := .scalar .i64 }
  ]
  retTy := .scalar .i64
  body :=
    .letLit 2 (.scalar .i64) (.word .i64 7#64)
      (.letOp 3 (.scalar .i64) (.add .i64) [0, 2]
        (.letLit 4 (.scalar .i64) (.word .i64 8#64)
          (.letOp 5 (.scalar .i64) (.mul .i64) [3, 4]
            (.letLit 6 (.scalar .i64) (.word .i64 0#64)
              (.letOp 7 (.scalar .i64) (.add .i64) [5, 6]
                (.letOp 8 (.scalar .i64) (.bxor .i64) [7, 1] (.ret 8)))))))
}

def hotConeOpt : Decl := WordPeephole.runDecl hotConeDecl

def hotConeFc : FastCheckResult String :=
  fastCheckDeclPair hotConeDecl hotConeOpt [hotConeDecl] [hotConeOpt]

#guard !Decl.exactEq hotConeDecl hotConeOpt
#guard hotConeFc.passed && hotConeFc.samplesTested > 0

/-! ## 3. Gate rejection contracts -/

def yesInput : BenchGateInput :=
  { runs := 11, aaPairCount := 11, abSampleCount := 11, errorCount := 0,
    workUnitsMatched := true, digestsMatched := true, abGainPermille := 60,
    aaSpreadPermille := 20 }

#guard (benchmarkGate yesInput).passed
#guard (benchmarkGate yesInput).reason == "ok"

-- A run reporting `error_count > 0` fails the gate even when the gain is large.
#guard !(benchmarkGate { yesInput with errorCount := 1 }).passed
#guard (benchmarkGate { yesInput with errorCount := 1 }).beatsControl2x == false
#guard ((benchmarkGate { yesInput with errorCount := 2 }).reason).startsWith "error_count"

-- A mutated workload whose digest changed fails the digest check.
#guard !(benchmarkGate { yesInput with digestsMatched := false }).passed
#guard (benchmarkGate { yesInput with digestsMatched := false }).reason == "digest mismatch"

-- A candidate only faster to compile but not faster to run (`abGainPermille = 0`) is rejected.
#guard !(benchmarkGate { yesInput with abGainPermille := 0, aaSpreadPermille := 0 }).passed
#guard (benchmarkGate { yesInput with abGainPermille := 0, aaSpreadPermille := 0 }).reason ==
  "ab_gain_permille = 0"

-- A small runtime win that does not clear the A/A noise floor is rejected.
#guard !(benchmarkGate { yesInput with abGainPermille := 39, aaSpreadPermille := 20 }).passed
#guard (benchmarkGate { yesInput with abGainPermille := 40, aaSpreadPermille := 20 }).passed

-- Fewer than 11 pairs is rejected regardless of the measured gain.
#guard !(benchmarkGate { yesInput with runs := 10 }).passed

end LeanNative.Tests.AllocRcBench
