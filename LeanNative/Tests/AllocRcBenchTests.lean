import LeanNative
import LeanNative.Driver.Optimize
import LeanNative.Driver.BuildExe
import LeanNative.IR.LCNFIngest
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole

/-!
# Allocation and RC stress workload suite (`LeanNative.Tests.AllocRcBenchTests`)

Build-time checks cover:
1. The deterministic `<work_units> <error_count> <digest>` contract of the workload via
   `parseBenchStdout` and the reference digest (`1500000 0 8005872901762873048`).
2. The default four-pass pipeline (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`)
   on `LNIR0` allocation/RC cones: `PerceusReuse` fuses `rcDec slot 1 + alloc` into `.reuse`;
   `UnboxScalarTuple` removes a `box -> unbox` roundtrip and folds a local scalar tuple projection
   into a `copy`; `WordPeephole` reduces a straight-line `i64` cone and `fastCheckDeclPair` agrees.
3. Gate rejection contracts: seed and digest-order mutants each report a digest error,
   a run reporting `error_count > 0` fails the gate, and a candidate that is only faster to
   compile while its runtime median is not better (`abGainPermille = 0`) is rejected.
4. Static allocation and RC counts on the actual ingested `LNIR0` of
   `benchmarks/workloads/AllocRcBench.lean`, before and after `optimizeModule`. The same allocation
   budget rejects a boxed Cell loop even though its output is unchanged.

Each site counts once regardless of loop frequency or RC operand magnitude.
The static counts include boxed entry points that direct calls may bypass.
-/

namespace LeanNative.Tests.AllocRcBench

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Driver
open LeanNative.Driver.Optimize
open LeanNative.Driver.BuildExe
open LeanNative.Backend.FastCheck

/-! ## 1. Printed output contract -/

/-- Deterministic reference digest printed by `benchmarks/workloads/AllocRcBench.lean`. -/
def referenceDigest : UInt64 := 8005872901762873048

def referenceLine : String := "1500000 0 8005872901762873048\n"

def workload := "benchmarks/workloads/AllocRcBench.lean"

#guard parseBenchStdout referenceLine = (1500000, 0, referenceDigest)
-- Garbage stdout fails closed (`errorCount + 1`).
#guard (parseBenchStdout "not a digest\n").2.1 == 1

/-! ## 2. Default four-pass pipeline on allocation / RC cones -/

/-- Static instruction sites across all branches, irrespective of execution frequency. -/
structure Counts where
  alloc : Nat := 0
  reuse : Nat := 0
  inc : Nat := 0
  dec : Nat := 0
  deriving BEq, Repr, Lean.ToJson

instance : Add Counts where
  add a b := ⟨a.alloc + b.alloc, a.reuse + b.reuse, a.inc + b.inc, a.dec + b.dec⟩

mutual
def countAlt (acc : Counts) : Alt Code → Counts
  | .ctorAlt _ _ _ b | .litAlt _ b => acc + staticCounts b

def staticCounts : Code → Counts
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .call _ _ _ _ k => staticCounts k
  | .alloc _ _ _ _ k => { alloc := 1 } + staticCounts k
  | .reuse _ _ _ _ _ k => { reuse := 1 } + staticCounts k
  | .rcInc _ _ k => { inc := 1 } + staticCounts k
  | .rcDec _ _ k => { dec := 1 } + staticCounts k
  | .cases _ alts def? =>
    alts.foldl countAlt (match def? with | some d => staticCounts d | none => {})
  | .jp _ _ x y | .guard _ x y => staticCounts x + staticCounts y
  | .jmp .. | .ret _ | .unreachable => {}
end

def rcReuseBody : Code :=
  .rcDec 1 1 (.alloc 2 0 [] [(0, .i64)] (.ret 2))

#guard (staticCounts rcReuseBody).reuse == 0
#guard
  let c' := PerceusReuse.perceusCode [0, 1, 2] rcReuseBody
  Code.exactEq c' (.reuse 2 1 0 [] [(0, .i64)] (.ret 2)) && (staticCounts c').reuse == 1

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

-- A `i64` cone with a straight-line arithmetic roundtrip: `WordPeephole` removes the `+ 0`, and
-- `fastCheckDeclPair` agrees.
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

/-- Synthetic boundary fixture for gate unit tests only. -/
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

/-- Run actual source through the interpreter, including its own digest check. -/
def runSource (path : System.FilePath) : IO (UInt64 × Nat × UInt64) := do
  let out ← IO.Process.output { cmd := "lean", args := #["--run", path.toString] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"workload failed: {out.stderr} {out.stdout}"
  let parsed := parseBenchStdout out.stdout
  unless out.stdout == s!"{parsed.1} {parsed.2.1} {parsed.2.2}\n" do
    throw <| IO.userError s!"malformed output: {repr out.stdout}"
  return parsed

run_cmd do
  let ref ← runSource workload
  unless ref == parseBenchStdout referenceLine do
    throwError "unexpected workload output {repr ref}"
  let src ← IO.FS.readFile workload
  for (target, replacement) in [
      ("mixN (mixN a b) c", "mixN (mixN b a) c"),
      ("stageFlag flagIters 1 0", "stageFlag flagIters 2 0")] do
    let mutant := src.replace target replacement
    unless mutant != src do throwError "mutation no longer applies: {target}"
    let result ← IO.FS.withTempDir fun dir => do
      let path := dir / "Mutant.lean"
      IO.FS.writeFile path mutant
      runSource path
    let gate := benchmarkGate { yesInput with
      workUnitsMatched := ref.1 == result.1,
      digestsMatched := ref.2.2 == result.2.2, errorCount := result.2.1 }
    unless result.1 == ref.1 && result.2.1 == 1 && result.2.2 != ref.2.2 && !gate.passed do
      throwError "mutating {target} must fail the digest check and gate, got {repr result}"

/-! ## 4. Static LNIR0 counts on the workload -/

private def workloadCounts (path : String) : IO (String → IO (Counts × Counts)) := do
  let (raw, fbs) ← withElaboratedFile path `Main do
    LCNFIngest.ingestLocalImpureModule path ""
  unless fbs.isEmpty do throw <| IO.userError s!"ingestion failed for {path}: {repr fbs}"
  let opt := (optimizeModule raw).1
  return fun name => do
    let some d := raw.findDecl? name | throw <| IO.userError s!"missing input {name}"
    let some o := opt.findDecl? name | throw <| IO.userError s!"missing output {name}"
    return (staticCounts d.body, staticCounts o.body)

-- Only count allocations here so an unrelated RC change cannot reject the mutant.
private def withinCellBudget (sites : Counts × Counts) : Bool :=
  sites.1.alloc == 0 && sites.2.alloc ≤ 1

run_cmd do
  let counts ← workloadCounts workload
  let check (name : String) (before after : Counts) : IO Unit := do
    let observed ← counts name
    unless observed == (before, after) do
      throw <| IO.userError s!"unexpected allocation/RC counts for {name}: {repr observed}"
  -- Reuse occurs in boxed entry points, not necessarily on the direct call path.
  for kind in ["Flag", "Pair", "Cell"] do
    check s!"l_sum{kind}___boxed" { alloc := 1, dec := 1 } { reuse := 1 }
  -- Inlining moves constructor sites into the loop bodies. Flag has two branches.
  for (kind, sites) in [("Flag", 2), ("Pair", 3), ("Cell", 1)] do
    check s!"l_stage{kind}" { dec := 3 } { alloc := sites, dec := 3 }

  -- Passing (v, 0) to the noinline sumPair boxes v while preserving v + 0.
  let src ← IO.FS.readFile workload
  let boxed := src.replace "(sumCell c)" "(sumPair (sumCell c, 0))"
  unless boxed != src do throwError "boxing mutation no longer applies"
  let original ← counts "l_stageCell"
  unless withinCellBudget original do throwError "original exceeds Cell budget: {repr original}"
  let mutant ← IO.FS.withTempDir fun dir => do
    let path := dir / "Boxed.lean"
    IO.FS.writeFile path boxed
    let result ← runSource path
    unless result == parseBenchStdout referenceLine do
      throwError "boxing changed workload output: {repr result}"
    let boxedCounts ← workloadCounts path.toString
    boxedCounts "l_stageCell"
  unless !withinCellBudget mutant && mutant.1.alloc > original.1.alloc &&
      mutant.2.alloc > original.2.alloc do
    throwError "expected extra Cell allocations before and after optimization: {repr original} vs {repr mutant}"

end LeanNative.Tests.AllocRcBench
