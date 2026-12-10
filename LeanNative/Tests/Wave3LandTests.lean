import LeanNative
import LeanNative.Driver.Optimize
import LeanNative.Proofs.Passes.DagLandProofs

/-!
# Wave 3 Certified DAG Rewrite Landing Suite (`LeanNative.Tests.Wave3LandTests`)

`lean-native optimize` feeds ingested `LNIR0` into the congruence DAG, and a producer's rewrite
lands only when its certificate checks and the benchmark gate passes:
1. Pure `landWith` checks: the default producer's rewrite lands; an empty / forged trace or a
   refused admission leaves the code unchanged; `backMap ∘ embed` round-trips on concrete inputs.
2. End-to-end `runOptimizeWith` (fake ingest + fake benchmark, real filesystem):
   (a) certified + benchmark win: the rewrite lands and its Stage-1 `@[csimp]` is emitted;
   (b) certificate fails: the benchmarked proposal is not landed and no certificate is emitted;
   (c) benchmark gate rejects: nothing lands; (d) a wrong proposal is dropped by FastCheck.
3. Positive witness: `l_hotStep` exactly as ingested from `benchmarks/HotPolyBenchmark.lean`
   (`(x <<< 3 ^^^ k) ^^^ k`) lands the certified `xor_cancel` rewrite to `x <<< 3`.
-/

namespace LeanNative.Tests.Wave3Land

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagEmbed
open LeanNative.Transform.DagLand
open LeanNative.Backend.FastCheck
open LeanNative.Driver.Optimize

def i64 : LNIRType := .scalar .i64

/-- `((x * y) &&& (x * y)) + 0` with the product computed twice: lands as a single `x * y`. -/
def redCode : Code :=
  .letOp 2 i64 (.mul .i64) [0, 1] <| .letOp 3 i64 (.mul .i64) [0, 1] <|
  .letOp 4 i64 (.band .i64) [2, 3] <| .letLit 5 i64 (.word .i64 0) <|
  .letOp 6 i64 (.add .i64) [4, 5] <| .ret 6

/-- `l_hotStep` as `lean-native` ingests it from `benchmarks/HotPolyBenchmark.lean`. -/
def hotStepCode : Code :=
  .letLit 2 i64 (.word .i64 3) <| .letOp 3 i64 (.shl .i64) [0, 2] <|
  .letOp 4 i64 (.bxor .i64) [3, 1] <| .letOp 5 i64 (.bxor .i64) [4, 1] <| .ret 5

def evalQ (c : Code) (a b : UInt64) : Option (BitVec 64) :=
  evalScalarCodeQuick [] 64 [(0, a.toBitVec), (1, b.toBitVec)] c

def samples : List (UInt64 × UInt64) :=
  [(0, 0), (1, 2), (0xFFFFFFFFFFFFFFFF, 7), (0x9E3779B97F4A7C15, 0xC2B2AE3D27D4EB4F), (12345, 64)]

def agrees (c c' : Code) : Bool := samples.all fun (a, b) => evalQ c a b == evalQ c' a b && (evalQ c a b).isSome

/-- A producer that proposes the default target but withholds its certificate. -/
def noCertProducer (e : Embedded) : Candidate := { produce e with steps := [] }

/-- A producer forging a `refl` claim that the root equals a different (correct-valued) node. -/
def forgedProducer (e : Embedded) : Candidate :=
  let c := produce e
  { c with steps := [.refl c.tgt] }

/-- A producer proposing a wrong rewrite (`x * y` ⟶ `x + y`) with no valid certificate. -/
def wrongProducer (e : Embedded) : Candidate :=
  { extra := #[⟨.add, 0, 1⟩], steps := [.refl e.root], tgt := e.dag.nodes.size }

/-! ## 1. Pure landing -/

#guard (landWith produce true redCode).landed
#guard (landWith produce true redCode).certified
#guard agrees redCode (landWith produce true redCode).code
#guard match (landWith produce true redCode).code with
  | .letOp _ _ (.mul .i64) [0, 1] (.ret _) => true
  | _ => false

-- certificate fails: the original code is returned
#guard !(landWith noCertProducer true redCode).landed
#guard Code.exactEq (landWith noCertProducer true redCode).code redCode
#guard !(landWith forgedProducer true redCode).landed
#guard Code.exactEq (landWith forgedProducer true redCode).code redCode
#guard Code.exactEq (landWith wrongProducer true redCode).code redCode
-- ... although the uncertified proposal differs (that is what the benchmark measures)
#guard !Code.exactEq (proposeCode noCertProducer redCode) redCode
#guard agrees redCode (proposeCode noCertProducer redCode)

-- refused admission (benchmark gate failed): the original code is returned
#guard !(landWith produce false redCode).landed
#guard Code.exactEq (landWith produce false redCode).code redCode

-- outside the fragment: untouched
#guard !(landWith produce true (.letOp 2 i64 (.udiv .i64) [0, 1] (.ret 2))).embedded

-- round trip `backMap ∘ embed` on the shift fragment (masked shift amounts map back to `LNIR0`)
#guard (embed hotStepCode).any fun e =>
  (backMap e.dag e.inputs (hotStepCode.maxVar + 1) e.root).any (agrees hotStepCode ·)
#guard (embed redCode).any fun e =>
  (backMap e.dag e.inputs (redCode.maxVar + 1) e.root).any (agrees redCode ·)
-- `backMap` refuses `freeze` (outside the embeddable fragment)
#guard (backMap ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.freeze, 0, 0⟩]⟩ [0] 10 1).isNone

-- `sub` operand order survives `backMap ∘ embed` (`y - x`, not `x - y`)
def subCode : Code := .letOp 2 i64 (.sub .i64) [1, 0] <| .ret 2
#guard (embed subCode).any fun e =>
  (backMap e.dag e.inputs (subCode.maxVar + 1) e.root).any fun c' =>
    agrees subCode c' && match c' with
      | .letOp _ _ (.sub .i64) [1, 0] (.ret _) => true
      | _ => false
#guard evalQ subCode 1 2 == some 1#64

-- `xor_cancel` at `.eqExact` needs `nonPoison y` in `ctx`; `.refines` does not
def xorDag : Dag := ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.bxor, 0, 1⟩, ⟨.bxor, 2, 1⟩]⟩
#guard (checkDagStep xorDag [] #[] (.xor_cancel .eqExact 3)).isNone
#guard (checkDagStep xorDag [.nonPoison 0] #[] (.xor_cancel .eqExact 3)).isNone
#guard (checkDagStep xorDag [.nonPoison 1] #[] (.xor_cancel .eqExact 3)).isSome
#guard (checkDagStep xorDag [] #[] (.xor_cancel .refines 3)).isSome
#guard !checkDagTrace xorDag [] [.xor_cancel .eqExact 3] .eqExact 3 0

-- out-of-range producer output fails closed in `proposeCode` (no `set!` out of bounds)
def farTgtProducer (_ : Embedded) : Candidate := { tgt := 999 }
def badOperandProducer (e : Embedded) : Candidate :=
  { extra := #[⟨.add, 0, 500⟩], tgt := e.dag.nodes.size }
#guard Code.exactEq (proposeCode farTgtProducer redCode) redCode
#guard Code.exactEq (proposeCode badOperandProducer redCode) redCode
#guard Code.exactEq (landWith farTgtProducer true redCode).code redCode
#guard Code.exactEq (landWith badOperandProducer true redCode).code redCode

-- unsampled FastCheck results never let a DAG proposal through to the benchmark
#guard !proposalSampled { passed := true, samplesTested := 0, counterexample? := none }
#guard !proposalSampled { passed := false, samplesTested := 3, counterexample? := some "s" }
#guard proposalSampled { passed := true, samplesTested := 256, counterexample? := none }

/-! ## 3. Positive witness: HotPoly `l_hotStep` -/

#guard (landWith produce true hotStepCode).landed
#guard agrees hotStepCode (landWith produce true hotStepCode).code
#guard match (landWith produce true hotStepCode).code with
  | .letLit _ _ (.word .i64 3) (.letOp _ _ (.shl .i64) [0, _] (.ret _)) => true
  | _ => false

/-! ## 2. End-to-end `runOptimizeWith` -/

def redDecl : Decl :=
  { name := "l_red", params := [{ id := 0, name := "x", ty := i64 }, { id := 1, name := "y", ty := i64 }],
    retTy := i64, body := redCode }

def hotStepDecl : Decl := { redDecl with name := "l_hotStep", body := hotStepCode }

def landModule0 : Module := { moduleName := "LandFixture", decls := [redDecl, hotStepDecl] }

def fakeBench (refNs optNs : Nat) (calls : IO.Ref Nat) (seen : IO.Ref (List Module)) :
    Module → List (String × String) → String → Nat → IO BenchOutcome := fun m _ _ runs => do
  calls.modify (· + 1)
  seen.modify (· ++ [m])
  let aa := (List.range runs).map fun _ => (1000, 1000)
  let ab := (List.range runs).map fun r =>
    { round := r, refNs := refNs, optNs := optNs, workUnitsRef := 7, workUnitsOpt := 7,
      digestRef := 42, digestOpt := 42, errorCount := 0 : BenchSample }
  return (aa, 0, ab)

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"[Wave3Land e2e] FAIL {label}"

def coneOf (r : OptimizeRunReceipt) (n : String) : Option OptimizeConeReceipt := r.cones.find? (·.declName == n)

def landE2E : IO Unit := do
  let root ← IO.FS.createTempDir
  try
    let src := (root / "LandFixture.lean").toString
    let stem := optimizeSourceStem src
    let ingest : IO (Module × List (String × String) × String) := pure (landModule0, [], "")
    let calls ← IO.mkRef 0
    let seen ← IO.mkRef ([] : List Module)

    -- (a) certified + benchmark win: both rewrites land and get Stage-1 `@[csimp]` certificates
    let outA := root / "a"
    let rA ← runOptimizeWith src outA 11 ingest (fakeBench 1000 500 calls seen)
    check "win benchmarked the proposal" ((← seen.get).any fun m =>
      (m.findDecl? "l_red").any fun d => !Code.exactEq d.body redCode)
    check "win gate" (rA.gatePassed && rA.dagProposedCount == 2 && rA.dagLandedCount == 2)
    check "win cones" ((coneOf rA "l_red").any (fun c => c.dagLanded && c.certified) &&
      (coneOf rA "l_hotStep").any (fun c => c.dagLanded && c.certified))
    check "win certified count" (rA.certifiedConeCount == 2)
    let s1 ← IO.FS.readFile (outA / s!"{stem}Optimized.lean")
    check "win Stage-1 csimp" ((s1.splitOn "@[csimp] theorem red_csimp").length == 2 &&
      (s1.splitOn "@[csimp] theorem hotStep_csimp").length == 2)
    let js ← IO.FS.readFile (outA / "certs" / "receipts.json")
    check "win receipt" ((js.splitOn "\"dag_landed_count\":2").length == 2)

    -- (b) certificate fails: the proposal is benchmarked and wins, but nothing lands or is certified
    let outB := root / "b"
    let rB ← runOptimizeWith src outB 11 ingest (fakeBench 1000 500 calls seen) noCertProducer
    check "nocert benchmarked" (rB.gatePassed && rB.dagProposedCount == 2)
    check "nocert lands nothing" (rB.dagLandedCount == 0 && rB.certifiedConeCount == 0 &&
      rB.cones.all (!·.dagLanded))
    check "nocert no Stage-1" !(← (outB / s!"{stem}Optimized.lean").pathExists)

    -- (c) benchmark gate rejects: nothing lands, no certificate
    let outC := root / "c"
    let rC ← runOptimizeWith src outC 11 ingest (fakeBench 1000 1500 calls seen)
    check "loss gate" (!rC.gatePassed && rC.dagProposedCount == 2)
    check "loss lands nothing" (rC.dagLandedCount == 0 && rC.certifiedConeCount == 0)
    check "loss no Stage-1" !(← (outC / s!"{stem}Optimized.lean").pathExists)

    -- (d) a wrong proposal is refuted by FastCheck and dropped (not fatal, not benchmarked)
    let outD := root / "d"
    seen.set []
    let rD ← runOptimizeWith src outD 11 ingest (fakeBench 1000 500 calls seen) wrongProducer
    check "wrong dropped" (rD.dagProposedCount == 0 && rD.dagLandedCount == 0)
    check "wrong never benchmarked" ((← seen.get).all fun m =>
      (m.findDecl? "l_red").all fun d => Code.exactEq d.body redCode)
  finally
    IO.FS.removeDirAll root

#eval landE2E

end LeanNative.Tests.Wave3Land
