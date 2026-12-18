import LeanNative.Proofs.Dataflow.ExtractProofs
import LeanNative.Proofs.Dataflow.StreamFuseProofs

namespace LeanNative.Tests.DataflowExtract
open LeanNative.Dataflow Extract

private def seed : Lean.Expr :=
  .app (.app (.app (.const `OfNat.ofNat [.zero]) (.const `UInt64 [])) (.lit (.natVal 7)))
    (.app (.const `UInt64.instOfNat []) (.lit (.natVal 7)))

private def squares := Kernel.foldl (.map .square) seed .u64Add
private def env := exprEnv 4

example : ValRel env 4 := fun _ => rfl
example : Extract.extract squares = some (fun n => .fusedMapReduce n 7 .square .u64Add) := rfl
example : SourceEval squares env = some (.scalar 21) := by decide

def extractDropDepMutant : Kernel → Option (UInt64 → DataflowPlan)
  | .foldl (.map f) z _ => do
    let init ← literal? z
    return fun n => .seqLoopFallback n init (fun _ i => f.eval i)
  | k => Extract.extract k

def extractReplicateInitMutant : Kernel → Option (UInt64 → DataflowPlan)
  | .foldl (.map f) z op => do
    let init ← literal? z
    return fun n => .seqLoopFallback n 0 (fun a i => op.eval a (op.eval init (f.eval i)))
  | k => Extract.extract k

open Lean in
private def rawSquares : Expr :=
  let w := mkConst ``UInt64
  let t := mkConst ``Nat
  let bin := fun fn inst base x y => mkApp6 (mkConst fn [.zero,.zero,.zero]) w w w
    (mkApp2 (mkConst inst [.zero]) w (mkConst base)) x y
  let i := mkApp (mkConst ``UInt64.ofNat) (mkBVar 0)
  let sq := bin ``HMul.hMul ``instHMul ``instMulUInt64 i i
  let rhs := bin ``HAdd.hAdd ``instHAdd ``instAddUInt64 (mkBVar 1) sq
  let step := mkLambda `a .default w (mkLambda `i .default t rhs)
  let xs := mkApp (mkConst ``List.range) (mkApp (mkConst ``UInt64.toNat) (mkBVar 0))
  mkLambda `n .default w (mkApp5 (mkConst ``List.foldl [.zero,.zero]) w t step seed xs)

private theorem raw_recognized : recognize? rawSquares = some squares := by rfl

private theorem raw_eval : evalRecognizedExpr rawSquares env = SourceEval squares env :=
  recognize_sound raw_recognized (n := 4) (fun _ => rfl)

theorem dropDep_counterexample : ∃ df, extractDropDepMutant squares = some df ∧
    SourceEval squares env ≠ ResultRel (evalPlan (df 4)) ∧
    evalRecognizedExpr rawSquares env ≠ ResultRel (evalPlan (df 4)) := by
  refine ⟨fun n => .seqLoopFallback n 7 (fun _ i => i * i), rfl, ?_⟩
  rw [raw_eval]
  decide

theorem replicateInit_counterexample : ∃ df, extractReplicateInitMutant squares = some df ∧
    SourceEval squares env ≠ ResultRel (evalPlan (df 4)) ∧
    evalRecognizedExpr rawSquares env ≠ ResultRel (evalPlan (df 4)) := by
  refine ⟨fun n => .seqLoopFallback n 0 (fun a i => a + (7 + i * i)), rfl, ?_⟩
  rw [raw_eval]
  decide

private def custom := ReduceOp.custom ⟨fun a x => 2 * a + x⟩
private def tasks := Kernel.pair (.map .square) (.pair (.scanl seed .u64Add)
  (.pair (.foldl .range seed custom) (.foldl (.zipWith .index .square .u64Sub) seed .u64Add)))

#guard match Extract.extract tasks with
  | some df => ResultRel (evalPlan (df 3)) == some (.pair (.vector [0,1,4])
      (.pair (.vector [7,7,8,10]) (.pair (.scalar 60) (.scalar 5))))
  | none => false

private def effect := Lean.mkConst ``IO.println
#guard (Extract.extract (.pair squares (.unsupported effect))).isNone
#guard (Extract.extract (.scanl effect .u64Add)).isNone

def original (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + UInt64.ofNat i * UInt64.ofNat i) 7

def shifted (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + (UInt64.ofNat i * UInt64.ofNat i + 3)) 17

def shiftedSeven (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + (UInt64.ofNat i * UInt64.ofNat i + 3)) 7

def subtracted (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a - UInt64.ofNat i * UInt64.ofNat i) 17

def paired (n : UInt64) : List UInt64 × (List UInt64 × UInt64) :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i * UInt64.ofNat i + 3),
   (List.range n.toNat).scanl (fun a i => a - UInt64.ofNat i) 7,
   (List.range n.toNat).foldl (fun a i => a + UInt64.ofNat i) 7)

def traced (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => dbgTrace "effect" fun _ => a + UInt64.ofNat i * UInt64.ofNat i) 7

open Lean in
run_cmd do
  let cases : List (Name × Value) := [(``original, .scalar 21), (``shifted, .scalar 43),
    (``shiftedSeven, .scalar 33), (``subtracted, .scalar 3),
    (``paired, .pair (.vector [3,4,7,12]) (.pair (.vector [7,7,6,4,1]) (.scalar 13)))]
  for (name, expected) in cases do
    let some (.defnInfo src) := (← getEnv).find? name | throwError "missing {name}"
    let some plan := LeanNative.Dataflow.extract src.value 4 | throwError "missed {name}"
    unless ResultRel (evalPlan plan) == some expected &&
        evalRecognizedExpr src.value env == some expected do throwError "wrong result for {name}"
  let some (.defnInfo d) := (← getEnv).find? ``traced | throwError "missing loop"
  unless (LeanNative.Dataflow.extract d.value 4).isNone do throwError "accepted effectful step"
  let some (.inductInfo c) := (← getEnv).find? ``IR.LNIR0.Code | throwError "missing Code"
  unless c.ctors.length == 13 do throwError "LNIR0 constructor drift"

open Sequential in
example : visits (reify (.rangeReduce 3 7 custom)) =
    some [("df_step_0",0), ("df_step_0",1), ("df_step_0",2)] := by decide

/-- Swap the initial index and unit stride, so the loop stalls at one. -/
private def wrongOrder : IR.LNIR0.Code → IR.LNIR0.Code
  | .letLit h w n (.letLit l _ z (.letLit i _ u k)) =>
    .letLit h w n (.letLit l w u (.letLit i w z k))
  | k => k

open Sequential in
example : visits (wrongOrder (reify (.rangeReduce 3 7 custom))) ≠
    some (expected (.rangeReduce 3 7 custom) 0) := by decide

open Sequential in
example : visits (emit (.rangeMap 2 .index) 32 (emit (.rangeReduce 1 7 custom) 16
    (.alloc 0 0 [16,32] [] (.ret 0)))) ≠
    some (expected (.taskPair (.rangeReduce 1 7 custom) (.rangeMap 2 .index)) 0) := by decide

#guard runFused (streamFuse (.mapMap 4 7 .square .square .u64Add)) == some 105
#guard runFused (streamFuse (.zipMap 3 7 .index .square .u64Sub .square .u64Add)) == some 11
#guard runFused (streamFuse (.mapMap 0 7 .index .square custom)) == some 7

/-- info: 'LeanNative.Dataflow.Extract.recognize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.recognize_sound
/-- info: 'LeanNative.Dataflow.Extract.extract_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.extract_sound
/-- info: 'LeanNative.Dataflow.Extract.extractExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.extractExpr_sound
/-- info: 'LeanNative.Dataflow.Sequential.reify_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Sequential.reify_order
/-- info: 'LeanNative.Dataflow.streamFuse_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.streamFuse_sound
/-- info: 'LeanNative.Dataflow.runFused_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.runFused_sound

end LeanNative.Tests.DataflowExtract
