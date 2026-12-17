import LeanNative.Dataflow.Schedule
import LeanNative.Proofs.Dataflow.ProgressiveSoundness
import LeanNative.Semantics.DataflowEval

namespace LeanNative.Dataflow

theorem MapReduceFusionLaw (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) :
    ((List.range n.toNat).map (f.eval ∘ UInt64.ofNat)).foldl op.eval z = fusedMapReduce n z f op :=
  List.foldl_map

theorem indexSafe (n : UInt64) (w : Nat) (hw : 1 ≤ w) (i : Nat)
    (hi : i ∈ (chunkBounds n.toNat w).flatMap rangeChunk) : i < UInt64.size := by
  rw [chunkCoverage _ _ hw, List.mem_range] at hi
  exact Nat.lt_trans hi n.toNat_lt_size

def chunked (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) (e : UInt64) (w : Nat) :=
  let chunks := (chunkBounds n.toNat w).map fun b => (rangeChunk b).map (f.eval ∘ UInt64.ofNat)
  op.eval z ((chunks.map fun xs => xs.foldl op.eval e).foldl op.eval e)

theorem chunkedSound (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) (e : UInt64)
    (law : MonoidLaw op.eval e) (w : Nat) (hw : 1 ≤ w) :
    Result.scalar (chunked n z f op e w) = evalPlan (.fusedMapReduce n z f op) := by
  unfold chunked
  dsimp only
  rw [chunkFold law, ← foldSeed law, evalPlan, ← MapReduceFusionLaw, ← chunkCoverage n.toNat w hw]
  simp [List.flatMap_def, List.map_flatten, Function.comp_def]

def execute (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : Result :=
  match p, s with
  | .fusedMapReduce n z f op, .parChunked w =>
    match facts.lookup op with
    | some e => .scalar (chunked n z f op e.val w)
    | none => evalPlan p
  | .fusedMapReduce n z f op, .treeReduce w =>
    match facts.lookup op with
    | some e => .scalar (treeUserMapReduce ⟨⟨op.eval⟩, e.val, e.property⟩ n.toNat z
        (f.eval ∘ UInt64.ofNat) w)
    | none => evalPlan p
  | .prefixScan n z op, .parChunked w =>
    match facts.lookup op with
    | some e => .vector (twoPhaseScan ⟨⟨op.eval⟩, e.val, e.property⟩
        (mappedChunks n.toNat w UInt64.ofNat) z)
    | none => evalPlan p
  | .taskPair l r, .parTasks a b => .pair (execute l facts a) (execute r facts b)
  | _, _ => evalPlan p

theorem legalSound (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule)
    (h : checkScheduleLegal p facts s = true) : execute p facts s = evalPlan p := by
  induction p generalizing s <;> cases s <;> try rfl
  all_goals simp only [checkScheduleLegal, Bool.and_eq_true, decide_eq_true_eq] at h
  · simp only [execute]
    split
    · exact chunkedSound _ _ _ _ _ (Subtype.property _) _ h.1.1
    · rfl
  · simp only [execute]
    split
    · rw [treeUserSound _ _ _ _ _ h.1.1, evalUserMapReduce, evalPlan, ← MapReduceFusionLaw]
    · rfl
  · simp only [execute]
    split
    · rw [twoPhaseSound, mappedCoverage _ _ _ h.1.1, evalPlan]
    · rfl
  · rename_i l r ihl ihr a b
    rw [execute, ihl a h.1, ihr b h.2, evalPlan]

theorem checkedSound (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) :
    execute p facts (checked p facts s) = evalPlan p := by
  change execute p facts ((if checkScheduleLegal p facts s then some s else none).getD .seq) = _
  by_cases h : checkScheduleLegal p facts s = true
  · rw [ite_eq_left h]
    exact legalSound p facts s h
  · rw [ite_eq_right h]
    cases p <;> rfl

/-- Ordinary source definition used verbatim by the native demonstrator. -/
def sumOfSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i => acc + UInt64.ofNat i * UInt64.ofNat i) 0

theorem sumOfSquaresSound (n : UInt64) (h : HardwareProfile) :
    let p := DataflowPlan.fusedMapReduce n 0 .square .u64Add
    execute p {} (synthesize p h) = .scalar (sumOfSquares n) := by
  intro p
  rw [synthesize, checkedSound]
  rfl

end LeanNative.Dataflow
