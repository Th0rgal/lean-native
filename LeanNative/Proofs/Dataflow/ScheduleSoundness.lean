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

/-- Arithmetic within one job. There is no worker budget or fork here.
Keep the canonical parentheses even for a nonassociative operation. -/
def canonicalInline {α : Type} (op : α → α → α) (e : α) : Nat → List α → α
  | 0, xs => xs.foldl op e
  | d+1, xs =>
    if xs.length ≤ 1 then xs.foldl op e else
    let k := canonicalSplit xs.length
    op (canonicalInline op e d (xs.take k)) (canonicalInline op e d (xs.drop k))

/-- A UInt64 range takes at most 64 splits along any branch. The worker
budget only determines which subtrees can run concurrently. -/
def canonicalFold {α : Type} (op : α → α → α) (e : α) : Nat → Nat → List α → α
  | 0, _, xs => xs.foldl op e
  | d+1, w, xs =>
    if w = 1 then canonicalInline op e (d+1) xs else
    if xs.length ≤ 1 then xs.foldl op e else
    let k := canonicalSplit xs.length
    let left := canonicalFold op e d (max 1 (w / 2)) (xs.take k)
    let right := canonicalFold op e d (max 1 (w - w / 2)) (xs.drop k)
    op left right

theorem canonicalFoldInline {α : Type} (op : α → α → α) (e : α) (d w : Nat) (xs : List α) :
    canonicalFold op e d w xs = canonicalInline op e d xs := by
  induction d generalizing w xs with
  | zero => rfl
  | succ d ih =>
    rw [canonicalFold]
    split
    · rfl
    · rw [canonicalInline]
      split
      · rfl
      · dsimp only
        rw [ih, ih]

theorem canonicalSound {α : Type} {op : α → α → α} {e : α}
    (law : MonoidLaw op e) (d w : Nat) (xs : List α) :
    canonicalFold op e d w xs = xs.foldl op e := by
  rw [canonicalFoldInline]
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [canonicalInline]
    split
    · rfl
    · dsimp only
      rw [ih, ih, ← foldHom law]
      simp

private def runTree (facts : AlgebraicFacts) (n z : UInt64) (f : ScalarFn1)
    (op : ReduceOp) (w : Nat) : Result :=
  match facts.lookup op with
  | none => .scalar (fusedMapReduce n z f op)
  | some e => .scalar (op.eval z (canonicalFold op.eval e.val 64 w
      ((List.range n.toNat).map (f.eval ∘ UInt64.ofNat))))

private theorem runTreeSound (facts : AlgebraicFacts) (n z : UInt64) (f : ScalarFn1)
    (op : ReduceOp) (w : Nat) :
    runTree facts n z f op w = .scalar (fusedMapReduce n z f op) := by
  unfold runTree
  split
  · rfl
  · rename_i e _
    rw [canonicalSound e.property, ← foldSeed e.property, MapReduceFusionLaw]

def execute (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : Result :=
  match p, s with
  | .fusedMapReduce n z f op, .parChunked w =>
    match facts.lookup op with
    | some e => .scalar (chunked n z f op e.val w)
    | none => evalPlan p
  | .rangeReduce n z op, .treeReduce w => runTree facts n z .index op w
  | .fusedMapReduce n z f op, .treeReduce w => runTree facts n z f op w
  | .rangeMap n f, .simd k | .rangeMap n f, .gpuGrid k =>
    -- Coalesce logical lanes/blocks into contiguous simulator batches.
    -- chunkBounds recurses once per batch, so bound its depth independently of n.
    .vector (mappedChunks n.toNat (max 1 (min maxWorkers ((n.toNat + k - 1) / k)))
      (f.eval ∘ UInt64.ofNat)).flatten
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
  all_goals try exact runTreeSound ..
  all_goals try (rw [execute, mappedCoverage _ _ _ (Nat.le_max_left ..), evalPlan])
  all_goals simp only [checkScheduleLegal, Bool.and_eq_true, decide_eq_true_eq] at h
  · simp only [execute]
    split
    · exact chunkedSound _ _ _ _ _ (Subtype.property _) _ h.1.1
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
