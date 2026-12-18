import LeanNative.Dataflow.ScheduleWitness
import LeanNative.Proofs.Dataflow.ScheduleSoundness

namespace LeanNative.Dataflow

variable {α : Type} {op : α → α → α}

/-- Equality even for a nonassociative op, hence independent of any law
that could mask a change of parentheses. -/
theorem canonicalWorkers (d w v : Nat) (xs : List α) (z : α) :
    canonicalFold op z d w xs = canonicalFold op z d v xs := by
  rw [canonicalFoldInline, canonicalFoldInline]

theorem forkFloor (h : HardwareProfile) : 30000 ≤ tauForkNs h := Nat.le_max_left ..

theorem rejectedSchedule (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule)
    (bad : checkScheduleLegal p facts s = false) : checked p facts s = .seq := by
  change ((if checkScheduleLegal p facts s then some s else none).getD .seq) = _
  rw [bad]
  rfl

@[simp] theorem emitScheduledSeq (original : α) (emit : Schedule → Option α) :
    emitScheduled .seq original emit = original := rfl

theorem fallbackText (p : DataflowPlan) (h : HardwareProfile) (original : String)
    (emit : Schedule → Option String) (hs : synthesize p h = .seq) :
    scheduleText p h original emit = original := by simp [scheduleText, hs]

section
variable (df : IR.LNIR0.Code) (original : String) (n z : UInt64) (f : ScalarFn1) (op : ReduceOp)
  (facts : AlgebraicFacts) (h : HardwareProfile) (reads : List (Nat × Nat)) (s : SplitWitness)
  (emit : Lowered → Option String)

theorem rejectedChunksPreserve
    (refused : checkedChunks n z f op facts h reads s = .seq) :
    lowerCheckedChunks df original n z f op facts h reads s emit = (.sequential df, original) := by
  simp [lowerCheckedChunks, refused]

theorem unprofitableChunksPreserve (cost : forkChunks h n.toNat s.workers = false) :
    lowerCheckedChunks df original n z f op facts h reads s emit = (.sequential df, original) := by
  apply rejectedChunksPreserve
  simp [checkedChunks, cost, Transform.CertifiedGate.withAdmission]

theorem unsupportedChunksPreserve (body : IR.LNIR0.Code)
    (unsupported : lowerChecked df (.fusedMapReduce n z f op) facts h
      (checkedChunks n z f op facts h reads s) = .sequential body) :
    lowerCheckedChunks df original n z f op facts h reads s emit = (.sequential df, original) := by
  unfold lowerCheckedChunks emitScheduled
  split
  · rfl
  · simp [unsupported]

theorem admittedChunksEmit (w : Nat) (body : IR.LNIR0.Code) (seed : UInt64)
    (ds : List ChunkDesc) (text : String)
    (admitted : checkedChunks n z f op facts h reads s = .parChunked w)
    (lowered : lowerChecked df (.fusedMapReduce n z f op) facts h (.parChunked w) =
      .multicore body seed ds)
    (emitted : emit (.multicore body seed ds) = some text) :
    lowerCheckedChunks df original n z f op facts h reads s emit =
      (.multicore body seed ds, text) := by
  simp [lowerCheckedChunks, admitted, emitScheduled, lowered, emitted]

theorem failedChunkEmissionPreserves
    (failed : emit (lowerChecked df (.fusedMapReduce n z f op) facts h
      (checkedChunks n z f op facts h reads s)) = none) :
    lowerCheckedChunks df original n z f op facts h reads s emit = (.sequential df, original) := by
  unfold lowerCheckedChunks emitScheduled
  split
  · rfl
  · dsimp only
    split <;> simp [failed]

end

private theorem slotSound (law : IsAssociative op) (z : α) (xs : List α) :
    combineSlot op z xs = xs.foldl op z := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [combineSlot, List.foldl_cons]
    induction xs generalizing x with
    | nil => rfl
    | cons a xs ih => rw [List.foldl_cons, List.foldl_cons, ih, law z x a]

theorem slotsSound (law : IsAssociative op) (xs : List (List α)) (z : α) :
    xs.foldl (combineSlot op) z = xs.flatten.foldl op z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, slotSound law, ih, List.flatten_cons, List.foldl_append]

theorem checkedSplitSound (op : α → α → α) (laws : Option (SplitLaws op)) (n : Nat)
    (reads : List (Nat × Nat)) (s : SplitWitness) (f : Nat → α) (z : α) :
    checkedSplit op laws n reads s f z = ((List.range n).map f).foldl op z := by
  unfold checkedSplit
  split
  · rename_i h
    cases laws with
    | none => simp [checkSplit] at h
    | some law =>
      simp only [checkSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [slotsSound law.assoc, h.1.2, ← chunkCoverage n s.workers h.1.1.1.1]
      simp [List.flatMap_def, List.map_flatten, Function.comp_def]
  · rfl

theorem checkedChunksSound (n z : UInt64) (f : ScalarFn1) (op : ReduceOp)
    (facts : AlgebraicFacts) (h : HardwareProfile) (reads : List (Nat × Nat)) (s : SplitWitness) :
    execute (.fusedMapReduce n z f op) facts (checkedChunks n z f op facts h reads s) =
      evalPlan (.fusedMapReduce n z f op) := by
  unfold checkedChunks Transform.CertifiedGate.withAdmission
  dsimp only
  split
  · exact checkedSound ..
  · rfl

theorem crossElementsIff (h : HardwareProfile) (cost : 0 < h.elemCostNs) (q : Nat) :
    crossElements h ≤ q ↔ tauForkNs h ≤ q * h.elemCostNs := by
  unfold crossElements
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul cost, Nat.succ_mul]
  omega

theorem admittedQuantum (h : HardwareProfile) (w lo hi q : Nat) (bound : lo ≤ q)
    (ok : (forkPolicy h w lo hi).allows h q = true) : 30000 ≤ q * h.elemCostNs := by
  unfold forkPolicy at ok
  split at ok
  · contradiction
  · rename_i valid
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at valid
    apply Nat.le_trans (forkFloor h)
    apply (crossElementsIff h (by omega) q).mp
    split at ok
    · omega
    · exact of_decide_eq_true ok

theorem canonicalSplitBounds (n : Nat) (hn : 2 ≤ n) :
    canonicalSplit n < n ∧ n ≤ 2 * canonicalSplit n := by
  have lower := Nat.log2_self_le (n := n - 1) (by omega)
  have upper := Nat.lt_log2_self (n := n - 1)
  rw [Nat.pow_succ] at upper
  unfold canonicalSplit
  omega

/-- At one worker the evaluator switches directly to arithmetic recursion. -/
theorem canonicalOne (op : α → α → α) (z : α) (d : Nat) (xs : List α) :
    canonicalFold op z d 1 xs = canonicalInline op z d xs := by
  cases d <;> rfl

/-- On the actual input lists, each parallel node unfolds to the two
recursive calls below. The bound applies to each entire inline job,
not to the arithmetic leaves evaluated within it. -/
def treeJobsBounded (op : α → α → α) (z : α) (q : Nat) :
    Nat → Nat → List α → Prop
  | 0, w, xs => w = 1 ∧ q ≤ xs.length ∧ treeLargest 0 w xs.length = xs.length ∧
      canonicalFold op z 0 w xs = canonicalInline op z 0 xs
  | d+1, w, xs =>
    if w = 1 then
      q ≤ xs.length ∧ treeLargest (d+1) w xs.length = xs.length ∧
        canonicalFold op z (d+1) w xs = canonicalInline op z (d+1) xs
    else
    let k := canonicalSplit xs.length
    let l := max 1 (w / 2)
    let r := max 1 (w - w / 2)
    canonicalFold op z (d+1) w xs =
      op (canonicalFold op z d l (xs.take k)) (canonicalFold op z d r (xs.drop k)) ∧
    treeLargest (d+1) w xs.length =
      max (treeLargest d l (xs.take k).length) (treeLargest d r (xs.drop k).length) ∧
    treeJobsBounded op z q d l (xs.take k) ∧ treeJobsBounded op z q d r (xs.drop k)

theorem treeQuantumBound (op : α → α → α) (z : α) (q d w : Nat) (xs : List α)
    (pos : 0 < q) (bound : q ≤ treeQuantum d w xs.length) :
    treeJobsBounded op z q d w xs := by
  induction d generalizing w xs with
  | zero =>
    simp only [treeQuantum] at bound
    rw [treeJobsBounded]
    split at bound
    · exact ⟨by assumption, bound, rfl, rfl⟩
    · omega
  | succ d ih =>
    rw [treeQuantum] at bound
    rw [treeJobsBounded]
    split
    · rename_i hw
      subst w
      exact ⟨by simpa using bound, rfl, canonicalOne ..⟩
    · rename_i hw
      rw [ite_eq_right hw] at bound
      split at bound
      · omega
      · rename_i valid
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at valid
        have hk := (canonicalSplitBounds xs.length (by omega)).1
        dsimp only at bound ⊢
        obtain ⟨hl, hr⟩ := Nat.le_min.mp bound
        refine ⟨?_, ?_, ih _ _ ?_, ih _ _ ?_⟩
        · rw [canonicalFold, ite_eq_right hw, ite_eq_right (by omega)]
        · rw [treeLargest, ite_eq_right (by simp [valid.1, valid.2]), List.length_take,
            Nat.min_eq_left (Nat.le_of_lt hk), List.length_drop,
            Nat.max_eq_right (by omega : 1 ≤ w / 2), Nat.max_eq_right (by omega : 1 ≤ w - w / 2)]
        · rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), Nat.max_eq_right (by omega)]
          exact hl
        · rw [List.length_drop, Nat.max_eq_right (by omega)]
          exact hr

theorem forkTreeBound (h : HardwareProfile) (w : Nat) (op : α → α → α) (z : α)
    (xs : List α) (ok : forkTree h xs.length w = true) :
    30000 ≤ treeQuantum 64 w xs.length * h.elemCostNs ∧
    treeJobsBounded op z (treeQuantum 64 w xs.length) 64 w xs := by
  simp only [forkTree, Bool.and_eq_true] at ok
  have floor := admittedQuantum h w _ _ _ (Nat.le_refl _) ok.1
  refine ⟨floor, treeQuantumBound op z _ _ _ xs ?_ (Nat.le_refl _)⟩
  exact Nat.pos_of_mul_pos_right (by omega : 0 < treeQuantum 64 w xs.length * h.elemCostNs)

theorem forkTreeStrict (h : HardwareProfile) (n w : Nat) (ok : forkTree h n w = true) :
    treeLargest 64 w n * h.elemCostNs + (w - 1) * h.spawnOverheadNs < n * h.elemCostNs := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2

theorem forkChunksStrict (h : HardwareProfile) (n w : Nat) (ok : forkChunks h n w = true) :
    ((n + w - 1) / w) * h.elemCostNs + (w - 1) * h.spawnOverheadNs < n * h.elemCostNs := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2

theorem forkScanFloor (h : HardwareProfile) (n w : Nat) (ok : forkScan h n w = true) :
    30000 ≤ n / w * h.elemCostNs := by
  simp only [forkScan, Bool.and_eq_true] at ok
  exact admittedQuantum h w 0 n _ (Nat.zero_le _) ok.1.1

theorem forkScanStrict (h : HardwareProfile) (n w : Nat) (ok : forkScan h n w = true) :
    2 * (((n + w - 1) / w) * h.elemCostNs + (w - 1) * h.spawnOverheadNs) +
      w * h.elemCostNs < n * h.elemCostNs := by
  simp only [forkScan, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

end LeanNative.Dataflow
