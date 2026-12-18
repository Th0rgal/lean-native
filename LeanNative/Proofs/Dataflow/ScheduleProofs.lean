import LeanNative.Dataflow.ScheduleWitness
import LeanNative.Proofs.Dataflow.ScheduleSoundness

namespace LeanNative.Dataflow

variable {α : Type} {op : α → α → α}

/-- Equality even for a nonassociative op, hence independent of any law
that could mask a change of parentheses. -/
theorem canonicalWorkers (d w v : Nat) (xs : List α) (z : α) :
    canonicalFold op z d w xs = canonicalFold op z d v xs := by
  induction d generalizing w v xs with
  | zero => rfl
  | succ d ih =>
    rw [canonicalFold, canonicalFold]
    split
    · rfl
    · dsimp only
      congr 1 <;> apply ih

theorem forkFloor (h : HardwareProfile) : 30000 ≤ tauForkNs h := Nat.le_max_left ..

theorem rejectedSchedule (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule)
    (bad : checkScheduleLegal p facts s = false) : checked p facts s = .seq := by
  change ((if checkScheduleLegal p facts s then some s else none).getD .seq) = _
  rw [bad]
  rfl

theorem fallbackText (p : DataflowPlan) (h : HardwareProfile) (original : String)
    (emit : Schedule → Option String) (hs : synthesize p h = .seq) :
    scheduleText p h original emit = original := by simp [scheduleText, hs]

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

end LeanNative.Dataflow
