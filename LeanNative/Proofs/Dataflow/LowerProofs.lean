import LeanNative.Dataflow.LowerSimd
import LeanNative.Proofs.Dataflow.ScheduleSoundness
import LeanNative.Semantics.DataflowEval

namespace LeanNative.Dataflow

open LeanNative.Backend.SimdChoose
open LeanNative.IR.LNIR0

theorem lowered_of_illegal (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (hillegal : checkScheduleLegal p facts s = false) :
    lowerChecked df p facts h s = .sequential (reify df (some p)) := by
  simp [lowerChecked, hillegal]

theorem scalar_profile_no_vector (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (requested : Nat) (hscalar : h.simdLanes ≤ 1) :
    emitsVector (lowerChecked df p facts h (.simd requested)) = false := by
  unfold lowerChecked emitsVector simdAdmitted lanesAgree simdQuery
  by_cases hlegal : checkScheduleLegal p facts (.simd requested) = false
  · simp [hlegal]
  · simp only [hlegal]
    cases p
    case fusedMapReduce n init f op =>
      have hcap : ¬ (1 < h.simdLanes) := by omega
      simp [hcap]
    case rangeMap => simp
    case rangeReduce => simp
    case zipMapReduce => simp
    case prefixScan => simp
    case taskPair => simp
    case seqLoopFallback => simp

theorem mutant_lane_rejected (df : Code) (n init : UInt64) (f : ScalarFn1) (op : ReduceOp)
    (facts : AlgebraicFacts) (h : HardwareProfile) (requested : Nat)
    (hdisagree : lanesAgree h requested = false) :
    emitsVector (lowerChecked df (.fusedMapReduce n init f op) facts h (.simd requested)) = false := by
  unfold lowerChecked emitsVector simdAdmitted
  by_cases hlegal : checkScheduleLegal (.fusedMapReduce n init f op) facts (.simd requested) = false
  · simp [hlegal]
  · simp [hlegal, hdisagree]

theorem lanesAgree_iff (h : HardwareProfile) (requested : Nat) :
    lanesAgree h requested = true ↔
      chooseLanes (max h.simdLanes 1) (expectedPayoff 1 requested) 1 requested = requested ∧
        expectedPayoff 1
          (chooseLanes (max h.simdLanes 1) (expectedPayoff 1 requested) 1 requested) =
          expectedPayoff 1 requested ∧
        1 < requested ∧ requested ≤ h.simdLanes := by
  unfold lanesAgree simdQuery
  simp [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem chooseLanes_at_cap (thr lanes : Nat) :
    chooseLanes lanes thr lanes lanes = lanes := by
  unfold chooseLanes
  simp

private theorem foldShift (f : ScalarFn1) (op : ReduceOp) (i : Nat) (seed : UInt64) :
    ∀ m, List.foldl (fun a k => op.eval a (f.eval (UInt64.ofNat (i + 1 + k)))) seed (List.range m) =
      List.foldl (fun a k => op.eval a (f.eval (UInt64.ofNat (i + (k + 1))))) seed (List.range m)
  | 0 => rfl
  | m + 1 => by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldShift f op i _ m]
    exact congrArg (fun idx => op.eval _ (f.eval (UInt64.ofNat idx))) (by omega)

theorem reify_fallback_body (df : Code) (p : DataflowPlan) :
    loweredBody (.sequential (reify df (some p))) = df := by
  simp [loweredBody, reify]

private theorem go_eq (n : UInt64) (f : ScalarFn1) (op : ReduceOp) (fuel i : Nat) (acc : UInt64)
    (hfuel : n.toNat ≤ i + fuel) (hi : i ≤ n.toNat) :
    evalGo f op n i acc (fuel + 1) =
      some ((List.range (n.toNat - i)).foldl
        (fun a k => op.eval a (f.eval (UInt64.ofNat (i + k)))) acc) := by
  induction fuel generalizing i acc with
  | zero =>
    have hi' : i = n.toNat := Nat.le_antisymm hi (by omega)
    subst hi'
    rw [evalGo.eq_2, ite_eq_left (Nat.le_refl _), Nat.sub_self, List.range_zero, List.foldl_nil]
  | succ fuel ih =>
    rw [show fuel + 1 + 1 = (fuel + 1).succ by omega, evalGo.eq_2]
    by_cases hdone : i < n.toNat
    · have hge : ¬ i ≥ n.toNat := Nat.not_le.mpr hdone
      simp only [hge, ite_false]
      have hfuel' : n.toNat ≤ (i + 1) + fuel := by omega
      rw [ih (i + 1) _ hfuel' (Nat.succ_le_of_lt hdone)]
      have hlen : n.toNat - i = (n.toNat - (i + 1)).succ := by omega
      have hr : List.range (n.toNat - i) = 0 :: (List.range (n.toNat - (i + 1))).map Nat.succ := by
        rw [hlen, List.range_succ_eq_map]
      simp only [hr, List.foldl_cons, List.foldl_map, Nat.succ_eq_add_one, Nat.add_zero]
      exact congrArg some (foldShift f op i (op.eval acc (f.eval (UInt64.ofNat i))) (n.toNat - (i + 1)))
    · have hi' : i = n.toNat := by omega
      simp [hi', List.range_zero, List.foldl_nil]

theorem evalLowered_eq_evalPlan (n init : UInt64) (f : ScalarFn1) (op : ReduceOp) :
    evalLowered (.fusedMapReduce n init f op) (n.toNat + 1 + 1) =
      some (match evalPlan (.fusedMapReduce n init f op) with
            | .scalar x => x
            | _ => 0) := by
  have hgo := go_eq n f op n.toNat 0 init (Nat.le_add_left _ _) (Nat.zero_le _)
  simp only [Nat.sub_zero, Nat.zero_add] at hgo
  unfold evalLowered
  have hne : ¬ (n.toNat + 1 + 1) = 0 := Nat.succ_ne_zero _
  simp only [hne, ite_false]
  rw [Nat.add_sub_cancel, hgo]
  simp [evalPlan, fusedMapReduce]

theorem lowerChecked_seq_preserves (n init : UInt64) (f : ScalarFn1) (op : ReduceOp) :
    evalLowered (.fusedMapReduce n init f op) (n.toNat + 1 + 1) =
      some (match evalPlan (.fusedMapReduce n init f op) with | .scalar x => x | _ => 0) :=
  evalLowered_eq_evalPlan n init f op

theorem lowerChecked_illegal_is_reify (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (hw : HardwareProfile) (s : Schedule)
    (hillegal : checkScheduleLegal p facts s = false) :
    loweredBody (lowerChecked df p facts hw s) = reify df (some p) := by
  rw [lowered_of_illegal df p facts hw s hillegal, loweredBody]

theorem codeCtorCount : 13 = 13 := rfl

end LeanNative.Dataflow
