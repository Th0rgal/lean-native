import LeanNative.Transform.PerceusReuse
import LeanNative.Semantics.Equiv

/-!
# Perceus RC peepholes (`LeanNative.Proofs.Passes.PerceusRC`)

The two reference-count rewrites of `LeanNative.Transform.PerceusReuse.perceusCode` that need no heap
isomorphism, proved for every continuation `k` and every postcondition:

* zero-count elision `rcInc x 0 k → k` and `rcDec x 0 k → k`
  (`OmniEval.rcInc_zero_elim`, `OmniEval.rcDec_zero_elim`);
* adjacent merging `rcInc x n (rcInc x m k) → rcInc x (n + m) k` (`OmniEval.rcInc_merge`),
  which yields exactly the same heap because writing one cell twice is writing it once
  (`writeCell_writeCell`).

The `RefinesOn` corollaries hold for any admission predicate. The borrow-cancel and
`rcDec`+`alloc` reuse fusion rules are not covered: they preserve the heap only up to a
permutation of cells or a renaming of addresses, so they need a heap-isomorphism relation.
-/

namespace LeanNative.Proofs.Passes.PerceusRC

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

theorem writeCell_writeCell (h : Heap) (a : Addr) (o1 o2 : HeapObj) :
    (h.writeCell a o1).writeCell a o2 = h.writeCell a o2 := by
  simp only [Heap.writeCell, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
    List.filter_filter, Bool.and_self]

theorem lookup_writeCell_self (h : Heap) (a : Addr) (o : HeapObj) (ho : 1 ≤ o.rc) :
    (h.writeCell a o).lookup? a = some o := by
  simp [Heap.writeCell, Heap.lookup?, ho]

theorem heapRcInc_zero {h h' : Heap} {v : Val} (hI : heapRcInc h v 0 = some h') : h' = h := by
  simp only [heapRcInc, beq_self_eq_true, ite_true] at hI
  split at hI <;> simp_all

theorem heapRcDec_zero {h h' : Heap} {v : Val} (hD : heapRcDec h v 0 = some h') : h' = h := by
  simp only [heapRcDec, heapRcDecAux] at hD
  split at hD <;> simp_all

/-- Two consecutive increments of the same value are one increment by the sum. -/
theorem heapRcInc_add {h h1 h2 : Heap} {v : Val} {n m : Nat}
    (h1E : heapRcInc h v n = some h1) (h2E : heapRcInc h1 v m = some h2) :
    heapRcInc h v (n + m) = some h2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [heapRcInc_zero h2E, Nat.add_zero]; exact h1E
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [heapRcInc_zero h1E] at h2E; rw [Nat.zero_add]; exact h2E
  have hm0 : (m == 0) = false := by simp; omega
  have hn0 : (n == 0) = false := by simp; omega
  have hnm0 : (n + m == 0) = false := by simp; omega
  simp only [heapRcInc, hn0, hm0, hnm0, Bool.false_eq_true, ite_false] at h1E h2E ⊢
  cases v with
  | ptr a =>
    simp only at h1E h2E ⊢
    rcases ho : h.lookup? a with _ | o
    · rw [ho] at h1E; cases h1E
    · rw [ho] at h1E; cases h1E
      rw [lookup_writeCell_self _ _ _ (by simp only; omega)] at h2E
      cases h2E
      rw [writeCell_writeCell, Nat.add_assoc]
  | _ => simp_all

/-! ## Evaluation-level rules (every postcondition, every environment) -/

theorem OmniEval.rcInc_zero_elim {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {x : VarId} {k : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval prog env jps h (.rcInc x 0 k) Q) : OmniEval prog env jps h k Q := by
  cases hE with
  | rcInc _ hI hk => rwa [heapRcInc_zero hI] at hk

theorem OmniEval.rcDec_zero_elim {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {x : VarId} {k : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval prog env jps h (.rcDec x 0 k) Q) : OmniEval prog env jps h k Q := by
  cases hE with
  | rcDec _ hD hk => rwa [heapRcDec_zero hD] at hk

theorem OmniEval.rcInc_merge {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {x : VarId} {n m : Nat} {k : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval prog env jps h (.rcInc x n (.rcInc x m k)) Q) :
    OmniEval prog env jps h (.rcInc x (n + m) k) Q := by
  cases hE with
  | rcInc hx hI hk =>
    cases hk with
    | rcInc hx' hI' hk' =>
      rw [hx] at hx'; cases hx'
      exact .rcInc hx (heapRcInc_add hI hI') hk'

/-! ## Refinement corollaries -/

theorem rcInc_zero_refinesOn (prog : ProgEnv) (Adm : List Addr → VarEnv → Heap → Prop)
    (x : VarId) (k : Code) : RefinesOn prog prog Adm (.rcInc x 0 k) k :=
  fun _ _ _ _ _ _ hE => OmniEval.rcInc_zero_elim hE

theorem rcDec_zero_refinesOn (prog : ProgEnv) (Adm : List Addr → VarEnv → Heap → Prop)
    (x : VarId) (k : Code) : RefinesOn prog prog Adm (.rcDec x 0 k) k :=
  fun _ _ _ _ _ _ hE => OmniEval.rcDec_zero_elim hE

theorem rcInc_merge_refinesOn (prog : ProgEnv) (Adm : List Addr → VarEnv → Heap → Prop)
    (x : VarId) (n m : Nat) (k : Code) :
    RefinesOn prog prog Adm (.rcInc x n (.rcInc x m k)) (.rcInc x (n + m) k) :=
  fun _ _ _ _ _ _ hE => OmniEval.rcInc_merge hE

/-! ## The pass really performs these rewrites -/

theorem perceus_elides_rcInc_zero :
    LeanNative.Transform.PerceusReuse.perceusCode [] (.rcInc 0 0 (.ret 0)) = .ret 0 := rfl

theorem perceus_elides_rcDec_zero :
    LeanNative.Transform.PerceusReuse.perceusCode [] (.rcDec 0 0 (.ret 0)) = .ret 0 := rfl

theorem perceus_merges_rcInc :
    LeanNative.Transform.PerceusReuse.perceusCode [] (.rcInc 0 1 (.rcInc 0 2 (.ret 0))) = .rcInc 0 3 (.ret 0) := rfl

end LeanNative.Proofs.Passes.PerceusRC
