import LeanNative.Semantics.HeapAndPrim

/-!
# Track B (object lowering): `rcInc x n` as `n` unit increments

`LLVMLower` lowers `rcInc x n` on an object to `n` copies of `call lean_native_rt_inc(x)`, while
`OmniEval` performs one `heapRcInc h v n`. A per-call shim hypothesis (`ShimOwn`, Spec Brief #149)
speaks about one increment, so the simulation needs `heapRcInc` to split into unit steps.
-/

namespace LeanNative.Proofs.Lowering.RcSplit

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

theorem writeCell_writeCell (h : Heap) (a : Addr) (o1 o2 : HeapObj) :
    (h.writeCell a o1).writeCell a o2 = h.writeCell a o2 := by
  simp [Heap.writeCell, List.filter_filter, List.filter_cons]

theorem lookup_writeCell (h : Heap) (a : Addr) (o : HeapObj) (ho : 1 ≤ o.rc) :
    (h.writeCell a o).lookup? a = some o := by
  simp [Heap.lookup?, Heap.writeCell, List.find?_cons, ho]

/-- One `heapRcInc` by `n + 1` is a unit increment followed by an increment by `n`. -/
theorem heapRcInc_succ (h : Heap) (v : Val) (n : Nat) :
    heapRcInc h v (n + 1) = (heapRcInc h v 1).bind (fun h1 => heapRcInc h1 v n) := by
  cases v with
  | ptr a =>
    cases hl : h.lookup? a with
    | none => simp [heapRcInc, hl]
    | some o =>
      have hw := lookup_writeCell h a { o with rc := o.rc + 1 } (by simp)
      cases n with
      | zero => simp [heapRcInc, hl, valWellFormed, Heap.isLive, hw]
      | succ n =>
        simp [heapRcInc, hl, hw, writeCell_writeCell]
        congr 2
        omega
  | word w b => cases n <;> simp [heapRcInc, valWellFormed]
  | imm k => cases n <;> simp [heapRcInc, valWellFormed]
  | unit => cases n <;> simp [heapRcInc, valWellFormed]

/-- `k` unit increments of `v`, the heap effect of `k` lowered `lean_native_rt_inc` calls. -/
def incSteps (v : Val) : Nat → Heap → Option Heap
  | 0, h => some h
  | k + 1, h => (heapRcInc h v 1).bind (incSteps v k)

/-- For `n ≥ 1`, `OmniEval`'s single `heapRcInc h v n` equals `n` unit increments. -/
theorem heapRcInc_eq_incSteps (v : Val) (n : Nat) (h : Heap) :
    heapRcInc h v (n + 1) = incSteps v (n + 1) h := by
  induction n generalizing h with
  | zero =>
    simp only [incSteps]
    cases heapRcInc h v 1 <;> rfl
  | succ n ih =>
    rw [heapRcInc_succ]
    simp only [incSteps] at ih ⊢
    cases heapRcInc h v 1 with
    | none => rfl
    | some h1 => simp only [Option.bind_some]; exact ih h1

end LeanNative.Proofs.Lowering.RcSplit
