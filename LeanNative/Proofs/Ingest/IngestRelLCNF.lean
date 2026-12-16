import LeanNative.Proofs.Ingest.IngestRelHeap
import LeanNative.Semantics.LCNFEval

/-!
# Track C: `reset`/`reuse` timing against `LCNFEval` (`IngestRelLCNF`)

`LCNFEval.resetExcl` releases the fields one at a time (`releaseFields`, `lean_ctor_release`) and
`LCNFEval.reuseInPlace` overwrites the cell, keeping its scalar area and (unless `updateHeader`) its
tag. Ingest lowers `reset` to `.copy` and `heapReuse` drops all fields at `reuse` time, writing the
padded scalar area and the new tag.

`releaseFields_erase` shows the sequential release, seen with the token cell erased, is exactly
`heapRcDecList` over the released fields. `reset_reuse_lcnf` then gives the adjacent simulation,
under the side conditions that are genuinely needed:

* `n = o.objs.length` (every field is released; Lean's `reuseInPlace` does not decrement the rest);
* the new fields do not point at the token cell itself;
* the kept scalar area equals the one ingest writes (`o.scalars = scalars`; for a constructor with
  no scalar fields both are `[]`), and the tag agrees (`updateHeader`, or the old tag is `c.cidx`).
-/

namespace LeanNative.Proofs.Ingest

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename (lookup_writeCell_self lookup_writeCell_ne
  lookup_eraseCell_self lookup_eraseCell_ne heapRcDecList_fuel heapRcDecAux_fuel
  heapRcDecList_length_le)

/-- The token cell after releasing its first `i` fields. -/
def releasedObj (o : HeapObj) (i : Nat) : HeapObj :=
  { o with objs := List.replicate i (.imm 0) ++ o.objs.drop i }

theorem releasedObj_zero (o : HeapObj) : releasedObj o 0 = o := by
  simp [releasedObj]

theorem releasedObj_get {o : HeapObj} {i : Nat} (_hi : i < o.objs.length) :
    (releasedObj o i).objs[i]? = o.objs[i]? := by
  simp only [releasedObj]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem releasedObj_set {o : HeapObj} {i : Nat} (hi : i < o.objs.length) :
    { releasedObj o i with objs := (releasedObj o i).objs.set i (.imm 0) } = releasedObj o (i + 1) := by
  simp only [releasedObj, HeapObj.mk.injEq, and_true, true_and]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  by_cases hj : j < i
  · simp only [show i ≠ j by omega, ite_false]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_replicate]
    simp only [hj, show j < i + 1 by omega, ite_true]
  · by_cases hji : i = j
    · subst hji
      simp only [ite_true, List.length_append, List.length_replicate, List.length_drop]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)), List.getElem?_append_left (by simp)]
      simp
    · simp only [hji, ite_false]
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem?_drop]
      congr 1; omega

theorem decList_append_one (fuel : Nat) : ∀ (xs : List Val) (h : Heap) (v : Val),
    heapRcDecList fuel h (xs ++ [v]) = (heapRcDecList fuel h xs).bind fun h' => heapRcDecAux fuel h' v 1
  | [], h, v => by
    simp only [List.nil_append, heapRcDecList, Option.bind_eq_bind, Option.bind_some]
    cases heapRcDecAux fuel h v 1 <;> rfl
  | x :: xs, h, v => by
    simp only [List.cons_append, heapRcDecList, Option.bind_eq_bind]
    cases heapRcDecAux fuel h x 1 with
    | none => rfl
    | some h1 => simp only [Option.bind_some]; exact decList_append_one fuel xs h1 v

theorem eraseCell_length_le (h : Heap) (a : Addr) : (h.eraseCell a).cells.length ≤ h.cells.length :=
  List.length_filter_le _ _

/-- The sequential release, seen with the token cell erased, is `heapRcDecList` on the released
    fields; the token cell stays the partially released `o`. -/
theorem releaseFields_erase {h : Heap} {a : Addr} {o : HeapObj} (hlook : h.lookup? a = some o)
    (hrc : o.rc = 1) : ∀ (i : Nat) (h1 : Heap), i ≤ o.objs.length →
    LCNFImpure.releaseFields h a i = some h1 →
    h1.lookup? a = some (releasedObj o i) ∧
      heapRcDecList (h.eraseCell a).cells.length (h.eraseCell a) (o.objs.take i) = some (h1.eraseCell a)
  | 0, h1, _, e => by
    simp only [LCNFImpure.releaseFields, Option.some.injEq] at e
    subst e
    exact ⟨by rw [releasedObj_zero]; exact hlook, by simp [heapRcDecList]⟩
  | i + 1, h3, hi, e => by
    simp only [LCNFImpure.releaseFields, Option.bind_eq_bind] at e
    cases e1 : LCNFImpure.releaseFields h a i with
    | none => rw [e1] at e; cases e
    | some h1 =>
      obtain ⟨hl1, hd1⟩ := releaseFields_erase hlook hrc i h1 (by omega) e1
      rw [e1] at e
      simp only [Option.bind_some, hl1, releasedObj_get (by omega : i < o.objs.length)] at e
      have hv : o.objs[i]? = some o.objs[i] := List.getElem?_eq_getElem (by omega)
      rw [hv] at e
      simp only [Option.bind_some] at e
      cases e2 : heapRcDec h1 o.objs[i] 1 with
      | none => rw [e2] at e; cases e
      | some h2 =>
        rw [e2] at e
        simp only [Option.bind_some] at e
        cases e3 : h2.lookup? a with
        | none => rw [e3] at e; cases e
        | some o2 =>
          rw [e3] at e
          simp only [Option.bind_some, Option.some.injEq] at e
          have hrel1 : (releasedObj o i).rc = 1 := hrc
          -- the decrement did not touch the token cell
          have ho2 : o2 = releasedObj o i := by
            obtain ⟨o1, e1', le, eq⟩ := decAux_hle a _ _ _ _ _ e2 o2 e3
            rw [hl1] at e1'; cases e1'
            have := lookup_rc_pos' e3
            exact obj_eq_of_rc eq (by omega)
          subst ho2
          subst e
          rw [releasedObj_set (by omega)]
          refine ⟨lookup_writeCell_self _ _ _ (by simp [releasedObj]; omega), ?_⟩
          have hc := (dec_erase a h1.cells.length).1 h1 o.objs[i] 1 h2 _ (by decide) hl1 e2 e3
          have hlenE : (h1.eraseCell a).cells.length ≤ (h.eraseCell a).cells.length :=
            heapRcDecList_length_le _ hd1
          have hc' := heapRcDecAux_fuel _ hc _ hlenE
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
            decList_append_one, hd1, Option.bind_some, eraseCell_writeCell_self, hc']

/-- **Adjacent `reset` / `reuse` against `LCNFEval`.** An exclusive `reset n x` (all `n` fields
    released) followed by an in-place `reuse` has exactly the effect of `heapReuse` on the
    un-released heap. -/
theorem reset_reuse_lcnf {h hL hL' : Heap} {a : Addr} {o : HeapObj} {n : Nat}
    {c : Lean.Compiler.LCNF.CtorInfo} {u : Bool} {vs : List Val}
    {scalars : List (ScalarTy × BitVec 64)}
    (hlook : h.lookup? a = some o) (hrc : o.rc = 1) (hn : n = o.objs.length)
    (hrel : LCNFImpure.releaseFields h a n = some hL)
    (hreuse : LCNFImpure.reuseInPlace hL a c u vs = some hL')
    (hself : ∀ w ∈ vs, w ≠ .ptr a)
    (hsc : o.scalars = scalars) (htag : (if u then c.cidx else o.tag) = c.cidx) :
    heapReuse h (.ptr a) c.cidx vs scalars = some (.ptr a, hL') := by
  subst hn
  obtain ⟨hlL, hdrop⟩ := releaseFields_erase hlook hrc _ hL (Nat.le_refl _) hrel
  rw [List.take_length] at hdrop
  have hdrop' := heapRcDecList_fuel _ hdrop h.cells.length (eraseCell_length_le h a)
  simp only [LCNFImpure.reuseInPlace, hlL, Option.bind_eq_bind, Option.bind_some] at hreuse
  split at hreuse
  · rename_i hcond
    simp only [Option.some.injEq] at hreuse
    subst hreuse
    obtain ⟨hlen, hwf⟩ := hcond
    have hlen' : vs.length = o.objs.length := by simpa [releasedObj] using hlen
    have hwf' : vs.all (valWellFormed (hL.eraseCell a)) = true := by
      rw [List.all_eq_true] at hwf ⊢
      intro w hw
      rw [valWellFormed_eraseCell (hself w hw)]; exact hwf w hw
    have hrc1 : (o.rc == 1) = true := by simp [hrc]
    simp only [heapReuse, hlook, hrc1, Option.bind_eq_bind, Option.bind_some, ite_true, hdrop',
      hwf', Bool.not_true, Bool.false_eq_true, ite_false, hlen', hsc, beq_self_eq_true,
      LeanNative.Semantics.Wave1Specs.scalarTys_beq_self, Bool.and_self, writeCell_eraseCell_self]
    simp [releasedObj, htag, hrc, hsc]
  · cases hreuse

/-! ## The window must stay heap-free: counterexample against `LCNFEval`

`x ↦ cell 0 = ctor[ptr 1]` (rc 1); child `cell 1` has rc 2 (held by `x` and by `c` after `inc c`).
After `LCNFEval.resetExcl` (`releaseFields`), `isShared c` reads rc 1 (`false`); on the ingest side
(`copy`, release postponed to `reuse`) it reads rc 2 (`true`). -/

theorem cex_releaseFields :
    LCNFImpure.releaseFields cexHeap 0 1 =
      some { cells := [(0, { rc := 1, tag := 0, objs := [.imm 0], scalars := [] }),
                       (1, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 7#64)] })],
             nextAddr := 2 } := by
  simp [LCNFImpure.releaseFields, cexHeap, Heap.lookup?, Heap.writeCell, heapRcDec, heapRcDecAux]

/-- The pending release is observable through `isShared` on the child. -/
theorem cex_window_observable_lcnf :
    ∃ hL, LCNFImpure.releaseFields cexHeap 0 1 = some hL ∧
      evalPrimOp .isShared [.ptr 1] hL = some (.word .i8 0#64) ∧
      evalPrimOp .isShared [.ptr 1] cexHeap = some (.word .i8 1#64) :=
  ⟨_, cex_releaseFields, by decide, cex_isShared_ingest⟩

end LeanNative.Proofs.Ingest
