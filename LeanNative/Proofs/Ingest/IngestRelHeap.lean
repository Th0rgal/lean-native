import LeanNative.Proofs.Passes.HeapRcFuel
import LeanNative.Semantics.Wave1Specs

/-!
# Track C: `reset` timing between impure LCNF and its `LNIR0` image (`IngestRelHeap`)

Lean's `EmitC.emitReset` releases the object fields of an exclusive cell at `reset` time
(`lean_ctor_release`: `lean_dec` each field, then store `lean_box(0)`) and keeps the cell for the
in-place `reuse`. Ingest lowers `reset` to `.copy` and lets `heapReuse` drop the fields at `reuse`
time. This file states the Lean-side heap effects (`lcnfResetHeap`, `lcnfReuseHeap`), the
pending-release relation `HeapRel`, and proves that a `reset` followed by its `reuse` (nothing in
between) has exactly the effect of `heapReuse` on the un-released heap (`reset_reuse_sim`).

The key lemma is `decList_eraseCell`: a recursive release that leaves the cell `a` untouched
commutes with erasing `a`. `lcnfResetHeap`/`lcnfReuseHeap` here are a whole-cell model of
`EmitC`; the statement against the actual `LCNFEval` rules (`releaseFields`, `reuseInPlace`) is
`IngestRelLCNF.reset_reuse_lcnf`, which reuses these lemmas.
-/

namespace LeanNative.Proofs.Ingest

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename (lookup_writeCell_self lookup_writeCell_ne
  lookup_eraseCell_self lookup_eraseCell_ne heapRcDecList_fuel eraseCell_length_lt)

/-! ## Lean-side `reset` / `reuse` heap effects (`EmitC.emitReset` / `emitReuse`) -/

/-- `lean_ctor_release` on every object field of the exclusive cell `a`: decrement each field
    and overwrite it with `lean_box(0)`. The cell itself stays allocated with `rc = 1`. -/
def release (h : Heap) (a : Addr) : Option Heap := do
  let o ← h.lookup? a
  if o.rc == 1 then
    heapRcDecList h.cells.length (h.writeCell a { o with objs := o.objs.map fun _ => .imm 0 }) o.objs
  else none

/-- `reset x`: exclusive cell, release its fields and keep it as the token; otherwise
    `lean_dec_ref x` and the token is `lean_box(0)`. -/
def lcnfResetHeap (h : Heap) (x : Val) : Option (Val × Heap) :=
  match x with
  | .ptr a => do
    let o ← h.lookup? a
    if o.rc == 1 then
      let h1 ← release h a
      some (.ptr a, h1)
    else
      let h1 ← heapRcDec h (.ptr a) 1
      some (.imm 0, h1)
  | .imm _ => some (.imm 0, h)
  | _ => none

/-- `reuse tok c args`: a scalar token allocates, a pointer token is rewritten in place. -/
def lcnfReuseHeap (h : Heap) (tok : Val) (tag : Nat) (objs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option (Val × Heap) :=
  match tok with
  | .imm _ => heapAlloc h tag objs scalars
  | .ptr a => do
    let o ← h.lookup? a
    if objs.all (valWellFormed h) then
      some (.ptr a, h.writeCell a { o with tag := tag, objs := objs, scalars := scalars })
    else none
  | _ => none

/-- Pending releases: `hL` (Lean) is `hN` (ingest) with the fields of every live reset token in
    `P` released, in order. -/
def releaseAll : List Addr → Heap → Option Heap
  | [], h => some h
  | a :: P, h => (release h a).bind (releaseAll P)

/-- `HeapRel P hL hN`: the Lean heap is the ingest heap after the pending releases `P`. -/
def HeapRel (P : List Addr) (hL hN : Heap) : Prop := releaseAll P hN = some hL

theorem heapRel_nil {hL hN : Heap} : HeapRel [] hL hN ↔ hL = hN := by
  simp [HeapRel, releaseAll, eq_comm]

/-! ## Cell algebra -/

theorem eraseCell_writeCell_self (h : Heap) (a : Addr) (o : HeapObj) :
    (h.writeCell a o).eraseCell a = h.eraseCell a := by
  simp only [Heap.eraseCell, Heap.writeCell, List.filter_cons, bne_self_eq_false,
    Bool.false_eq_true, ite_false, List.filter_filter, Bool.and_self]

theorem eraseCell_writeCell_ne (h : Heap) {a b : Addr} (o : HeapObj) (hb : b ≠ a) :
    (h.writeCell b o).eraseCell a = (h.eraseCell a).writeCell b o := by
  have : (b != a) = true := by simpa using hb
  simp only [Heap.eraseCell, Heap.writeCell, List.filter_cons, this, ite_true,
    List.filter_filter, Bool.and_comm]

theorem eraseCell_comm (h : Heap) (a b : Addr) :
    (h.eraseCell b).eraseCell a = (h.eraseCell a).eraseCell b := by
  simp only [Heap.eraseCell, List.filter_filter, Bool.and_comm]

theorem writeCell_eraseCell_self (h : Heap) (a : Addr) (o : HeapObj) :
    (h.eraseCell a).writeCell a o = h.writeCell a o := by
  simp only [Heap.eraseCell, Heap.writeCell, List.filter_filter, Bool.and_self]

theorem lookup_rc_pos' {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) :
    1 ≤ o.rc := by
  unfold Heap.lookup? at hl
  split at hl
  · split at hl
    · cases hl; assumption
    · cases hl
  · cases hl

theorem valWellFormed_eraseCell {h : Heap} {a : Addr} {v : Val} (hv : v ≠ .ptr a) :
    valWellFormed (h.eraseCell a) v = valWellFormed h v := by
  cases v with
  | ptr b =>
    have hb : a ≠ b := fun e => hv (e ▸ rfl)
    simp only [valWellFormed, Heap.isLive, lookup_eraseCell_ne h hb]
  | _ => rfl

/-! ## Release monotonicity: a decrement never grows a cell nor revives one -/

/-- `HLe a h2 h`: cell `a` in `h2` is cell `a` of `h` with a smaller or equal count and the same
    contents. -/
def HLe (a : Addr) (h2 h : Heap) : Prop :=
  ∀ o2, h2.lookup? a = some o2 → ∃ o, h.lookup? a = some o ∧ o2.rc ≤ o.rc ∧ o2 = { o with rc := o2.rc }

theorem obj_eq_of_rc {o2 o : HeapObj} (he : o2 = { o with rc := o2.rc }) (hr : o2.rc = o.rc) :
    o2 = o := by
  rw [he]; cases o; simp only at hr ⊢; rw [hr]

theorem hle_refl (a : Addr) (h : Heap) : HLe a h h := fun o2 e => ⟨o2, e, Nat.le_refl _, rfl⟩

theorem hle_trans {a : Addr} {h3 h2 h : Heap} (h32 : HLe a h3 h2) (h21 : HLe a h2 h) : HLe a h3 h := by
  intro o3 e3
  obtain ⟨o2, e2, le32, eq32⟩ := h32 o3 e3
  obtain ⟨o1, e1, le21, eq21⟩ := h21 o2 e2
  refine ⟨o1, e1, Nat.le_trans le32 le21, ?_⟩
  rw [eq32, eq21]

theorem hle_erase (a b : Addr) (h : Heap) : HLe a (h.eraseCell b) h := by
  intro o2 e
  by_cases hb : b = a
  · subst hb; rw [lookup_eraseCell_self] at e; cases e
  · rw [lookup_eraseCell_ne h hb] at e; exact hle_refl a h o2 e

theorem hle_dec {a b : Addr} {h : Heap} {o : HeapObj} (hl : h.lookup? b = some o) {n : Nat}
    (hn : n < o.rc) : HLe a (h.writeCell b { o with rc := o.rc - n }) h := by
  intro o2 e
  by_cases hb : b = a
  · subst hb
    rw [lookup_writeCell_self _ _ _ (by simp only; omega)] at e
    cases e
    exact ⟨o, hl, by simp only; omega, rfl⟩
  · rw [lookup_writeCell_ne h _ hb] at e; exact hle_refl a h o2 e

theorem decList_of_aux {a : Addr} {fuel : Nat}
    (hA : ∀ h v h2, heapRcDecAux fuel h v 1 = some h2 → HLe a h2 h) :
    ∀ (vs : List Val) (h h2 : Heap), heapRcDecList fuel h vs = some h2 → HLe a h2 h
  | [], h, h2, e => by simp only [heapRcDecList] at e; cases e; exact hle_refl a h
  | v :: vs, h, h2, e => by
    simp only [heapRcDecList, Option.bind_eq_bind] at e
    cases e1 : heapRcDecAux fuel h v 1 with
    | none => rw [e1] at e; cases e
    | some h1 =>
      rw [e1] at e
      simp only [Option.bind_some] at e
      exact hle_trans (decList_of_aux hA vs h1 h2 e) (hA h v h1 e1)

theorem decAux_of_list {a : Addr} {fuel : Nat}
    (hL : ∀ f, fuel = f + 1 → ∀ (vs : List Val) (h h2 : Heap), heapRcDecList f h vs = some h2 → HLe a h2 h)
    (h : Heap) (v : Val) (n : Nat) (h2 : Heap) (e : heapRcDecAux fuel h v n = some h2) : HLe a h2 h := by
  match n, v with
  | 0, _ =>
    simp only [heapRcDecAux] at e
    split at e
    · cases e; exact hle_refl a h
    · cases e
  | _ + 1, .word _ _ | _ + 1, .imm _ | _ + 1, .unit =>
    simp only [heapRcDecAux] at e; cases e; exact hle_refl a h
  | n + 1, .ptr b =>
    simp only [heapRcDecAux, Option.bind_eq_bind] at e
    cases hl : h.lookup? b with
    | none => rw [hl] at e; cases e
    | some o =>
      rw [hl] at e
      simp only [Option.bind_some] at e
      split at e
      · cases e
      · split at e
        · cases e; exact hle_dec hl (by omega)
        · match fuel, e with
          | f + 1, e => exact hle_trans (hL f rfl _ _ _ e) (hle_erase a b h)

theorem dec_hle (a : Addr) : ∀ fuel : Nat,
    (∀ h v n h2, heapRcDecAux fuel h v n = some h2 → HLe a h2 h) ∧
    (∀ vs h h2, heapRcDecList fuel h vs = some h2 → HLe a h2 h)
  | 0 =>
    have hA := decAux_of_list (a := a) (fuel := 0) (fun f e => absurd e (by omega))
    ⟨hA, decList_of_aux (fun h v h2 => hA h v 1 h2)⟩
  | f + 1 =>
    have hA := decAux_of_list (a := a) (fuel := f + 1)
      (fun g e => by cases e; exact (dec_hle a f).2)
    ⟨hA, decList_of_aux (fun h v h2 => hA h v 1 h2)⟩

theorem decAux_hle (a : Addr) (fuel : Nat) (h : Heap) (v : Val) (n : Nat) (h2 : Heap)
    (e : heapRcDecAux fuel h v n = some h2) : HLe a h2 h := (dec_hle a fuel).1 h v n h2 e

theorem decList_hle (a : Addr) (fuel : Nat) (h : Heap) (vs : List Val) (h2 : Heap)
    (e : heapRcDecList fuel h vs = some h2) : HLe a h2 h := (dec_hle a fuel).2 vs h h2 e

/-! ## The commuting lemma: a release that keeps `a` untouched commutes with erasing `a` -/

/-- Commuting statement for one decrement at fuel `fuel`. -/
def AuxErase (a : Addr) (fuel : Nat) : Prop :=
  ∀ (h : Heap) (v : Val) (n : Nat) (h2 : Heap) (o : HeapObj), 0 < n → h.lookup? a = some o →
    heapRcDecAux fuel h v n = some h2 → h2.lookup? a = some o →
    heapRcDecAux fuel (h.eraseCell a) v n = some (h2.eraseCell a)

/-- Commuting statement for a list release at fuel `fuel`. -/
def ListErase (a : Addr) (fuel : Nat) : Prop :=
  ∀ (vs : List Val) (h h2 : Heap) (o : HeapObj), h.lookup? a = some o →
    heapRcDecList fuel h vs = some h2 → h2.lookup? a = some o →
    heapRcDecList fuel (h.eraseCell a) vs = some (h2.eraseCell a)

theorem listErase_of_aux {a : Addr} {fuel : Nat} (hA : AuxErase a fuel) : ListErase a fuel := by
  intro vs
  induction vs with
  | nil => intro h h2 _ _ e _; simp only [heapRcDecList] at e ⊢; cases e; rfl
  | cons v vs ih =>
    intro h h2 o ha e ha2
    simp only [heapRcDecList, Option.bind_eq_bind] at e ⊢
    cases e1 : heapRcDecAux fuel h v 1 with
    | none => rw [e1] at e; cases e
    | some h1 =>
      rw [e1] at e
      simp only [Option.bind_some] at e
      -- `a` is untouched in the middle heap too: counts only go down along the release.
      have ha1 : h1.lookup? a = some o := by
        obtain ⟨o1, e1', le21, eq21⟩ := decList_hle a fuel h1 vs h2 e o ha2
        obtain ⟨o0, e0, le10, eq10⟩ := decAux_hle a fuel h v 1 h1 e1 o1 e1'
        rw [ha] at e0; cases e0
        rw [e1', obj_eq_of_rc eq10 (by omega)]
      rw [hA h v 1 h1 o (by decide) ha e1 ha1, Option.bind_some]
      exact ih h1 h2 o ha1 e ha2

theorem auxErase_of_list {a : Addr} {fuel : Nat}
    (hL : ∀ f, fuel = f + 1 → ListErase a f) : AuxErase a fuel := by
  intro h v n h2 o hn ha e ha2
  match n, v with
  | 0, _ => exact absurd hn (Nat.lt_irrefl 0)
  | _ + 1, .word _ _ | _ + 1, .imm _ | _ + 1, .unit =>
    simp only [heapRcDecAux] at e ⊢; cases e; rfl
  | n + 1, .ptr b =>
    have hba : b ≠ a := by
      rintro rfl
      simp only [heapRcDecAux, ha, Option.bind_eq_bind, Option.bind_some] at e
      split at e
      · cases e
      · rename_i hge
        split at e
        · rename_i hlt
          cases e
          rw [lookup_writeCell_self _ _ _ (by simp only; omega)] at ha2
          have hr := congrArg HeapObj.rc (Option.some.inj ha2)
          simp only at hr; omega
        · match fuel, e with
          | f + 1, e =>
            obtain ⟨o', e', _⟩ := decList_hle b f _ _ _ e o ha2
            rw [lookup_eraseCell_self] at e'; cases e'
    have hlb : (h.eraseCell a).lookup? b = h.lookup? b := lookup_eraseCell_ne h (Ne.symm hba)
    simp only [heapRcDecAux, hlb, Option.bind_eq_bind] at e ⊢
    cases hl : h.lookup? b with
    | none => rw [hl] at e; cases e
    | some ob =>
      rw [hl] at e
      simp only [Option.bind_some] at e ⊢
      split at e
      · cases e
      · rename_i hlt
        simp only [hlt, ite_false]
        split at e
        · rename_i hlt2
          cases e
          simp only [hlt2, ite_true, eraseCell_writeCell_ne _ _ hba]
        · rename_i hlt2
          simp only [hlt2, ite_false]
          match fuel, e with
          | f + 1, e =>
            have ha1 : (h.eraseCell b).lookup? a = some o := by
              rw [lookup_eraseCell_ne h hba]; exact ha
            have := hL f rfl ob.objs (h.eraseCell b) h2 o ha1 e ha2
            rw [eraseCell_comm] at this
            exact this

theorem dec_erase (a : Addr) : ∀ fuel : Nat, AuxErase a fuel ∧ ListErase a fuel
  | 0 =>
    have hA := auxErase_of_list (a := a) (fuel := 0) (fun f e => absurd e (by omega))
    ⟨hA, listErase_of_aux hA⟩
  | f + 1 =>
    have hA := auxErase_of_list (a := a) (fuel := f + 1) (fun g e => by cases e; exact (dec_erase a f).2)
    ⟨hA, listErase_of_aux hA⟩

/-- A release that leaves cell `a` untouched commutes with erasing `a`. -/
theorem decList_eraseCell (a : Addr) (fuel : Nat) (h : Heap) (vs : List Val) (h2 : Heap)
    (o : HeapObj) (ha : h.lookup? a = some o) (e : heapRcDecList fuel h vs = some h2)
    (ha2 : h2.lookup? a = some o) :
    heapRcDecList fuel (h.eraseCell a) vs = some (h2.eraseCell a) :=
  (dec_erase a fuel).2 vs h h2 o ha e ha2

/-! ## The hardest obligation: `reset` then `reuse` equals `.copy` then `heapReuse` -/

/-- Exclusive token, `reuse` right after `reset`: Lean's release-then-overwrite is exactly
    `heapReuse` on the un-released heap. Hypotheses: the new constructor has the reset cell's
    layout (Lean only reuses a cell of the same size; the scalar layout is checked by ingest), and
    its fields do not point at the reused cell itself. -/
theorem reset_reuse_exclusive {h hL hL' : Heap} {a : Addr} {o : HeapObj} {tag : Nat}
    {objs : List Val} {scalars : List (ScalarTy × BitVec 64)} {v : Val}
    (hlook : h.lookup? a = some o) (hrc : o.rc = 1)
    (hlay : o.objs.length = objs.length ∧ o.scalars.map Prod.fst = scalars.map Prod.fst)
    (hself : ∀ w ∈ objs, w ≠ .ptr a)
    (hrel : release h a = some hL)
    (hreuse : lcnfReuseHeap hL (.ptr a) tag objs scalars = some (v, hL')) :
    heapReuse h (.ptr a) tag objs scalars = some (v, hL') := by
  let o0 : HeapObj := { o with objs := o.objs.map fun _ => .imm 0 }
  have hrc1 : (o.rc == 1) = true := by simp [hrc]
  simp only [release, hlook, hrc1, Option.bind_eq_bind, Option.bind_some, ite_true] at hrel
  -- `hrel : heapRcDecList h.cells.length (h.writeCell a o0) o.objs = some hL`
  simp only [lcnfReuseHeap, Option.bind_eq_bind] at hreuse
  cases hlL : hL.lookup? a with
  | none => rw [hlL] at hreuse; cases hreuse
  | some o' =>
    rw [hlL] at hreuse
    simp only [Option.bind_some] at hreuse
    split at hreuse
    · rename_i hwf
      cases hreuse
      have hw0 : (h.writeCell a o0).lookup? a = some o0 :=
        lookup_writeCell_self _ _ _ (by simp only [o0]; omega)
      -- the cell survives the release untouched
      have ho' : o' = o0 := by
        obtain ⟨o1, e1, le, eq⟩ := decList_hle a _ _ _ _ hrel o' hlL
        rw [hw0] at e1; cases e1
        have := lookup_rc_pos' hlL
        exact obj_eq_of_rc eq (by simp only [o0] at le ⊢; omega)
      subst ho'
      have hcomm := decList_eraseCell a _ _ _ _ o0 hw0 hrel hlL
      rw [eraseCell_writeCell_self] at hcomm
      -- `hcomm : heapRcDecList h.cells.length (h.eraseCell a) o.objs = some (hL.eraseCell a)`
      have hwf' : objs.all (valWellFormed (hL.eraseCell a)) = true := by
        rw [List.all_eq_true] at hwf ⊢
        intro w hw
        rw [valWellFormed_eraseCell (hself w hw)]; exact hwf w hw
      simp only [heapReuse, hlook, hrc1, Option.bind_eq_bind, Option.bind_some, ite_true, hcomm,
        hwf', Bool.not_true, Bool.false_eq_true, ite_false, hlay.1, hlay.2, beq_self_eq_true,
        writeCell_eraseCell_self, LeanNative.Semantics.Wave1Specs.scalarTys_beq_self]
      simp [o0, hrc]
    · cases hreuse

/-- Shared (or boxed) source: `reset` decrements and yields `lean_box(0)`, so `reuse` allocates;
    `heapReuse` performs the same decrement and allocation. -/
theorem reset_reuse_shared {h hL hL' : Heap} {a : Addr} {o : HeapObj} {tag : Nat}
    {objs : List Val} {scalars : List (ScalarTy × BitVec 64)} {v : Val}
    (hlook : h.lookup? a = some o) (hrc : o.rc ≠ 1)
    (hdec : heapRcDec h (.ptr a) 1 = some hL)
    (hreuse : lcnfReuseHeap hL (.imm 0) tag objs scalars = some (v, hL')) :
    heapReuse h (.ptr a) tag objs scalars = some (v, hL') := by
  have hrc1 : (o.rc == 1) = false := by simp [hrc]
  simp only [lcnfReuseHeap] at hreuse
  simp only [heapReuse, hlook, hrc1, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true,
    ite_false, hdec, hreuse]

/-- `reset x; reuse tok …` with nothing in between simulates `let tok := copy x; reuse x …`. -/
theorem reset_reuse_sim {h hL hL' : Heap} {x tok : Val} {tag : Nat}
    {objs : List Val} {scalars : List (ScalarTy × BitVec 64)} {v : Val}
    (hlay : ∀ a o, x = .ptr a → h.lookup? a = some o → o.rc = 1 →
      o.objs.length = objs.length ∧ o.scalars.map Prod.fst = scalars.map Prod.fst)
    (hself : ∀ a, x = .ptr a → ∀ w ∈ objs, w ≠ .ptr a)
    (hreset : lcnfResetHeap h x = some (tok, hL))
    (hreuse : lcnfReuseHeap hL tok tag objs scalars = some (v, hL')) :
    heapReuse h x tag objs scalars = some (v, hL') := by
  cases x with
  | ptr a =>
    simp only [lcnfResetHeap, Option.bind_eq_bind] at hreset
    cases hlook : h.lookup? a with
    | none => rw [hlook] at hreset; cases hreset
    | some o =>
      rw [hlook] at hreset
      simp only [Option.bind_some] at hreset
      split at hreset
      · rename_i hrc
        cases hr : release h a with
        | none => rw [hr] at hreset; cases hreset
        | some h1 =>
          rw [hr] at hreset; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hreset
          obtain ⟨rfl, rfl⟩ := hreset
          have hrc' : o.rc = 1 := by simpa using hrc
          exact reset_reuse_exclusive hlook hrc' (hlay a o rfl hlook hrc') (hself a rfl) hr hreuse
      · rename_i hrc
        cases hd : heapRcDec h (.ptr a) 1 with
        | none => rw [hd] at hreset; cases hreset
        | some h1 =>
          rw [hd] at hreset; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hreset
          obtain ⟨rfl, rfl⟩ := hreset
          exact reset_reuse_shared hlook (by simpa using hrc) hd hreuse
  | imm n =>
    simp only [lcnfResetHeap, Option.some.injEq, Prod.mk.injEq] at hreset
    obtain ⟨rfl, rfl⟩ := hreset
    simpa [lcnfReuseHeap, heapReuse] using hreuse
  | word _ _ => simp [lcnfResetHeap] at hreset
  | unit => simp [lcnfResetHeap] at hreset

/-! ## The other consumer: `dec tok` / `del tok` right after `reset` -/

theorem decList_imm0 (fuel : Nat) (h : Heap) : ∀ (vs : List Val),
    heapRcDecList fuel h (vs.map fun _ => Val.imm 0) = some h
  | [] => by simp only [List.map_nil, heapRcDecList]
  | _ :: vs => by
    simp only [List.map_cons, heapRcDecList, Option.bind_eq_bind]
    cases fuel <;> simp only [heapRcDecAux, Option.bind_some, decList_imm0 _ h vs]

/-- `reset x; dec tok` (or `del tok`) with nothing in between simulates `let tok := copy x; dec x`. -/
theorem reset_dec_sim {h hL hL' : Heap} {x tok : Val}
    (hreset : lcnfResetHeap h x = some (tok, hL))
    (hdec : heapRcDec hL tok 1 = some hL') :
    heapRcDec h x 1 = some hL' := by
  cases x with
  | ptr a =>
    simp only [lcnfResetHeap, Option.bind_eq_bind] at hreset
    cases hlook : h.lookup? a with
    | none => rw [hlook] at hreset; cases hreset
    | some o =>
      rw [hlook] at hreset
      simp only [Option.bind_some] at hreset
      split at hreset
      · rename_i hrc
        have hrc' : o.rc = 1 := by simpa using hrc
        cases hr : release h a with
        | none => rw [hr] at hreset; cases hreset
        | some h1 =>
          rw [hr] at hreset; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hreset
          obtain ⟨rfl, rfl⟩ := hreset
          let o0 : HeapObj := { o with objs := o.objs.map fun _ => .imm 0 }
          simp only [release, hlook, hrc, Option.bind_eq_bind, Option.bind_some, ite_true] at hr
          have hw0 : (h.writeCell a o0).lookup? a = some o0 :=
            lookup_writeCell_self _ _ _ (by simp only [o0]; omega)
          -- Lean side: the token cell is still `o0`, and dropping it frees only boxed zeros.
          simp only [heapRcDec, heapRcDecAux, Option.bind_eq_bind] at hdec
          cases hl1 : h1.lookup? a with
          | none => rw [hl1] at hdec; cases hdec
          | some o' =>
            rw [hl1] at hdec
            have ho' : o' = o0 := by
              obtain ⟨o1, e1, le, eq⟩ := decList_hle a _ _ _ _ hr o' hl1
              rw [hw0] at e1; cases e1
              have := lookup_rc_pos' hl1
              exact obj_eq_of_rc eq (by simp only [o0] at le ⊢; omega)
            subst ho'
            have hlen := Nat.lt_of_le_of_lt (Nat.zero_le _) (eraseCell_length_lt hl1)
            obtain ⟨g, hg⟩ : ∃ g, h1.cells.length = g + 1 := ⟨h1.cells.length - 1, by omega⟩
            simp only [Option.bind_some, o0, hrc', Nat.lt_irrefl, ite_false, hg,
              decList_imm0] at hdec
            cases hdec
            -- Ingest side: `heapRcDec` on the un-released heap.
            have hcomm := decList_eraseCell a _ _ _ _ _ hw0 hr hl1
            rw [eraseCell_writeCell_self] at hcomm
            have hlen2 := eraseCell_length_lt hlook
            obtain ⟨f, hf⟩ : ∃ f, h.cells.length = f + 1 := ⟨h.cells.length - 1, by omega⟩
            have hcomm' := heapRcDecList_fuel _ hcomm f (by omega)
            simp only [heapRcDec, heapRcDecAux, hlook, Option.bind_eq_bind, Option.bind_some, hrc',
              Nat.lt_irrefl, ite_false, hf, hcomm']
      · rename_i hrc
        cases hd : heapRcDec h (.ptr a) 1 with
        | none => rw [hd] at hreset; cases hreset
        | some h1 =>
          rw [hd] at hreset; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hreset
          obtain ⟨rfl, rfl⟩ := hreset
          simp only [heapRcDec, heapRcDecAux] at hdec
          cases hdec; first | exact hd | rfl | simp_all
  | imm n =>
    simp only [lcnfResetHeap, Option.some.injEq, Prod.mk.injEq] at hreset
    obtain ⟨rfl, rfl⟩ := hreset
    simpa [heapRcDec, heapRcDecAux] using hdec
  | word _ _ => simp [lcnfResetHeap] at hreset
  | unit => simp [lcnfResetHeap] at hreset

/-! ## Reads through a pending release

Away from the token cell, a pending release only lowers counts: every cell live on the Lean side is
live on the ingest side with the same tag, fields and scalars. So every primitive other than
`isShared` gives the same answer, and well-formedness transfers. -/

theorem release_hle {h hL : Heap} {a b : Addr} (hrel : release h a = some hL) (hb : b ≠ a) :
    HLe b hL h := by
  simp only [release, Option.bind_eq_bind] at hrel
  cases hl : h.lookup? a with
  | none => rw [hl] at hrel; cases hrel
  | some o =>
    rw [hl] at hrel
    simp only [Option.bind_some] at hrel
    split at hrel
    · intro o2 e
      obtain ⟨o1, e1, le, eq⟩ := decList_hle b _ _ _ _ hrel o2 e
      rw [lookup_writeCell_ne h _ (Ne.symm hb)] at e1
      exact ⟨o1, e1, le, eq⟩
    · cases hrel

theorem valWellFormed_of_hle {hL hN : Heap} {b : Addr} (hle : HLe b hL hN)
    (hv : valWellFormed hL (.ptr b) = true) : valWellFormed hN (.ptr b) = true := by
  simp only [valWellFormed, Heap.isLive, Option.isSome_iff_exists] at hv ⊢
  obtain ⟨o2, e⟩ := hv
  obtain ⟨o, e', _, _⟩ := hle o2 e
  exact ⟨o, e'⟩

/-- A primitive other than `isShared` on a cell `b` away from the token reads the same value. -/
theorem evalPrimOp_release {h hL : Heap} {a b : Addr} (hrel : release h a = some hL) (hb : b ≠ a)
    {op : LNIR0.PrimOp} (hop : op ≠ .isShared) {v : Val}
    (hv : evalPrimOp op [.ptr b] hL = some v) : evalPrimOp op [.ptr b] h = some v := by
  have hle := release_hle hrel hb
  cases hlL : hL.lookup? b with
  | none =>
    cases op <;> simp_all [evalPrimOp, valWellFormed, Heap.isLive]
  | some oL =>
    obtain ⟨oN, hlN, _, heq⟩ := hle oL hlL
    have hobjs : oL.objs = oN.objs := by rw [heq]
    have htag : oL.tag = oN.tag := by rw [heq]
    have hsc : oL.scalars = oN.scalars := by rw [heq]
    clear heq hle hrel
    cases op <;> simp_all [evalPrimOp, valWellFormed, Heap.isLive]

/-! ## Why the window between `reset` and its consumer must stay heap-free

The pending release is observable as soon as anything reads a reference count. Smallest
counterexample: `x ↦ cell 0 = ctor[ptr 1]` (rc 1), child `cell 1` with rc 2 (held by `x` and by a
variable `c` after `inc c`). After `reset x`, Lean's `isShared c` is `false` (the child count
dropped to 1), while the ingest image (`copy`, release postponed to `reuse`) answers `true`. The
same gap makes a nested `reset c`, a `reuse` of another token, or any call that may do either,
take a different path. So `ResetDisciplined` (`IngestRelReset`) keeps the window heap-free. -/

/-- The counterexample heap. -/
def cexHeap : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [.ptr 1], scalars := [] }),
              (1, { rc := 2, tag := 0, objs := [], scalars := [(.i64, 7#64)] })],
    nextAddr := 2 }

/-- The Lean heap right after `reset x`. -/
def cexHeapL : Heap :=
  { cells := [(1, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 7#64)] }),
              (0, { rc := 1, tag := 0, objs := [.imm 0], scalars := [] })],
    nextAddr := 2 }

theorem cex_reset : lcnfResetHeap cexHeap (.ptr 0) = some (.ptr 0, cexHeapL) := by
  simp [lcnfResetHeap, release, cexHeap, cexHeapL, Heap.lookup?, Heap.writeCell, heapRcDecList,
    heapRcDecAux]

theorem cex_isShared_lean : evalPrimOp .isShared [.ptr 1] cexHeapL = some (.word .i8 0#64) := by
  decide

theorem cex_isShared_ingest : evalPrimOp .isShared [.ptr 1] cexHeap = some (.word .i8 1#64) := by
  decide

/-- The pending release is observable: `isShared` on the child disagrees. -/
theorem cex_window_observable :
    ∃ hL, lcnfResetHeap cexHeap (.ptr 0) = some (.ptr 0, hL) ∧
      evalPrimOp .isShared [.ptr 1] hL ≠ evalPrimOp .isShared [.ptr 1] cexHeap :=
  ⟨cexHeapL, cex_reset, by rw [cex_isShared_lean, cex_isShared_ingest]; decide⟩

end LeanNative.Proofs.Ingest
