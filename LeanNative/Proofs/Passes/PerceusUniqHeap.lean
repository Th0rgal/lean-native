import LeanNative.Proofs.Passes.HeapRcFuel
import LeanNative.Proofs.Passes.HeapRenameRc

/-!
# Heap facts for unique-slot reuse fusion (`LeanNative.Proofs.Passes.PerceusUniqHeap`)

At a fused site `rcDec slot 1; alloc dst …` in the `LocalUnique` fragment, the reference frees the
slot's cell `a` and allocates a fresh cell `N`, while the optimized program writes the new object
over the slot's cell `b = ρ a`. When nothing but `slot` references `a`, the renaming
`fuseMap ρ a N b` (drop `a`, send `N` to `b`) relates the two heaps (`fuse_heapRel`).

* `eraseA ρ a`, `fuseMap ρ a N b`; `valRel_agree` / `valsRel_agree` move related values between maps
  that agree on their pointers.
* `CellAvoid h a`: no cell of `h` stores `.ptr a`. `ObjsSub h h'`: every cell of `h'` is a cell of
  `h` with the same fields; reference-count operations satisfy it (`heapRcDec_objsSub`,
  `heapRcInc_objsSub`), so they preserve `CellAvoid` and deadness.
* `cellAvoid_fresh`: under `HeapRel`, no cell stores the next fresh address.
* `heapRcDec_unique_drop`: with `rc = 1`, `heapReuse`'s drop of the slot equals `heapRcDec … 1`.
-/

namespace LeanNative.Proofs.Passes.PerceusUniq

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

/-! ## Maps -/

def eraseA (ρ : AMap) (a : Addr) : AMap := fun c => if c = a then none else ρ c

def fuseMap (ρ : AMap) (a N b : Addr) : AMap := fun c => if c = N then some b else eraseA ρ a c

theorem aext_eraseA (ρ : AMap) (a : Addr) : AExt (eraseA ρ a) ρ := by
  intro c b h; simp only [eraseA] at h; split at h
  · cases h
  · exact h

theorem valRel_agree {ρ ρ' : AMap} : ∀ {v w : Val}, ValRel ρ v w →
    (∀ c b, v = .ptr c → ρ c = some b → ρ' c = some b) → ValRel ρ' v w
  | .ptr c, _, ⟨b, hb, hw⟩, hag => ⟨b, hag c b rfl hb, hw⟩
  | .word _ _, _, h, _ => h
  | .imm _, _, h, _ => h
  | .unit, _, h, _ => h

theorem valsRel_agree {ρ ρ' : AMap} : ∀ {vs ws : List Val}, ValsRel ρ vs ws →
    (∀ c b, Val.ptr c ∈ vs → ρ c = some b → ρ' c = some b) → ValsRel ρ' vs ws
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, hag =>
    ⟨valRel_agree h.1 (fun c b e hb => hag c b (e ▸ List.mem_cons_self) hb),
      valsRel_agree h.2 (fun c b hm hb => hag c b (List.mem_cons_of_mem _ hm) hb)⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem valsRel_dom {ρ : AMap} : ∀ {vs ws : List Val}, ValsRel ρ vs ws →
    ∀ c, Val.ptr c ∈ vs → ∃ b, ρ c = some b
  | [], [], _, _, hm => absurd hm List.not_mem_nil
  | _ :: _, _ :: _, h, c, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · subst e; obtain ⟨b, hb, -⟩ := h.1; exact ⟨b, hb⟩
    · exact valsRel_dom h.2 c hm
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- A value related by `eraseA ρ a` is not `.ptr a`. -/
theorem valRel_eraseA_ne {ρ : AMap} {a : Addr} {v w : Val} (h : ValRel (eraseA ρ a) v w) :
    v ≠ .ptr a := by
  rintro rfl
  obtain ⟨b, hb, -⟩ := h
  simp [eraseA] at hb

theorem valRel_eraseA {ρ : AMap} {a : Addr} {v w : Val} (h : ValRel ρ v w) (hne : v ≠ .ptr a) :
    ValRel (eraseA ρ a) v w :=
  valRel_agree h (fun c b e hb => by
    subst e
    have : c ≠ a := fun e => hne (e ▸ rfl)
    simp [eraseA, this, hb])

/-! ## Cells that avoid an address -/

def CellAvoid (h : Heap) (a : Addr) : Prop := ∀ c o, h.lookup? c = some o → Val.ptr a ∉ o.objs

/-- Every cell of `h'` is a cell of `h` with the same fields. -/
def ObjsSub (h h' : Heap) : Prop :=
  ∀ c o', h'.lookup? c = some o' → ∃ o, h.lookup? c = some o ∧ o'.objs = o.objs

theorem objsSub_refl (h : Heap) : ObjsSub h h := fun _ o hl => ⟨o, hl, rfl⟩

theorem objsSub_trans {h1 h2 h3 : Heap} (h12 : ObjsSub h1 h2) (h23 : ObjsSub h2 h3) :
    ObjsSub h1 h3 := by
  intro c o3 hl
  obtain ⟨o2, hl2, e2⟩ := h23 c o3 hl
  obtain ⟨o1, hl1, e1⟩ := h12 c o2 hl2
  exact ⟨o1, hl1, e2.trans e1⟩

theorem objsSub_write {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) (r : Nat) :
    ObjsSub h (h.writeCell a { o with rc := r }) := by
  intro c o' hl'
  by_cases e : a = c
  · subst e
    refine ⟨o, hl, ?_⟩
    simp only [Heap.writeCell, Heap.lookup?, List.find?_cons, beq_self_eq_true] at hl'
    split at hl'
    · cases hl'; rfl
    · cases hl'
  · rw [lookup_writeCell_ne _ _ e] at hl'; exact ⟨o', hl', rfl⟩

theorem objsSub_erase (h : Heap) (a : Addr) : ObjsSub h (h.eraseCell a) := by
  intro c o' hl'
  by_cases e : a = c
  · subst e; rw [lookup_eraseCell_self] at hl'; cases hl'
  · rw [lookup_eraseCell_ne _ e] at hl'; exact ⟨o', hl', rfl⟩

theorem heapRcDecList_objsSub_of (f : Nat)
    (hA : ∀ {h h' : Heap} {v : Val} {n : Nat}, heapRcDecAux f h v n = some h' → ObjsSub h h') :
    ∀ {vs : List Val} {h h' : Heap}, heapRcDecList f h vs = some h' → ObjsSub h h'
  | [], h, h', hL => by simp only [heapRcDecList, Option.some.injEq] at hL; subst hL; exact objsSub_refl h
  | v :: vs, h, h', hL => by
    simp only [heapRcDecList] at hL
    cases h1 : heapRcDecAux f h v 1 with
    | none => simp [h1] at hL
    | some h1' =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at hL
      exact objsSub_trans (hA h1) (heapRcDecList_objsSub_of f hA hL)

theorem heapRcDecAux_objsSub : ∀ (f : Nat) {h h' : Heap} {v : Val} {n : Nat},
    heapRcDecAux f h v n = some h' → ObjsSub h h'
  | f, h, h', v, 0, hD => by
    simp only [heapRcDecAux] at hD
    split at hD
    · cases hD; exact objsSub_refl h
    · cases hD
  | f, h, h', .word _ _, k + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact objsSub_refl h
  | f, h, h', .imm _, k + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact objsSub_refl h
  | f, h, h', .unit, k + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact objsSub_refl h
  | f, h, h', .ptr a, k + 1, hD => by
    simp only [heapRcDecAux] at hD
    cases hl : h.lookup? a with
    | none => simp [hl] at hD
    | some o =>
      simp only [hl, Option.bind_eq_bind, Option.bind_some] at hD
      by_cases h1 : o.rc < k + 1
      · simp [h1] at hD
      · by_cases h2 : k + 1 < o.rc
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD
          subst hD; exact objsSub_write hl _
        · simp only [h1, h2, ↓reduceIte] at hD
          cases f with
          | zero => simp at hD
          | succ f' =>
            simp only at hD
            exact objsSub_trans (objsSub_erase h a)
              (heapRcDecList_objsSub_of f' (heapRcDecAux_objsSub f') hD)

theorem heapRcDec_objsSub {h h' : Heap} {v : Val} {n : Nat} (hD : heapRcDec h v n = some h') :
    ObjsSub h h' := heapRcDecAux_objsSub _ hD

theorem heapRcInc_objsSub {h h' : Heap} {v : Val} {n : Nat} (hI : heapRcInc h v n = some h') :
    ObjsSub h h' := by
  unfold heapRcInc at hI
  split at hI
  · split at hI
    · cases hI; exact objsSub_refl h
    · cases hI
  · split at hI
    · cases hI; exact objsSub_refl h
    · cases hI; exact objsSub_refl h
    · cases hI; exact objsSub_refl h
    · split at hI
      · cases hI
      · rename_i o hl; cases hI; exact objsSub_write hl _

theorem cellAvoid_of_objsSub {h h' : Heap} {a : Addr} (hA : CellAvoid h a) (hS : ObjsSub h h') :
    CellAvoid h' a := by
  intro c o' hl
  obtain ⟨o, hl0, e⟩ := hS c o' hl
  rw [e]; exact hA c o hl0

theorem dead_of_objsSub {h h' : Heap} {a : Addr} (hS : ObjsSub h h') (hd : h.lookup? a = none) :
    h'.lookup? a = none := by
  cases hl : h'.lookup? a with
  | none => rfl
  | some o' => obtain ⟨o, hl0, -⟩ := hS a o' hl; rw [hd] at hl0; cases hl0

/-- Under `HeapRel`, no live cell stores the next fresh address. -/
theorem cellAvoid_fresh {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) :
    CellAvoid hR hR.nextAddr := by
  intro c o hl hm
  obtain ⟨b, hb⟩ := H.liveR c (by simp [Heap.isLive, hl])
  obtain ⟨o', -, hrel⟩ := lookup_rel H hb hl
  obtain ⟨b', hb'⟩ := valsRel_dom hrel.2.2.2 _ hm
  exact Nat.lt_irrefl _ (H.bound _ _ hb').1

/-- Dropping a uniquely referenced cell (`rc = 1`): `heapReuse` uses `cells.length` fuel, which
    gives the same heap as `heapRcDec … 1`. -/
theorem heapRcDec_unique_drop {h h' : Heap} {b : Addr} {o : HeapObj} (hl : h.lookup? b = some o)
    (hrc : o.rc = 1) (hD : heapRcDec h (.ptr b) 1 = some h') :
    heapRcDecList h.cells.length (h.eraseCell b) o.objs = some h' := by
  unfold heapRcDec at hD
  have hlt := eraseCell_length_lt hl
  obtain ⟨f, hf⟩ : ∃ f, h.cells.length = f + 1 := ⟨h.cells.length - 1, by omega⟩
  rw [hf] at hD ⊢
  simp only [heapRcDecAux, hl, Option.bind_eq_bind, Option.bind_some, hrc, Nat.lt_irrefl,
    ↓reduceIte] at hD
  exact heapRcDecList_fuel f hD _ (by omega)

/-! ## The fused heap step -/

theorem fuse_heapRel {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {a b : Addr}
    (hab : ρ a = some b) (hna : n₀ ≤ a) (hdR : hR.lookup? a = none) (hCA : CellAvoid hR a)
    {tag : Nat} {objs objs' : List Val} {scs : List (ScalarTy × BitVec 64)}
    (hobjs : ValsRel ρ objs objs') (havoid : ∀ c, Val.ptr c ∈ objs → c ≠ a) :
    HeapRel n₀ (fuseMap ρ a hR.nextAddr b)
      { hR.writeCell hR.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs } with
        nextAddr := hR.nextAddr + 1 }
      (hO.writeCell b { rc := 1, tag := tag, objs := objs', scalars := scs }) := by
  have hdO : hO.lookup? b = none := lookup_none_rel H hab hdR
  have hnR : ρ hR.nextAddr = none := by
    cases hc : ρ hR.nextAddr with
    | none => rfl
    | some b' => exact absurd (H.bound _ _ hc).1 (Nat.lt_irrefl _)
  have hNa : hR.nextAddr ≠ a := fun e => by rw [e, hab] at hnR; cases hnR
  have hdom : ∀ c b', ρ c = some b' → c ≠ hR.nextAddr := fun c b' h e => by
    rw [e, hnR] at h; cases h
  -- `fuseMap` agrees with `ρ` on every pointer other than `a` and the fresh address
  have hag : ∀ c b', ρ c = some b' → c ≠ a → fuseMap ρ a hR.nextAddr b c = some b' := by
    intro c b' h hca
    simp [fuseMap, eraseA, hdom c b' h, hca, h]
  have hfm : ∀ c y, fuseMap ρ a hR.nextAddr b c = some y →
      (c = hR.nextAddr ∧ y = b) ∨ (c ≠ hR.nextAddr ∧ c ≠ a ∧ ρ c = some y) := by
    intro c y h
    simp only [fuseMap, eraseA] at h
    by_cases e1 : c = hR.nextAddr
    · simp only [e1, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨e1, h.symm⟩
    · by_cases e2 : c = a
      · subst e2; simp [e1] at h
      · simp only [e1, e2, ↓reduceIte] at h; exact Or.inr ⟨e1, e2, h⟩
  have hO1 : 1 ≤ ({ rc := 1, tag := tag, objs := objs', scalars := scs } : HeapObj).rc := Nat.le_refl 1
  refine ⟨?_, ?_, Nat.le_succ_of_le H.n0R, H.n0O, ?_, ?_, ?_, ?_,
    cellsPos_writeCell H.posR _ (Nat.le_refl 1), cellsPos_writeCell H.posO _ hO1,
    keysNodup_writeCell H.nodupR _ _, keysNodup_writeCell H.nodupO _ _⟩
  · intro c1 c2 y h1 h2
    rcases hfm c1 y h1 with ⟨e1, rfl⟩ | ⟨e1, a1, r1⟩ <;> rcases hfm c2 y h2 with ⟨e2, e2'⟩ | ⟨e2, a2, r2⟩
    · rw [e1, e2]
    · exact absurd (H.inj _ _ _ hab r2) (Ne.symm a2)
    · subst e2'; exact absurd (H.inj _ _ _ hab r1) (Ne.symm a1)
    · exact H.inj _ _ _ r1 r2
  · intro c y h hlt
    rcases hfm c y h with ⟨e1, e2⟩ | ⟨-, -, r⟩
    · rw [e1, e2] at hlt ⊢
      rcases hlt with hlt | hlt
      · exact absurd hlt (Nat.not_lt.mpr H.n0R)
      · have e := H.fixes a _ hab (Or.inr hlt)
        rw [← e] at hlt
        exact absurd hna (Nat.not_le.mpr hlt)
    · exact H.fixes c y r hlt
  · intro c y h
    rcases hfm c y h with ⟨e1, e2⟩ | ⟨-, -, r⟩
    · rw [e1, e2]; exact ⟨Nat.lt_succ_self _, (H.bound a b hab).2⟩
    · have := H.bound c y r
      exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
  · intro c hl
    by_cases e1 : c = hR.nextAddr
    · exact ⟨b, by simp [fuseMap, e1]⟩
    · have hl' : hR.isLive c = true := by
        unfold Heap.isLive at hl ⊢
        rwa [show ({ hR.writeCell hR.nextAddr _ with nextAddr := hR.nextAddr + 1 } : Heap).lookup? c
          = (hR.writeCell hR.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }).lookup? c
          from rfl, lookup_writeCell_ne _ _ (Ne.symm e1)] at hl
      obtain ⟨y, hy⟩ := H.liveR c hl'
      have hca : c ≠ a := fun e => by subst e; simp [Heap.isLive, hdR] at hl'
      exact ⟨y, hag c y hy hca⟩
  · intro y hl
    by_cases e1 : y = b
    · exact ⟨hR.nextAddr, by simp [fuseMap, e1]⟩
    · have hl' : hO.isLive y = true := by
        unfold Heap.isLive at hl ⊢; rwa [lookup_writeCell_ne _ _ (Ne.symm e1)] at hl
      obtain ⟨c, hc⟩ := H.liveO y hl'
      have hca : c ≠ a := fun e => by subst e; rw [hab] at hc; exact e1 (Option.some.inj hc).symm
      exact ⟨c, hag c y hc hca⟩
  · intro c y h
    show OptObjRel _ ((hR.writeCell hR.nextAddr _).lookup? c) ((hO.writeCell b _).lookup? y)
    rcases hfm c y h with ⟨rfl, rfl⟩ | ⟨e1, e2, r⟩
    · rw [lookup_writeCell_self _ _ _ (Nat.le_refl 1), lookup_writeCell_self _ _ _ hO1]
      refine ⟨rfl, rfl, rfl, valsRel_agree hobjs (fun c b' hm hb' => hag c b' hb' (havoid c hm))⟩
    · have e3 : b ≠ y := fun e => e2 (H.inj _ _ _ r (e ▸ hab))
      rw [lookup_writeCell_ne _ _ (Ne.symm e1), lookup_writeCell_ne _ _ e3]
      have hc := H.corr c y r
      revert hc
      cases hlc : hR.lookup? c <;> cases hO.lookup? y <;> simp only [OptObjRel] <;> intro hc
      · trivial
      · exact hc
      · exact hc
      · rename_i o o'
        refine ⟨hc.1, hc.2.1, hc.2.2.1, valsRel_agree hc.2.2.2 (fun c' b' hm hb' => hag c' b' hb' ?_)⟩
        intro e; subst e; exact hCA c o hlc hm

end LeanNative.Proofs.Passes.PerceusUniq
