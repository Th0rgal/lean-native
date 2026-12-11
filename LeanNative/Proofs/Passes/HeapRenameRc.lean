import LeanNative.Proofs.Passes.HeapRenameOps

/-!
# Heap renaming: reference counting (`LeanNative.Proofs.Passes.HeapRenameRc`)

`heapRcInc`, `heapRcDecAux`/`heapRcDecList` (same fuel on both sides), `heapRcDec` and
`heapRcDecList` with `cells.length` fuel preserve `HeapRel n₀ ρ` with the same `ρ`;
`heapReuse_rel` extends `ρ` when it falls back to allocation.
-/

namespace LeanNative.Proofs.Passes.HeapRename

open LeanNative.IR
open LeanNative.Semantics

section Rel
variable {n₀ : Nat} {ρ : AMap}

theorem heapRcInc_rel {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {v w : Val} (hv : ValRel ρ v w)
    {n : Nat} {hR' : Heap} (hI : heapRcInc hR v n = some hR') :
    ∃ hO', heapRcInc hO w n = some hO' ∧ HeapRel n₀ ρ hR' hO' := by
  unfold heapRcInc at hI ⊢
  by_cases hn : (n == 0) = true
  · simp only [hn, ↓reduceIte] at hI ⊢
    rw [valWellFormed_rel H hv]
    by_cases hw : valWellFormed hR v = true
    · simp only [hw, ↓reduceIte, Option.some.injEq] at hI ⊢
      exact ⟨hO, rfl, hI ▸ H⟩
    · simp [hw] at hI
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hI ⊢
    cases v with
    | ptr a =>
      obtain ⟨b, hab, rfl⟩ := hv
      cases hl : hR.lookup? a with
      | none => simp [hl] at hI
      | some o =>
        obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hl
        simp only [hl, ho', Option.some.injEq] at hI ⊢
        subst hI
        have hpos : 1 ≤ o.rc := by
          unfold Heap.lookup? at hl
          split at hl
          · split at hl
            · cases hl; assumption
            · cases hl
          · cases hl
        refine ⟨_, rfl, heapRel_write H hab (by simp only; omega) ⟨?_, hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩⟩
        simp only [hrel.1]
    | word s x => rw [show w = _ from hv]; simp only [Option.some.injEq] at hI ⊢; exact ⟨hO, rfl, hI ▸ H⟩
    | imm k => rw [show w = _ from hv]; simp only [Option.some.injEq] at hI ⊢; exact ⟨hO, rfl, hI ▸ H⟩
    | unit => rw [show w = _ from hv]; simp only [Option.some.injEq] at hI ⊢; exact ⟨hO, rfl, hI ▸ H⟩

theorem lookup_rc_pos {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) : 1 ≤ o.rc := by
  unfold Heap.lookup? at hl
  split at hl
  · split at hl
    · cases hl; assumption
    · cases hl
  · cases hl

theorem heapRcDecList_rel_of (f : Nat)
    (hA : ∀ {hR hO : Heap} {v w : Val} {n : Nat} {hR' : Heap}, HeapRel n₀ ρ hR hO → ValRel ρ v w →
      heapRcDecAux f hR v n = some hR' →
      ∃ hO', heapRcDecAux f hO w n = some hO' ∧ HeapRel n₀ ρ hR' hO') :
    ∀ {vs ws : List Val} {hR hO hR' : Heap}, HeapRel n₀ ρ hR hO → ValsRel ρ vs ws →
      heapRcDecList f hR vs = some hR' →
      ∃ hO', heapRcDecList f hO ws = some hO' ∧ HeapRel n₀ ρ hR' hO'
  | [], [], hR, hO, hR', H, _, hL => by
    simp only [heapRcDecList, Option.some.injEq] at hL
    exact ⟨hO, by simp [heapRcDecList], hL ▸ H⟩
  | v :: vs, w :: ws, hR, hO, hR', H, hvs, hL => by
    simp only [heapRcDecList] at hL ⊢
    cases h1 : heapRcDecAux f hR v 1 with
    | none => simp [h1] at hL
    | some hR1 =>
      obtain ⟨hO1, h1', H1⟩ := hA H hvs.1 h1
      simp only [h1, h1', Option.bind_eq_bind, Option.bind_some] at hL ⊢
      exact heapRcDecList_rel_of f hA H1 hvs.2 hL
  | [], _ :: _, _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, _, h, _ => h.elim

theorem heapRcDecAux_rel_of (f : Nat)
    (hL : ∀ f', f = f' + 1 → ∀ {vs ws : List Val} {hR hO hR' : Heap}, HeapRel n₀ ρ hR hO →
      ValsRel ρ vs ws → heapRcDecList f' hR vs = some hR' →
      ∃ hO', heapRcDecList f' hO ws = some hO' ∧ HeapRel n₀ ρ hR' hO')
    {hR hO : Heap} {v w : Val} {n : Nat} {hR' : Heap} (H : HeapRel n₀ ρ hR hO) (hv : ValRel ρ v w)
    (hD : heapRcDecAux f hR v n = some hR') :
    ∃ hO', heapRcDecAux f hO w n = some hO' ∧ HeapRel n₀ ρ hR' hO' := by
  cases n with
  | zero =>
    simp only [heapRcDecAux] at hD ⊢
    rw [valWellFormed_rel H hv]
    by_cases hw : valWellFormed hR v = true
    · simp only [hw, ↓reduceIte, Option.some.injEq] at hD ⊢
      exact ⟨hO, rfl, hD ▸ H⟩
    · simp [hw] at hD
  | succ k =>
    cases v with
    | ptr a =>
      obtain ⟨b, hab, rfl⟩ := hv
      simp only [heapRcDecAux] at hD ⊢
      cases hl : hR.lookup? a with
      | none => simp [hl] at hD
      | some o =>
        obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hl
        simp only [hl, ho', Option.bind_eq_bind, Option.bind_some, hrel.1] at hD ⊢
        by_cases h1 : o.rc < k + 1
        · simp [h1] at hD
        · by_cases h2 : k + 1 < o.rc
          · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD ⊢
            subst hD
            exact ⟨_, rfl, heapRel_write H hab (by simp only; omega)
              ⟨rfl, hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩⟩
          · simp only [h1, h2, ↓reduceIte] at hD ⊢
            cases f with
            | zero => simp at hD
            | succ f' =>
              simp only at hD ⊢
              exact hL f' rfl (heapRel_erase H hab) hrel.2.2.2 hD
    | word s x =>
      rw [show w = _ from hv]
      simp only [heapRcDecAux, Option.some.injEq] at hD ⊢
      exact ⟨hO, rfl, hD ▸ H⟩
    | imm m =>
      rw [show w = _ from hv]
      simp only [heapRcDecAux, Option.some.injEq] at hD ⊢
      exact ⟨hO, rfl, hD ▸ H⟩
    | unit =>
      rw [show w = _ from hv]
      simp only [heapRcDecAux, Option.some.injEq] at hD ⊢
      exact ⟨hO, rfl, hD ▸ H⟩

/-- `heapRcDecAux` with the same fuel on related heaps. -/
theorem heapRcDecAux_rel : ∀ (f : Nat) {hR hO : Heap} {v w : Val} {n : Nat} {hR' : Heap},
    HeapRel n₀ ρ hR hO → ValRel ρ v w → heapRcDecAux f hR v n = some hR' →
    ∃ hO', heapRcDecAux f hO w n = some hO' ∧ HeapRel n₀ ρ hR' hO'
  | 0, _, _, _, _, _, _, H, hv, hD => heapRcDecAux_rel_of 0 (fun _ h => absurd h (by omega)) H hv hD
  | f + 1, _, _, _, _, _, _, H, hv, hD =>
    heapRcDecAux_rel_of (f + 1) (fun f' h => by
      obtain rfl : f = f' := by omega
      exact heapRcDecList_rel_of f (heapRcDecAux_rel f)) H hv hD

theorem heapRcDecList_rel (f : Nat) {vs ws : List Val} {hR hO hR' : Heap} (H : HeapRel n₀ ρ hR hO)
    (hvs : ValsRel ρ vs ws) (hL : heapRcDecList f hR vs = some hR') :
    ∃ hO', heapRcDecList f hO ws = some hO' ∧ HeapRel n₀ ρ hR' hO' :=
  heapRcDecList_rel_of f (heapRcDecAux_rel f) H hvs hL

theorem heapRcDec_rel {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {v w : Val} (hv : ValRel ρ v w)
    {n : Nat} {hR' : Heap} (hD : heapRcDec hR v n = some hR') :
    ∃ hO', heapRcDec hO w n = some hO' ∧ HeapRel n₀ ρ hR' hO' := by
  unfold heapRcDec at hD ⊢
  rw [← H.length_eq]
  exact heapRcDecAux_rel _ H hv hD

theorem heapReuse_rel {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {sR sO : Val} (hs : ValRel ρ sR sO)
    {tag : Nat} {objs objs' : List Val} {scs : List (ScalarTy × BitVec 64)} {v : Val} {hR' : Heap}
    (hobjs : ValsRel ρ objs objs') (hU : heapReuse hR sR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapReuse hO sO tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      HeapRel n₀ ρ' hR' hO' := by
  cases sR with
  | imm k =>
    rw [show sO = .imm k from hs]
    exact heapAlloc_rel' H hobjs hU
  | word _ _ => simp [heapReuse] at hU
  | unit => simp [heapReuse] at hU
  | ptr a =>
    obtain ⟨b, hab, rfl⟩ := hs
    simp only [heapReuse] at hU ⊢
    cases hl : hR.lookup? a with
    | none => simp [hl] at hU
    | some o =>
      obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hl
      simp only [hl, ho', Option.bind_eq_bind, Option.bind_some, hrel.1] at hU ⊢
      by_cases h1 : (o.rc == 1) = true
      · simp only [h1, ↓reduceIte] at hU ⊢
        cases hd : heapRcDecList hR.cells.length (hR.eraseCell a) o.objs with
        | none => simp [hd] at hU
        | some hD =>
          obtain ⟨hD', hd', HD⟩ := heapRcDecList_rel _ (heapRel_erase H hab) hrel.2.2.2 hd
          rw [← H.length_eq, hd']
          simp only [hd, Option.bind_some] at hU ⊢
          rw [all_wf_rel HD hobjs]
          by_cases hw : objs.all (valWellFormed hD) = true
          · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hU ⊢
            rw [hrel.2.2.1, valsRel_length hrel.2.2.2, valsRel_length hobjs]
            by_cases hc : (o.objs.length == objs.length &&
                o.scalars.map Prod.fst == scs.map Prod.fst) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hU ⊢
              obtain ⟨rfl, rfl⟩ := hU
              exact ⟨ρ, _, _, ⟨rfl, rfl⟩, aext_refl ρ, ⟨b, hab, rfl⟩,
                heapRel_write HD hab (Nat.le_refl 1) ⟨rfl, rfl, rfl, hobjs⟩⟩
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hU ⊢
              exact heapAlloc_rel' HD hobjs hU
          · simp [hw] at hU
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hU ⊢
        cases hd : heapRcDec hR (.ptr a) 1 with
        | none => simp [hd] at hU
        | some hD =>
          obtain ⟨hD', hd', HD⟩ := heapRcDec_rel H (v := .ptr a) (w := .ptr b) ⟨b, hab, rfl⟩ hd
          rw [hd']
          simp only [hd, Option.bind_some] at hU ⊢
          exact heapAlloc_rel' HD hobjs hU

end Rel

end LeanNative.Proofs.Passes.HeapRename
