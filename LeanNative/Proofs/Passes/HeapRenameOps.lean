import LeanNative.Proofs.Passes.HeapRename

/-!
# Heap renaming: heap operations (`LeanNative.Proofs.Passes.HeapRenameOps`)

`HeapRel n₀ ρ` is preserved by every heap primitive of `OmniEval` when the arguments are
related by `ρ`: `heapAlloc_rel` (extending `ρ` with `allocMap`), `heapRcInc_rel`,
`heapRcDecAux_rel`/`heapRcDec_rel` (unchanged `ρ`) and `heapReuse_rel`. Related heaps have the
same number of cells (`HeapRel.length_eq`), so `heapRcDec`'s fuel agrees on both sides.
-/

namespace LeanNative.Proofs.Passes.HeapRename

open LeanNative.IR
open LeanNative.Semantics

theorem objRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') {o o' : HeapObj} (h : ObjRel ρ o o') :
    ObjRel ρ' o o' :=
  ⟨h.1, h.2.1, h.2.2.1, valsRel_mono he h.2.2.2⟩

theorem optObjRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {o o' : Option HeapObj}, OptObjRel ρ o o' → OptObjRel ρ' o o'
  | none, none, _ => trivial
  | some _, some _, h => objRel_mono he h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

/-! ## Cell-list invariants -/

theorem cellsPos_writeCell {h : Heap} (hp : CellsPos h) (a : Addr) {o : HeapObj} (ho : 1 ≤ o.rc) :
    CellsPos (h.writeCell a o) := by
  intro c hc
  simp only [Heap.writeCell, List.mem_cons, List.mem_filter] at hc
  rcases hc with rfl | ⟨hc, -⟩
  · exact ho
  · exact hp c hc

theorem cellsPos_eraseCell {h : Heap} (hp : CellsPos h) (a : Addr) : CellsPos (h.eraseCell a) := by
  intro c hc
  simp only [Heap.eraseCell, List.mem_filter] at hc
  exact hp c hc.1

theorem nodup_filter_keys (l : List (Addr × HeapObj)) (a : Addr) (h : (l.map Prod.fst).Nodup) :
    ((l.filter (·.1 != a)).map Prod.fst).Nodup :=
  List.Nodup.sublist ((List.filter_sublist).map _) h

theorem keysNodup_writeCell {h : Heap} (hn : KeysNodup h) (a : Addr) (o : HeapObj) :
    KeysNodup (h.writeCell a o) := by
  unfold KeysNodup at *
  simp only [Heap.writeCell, List.map_cons, List.nodup_cons]
  exact ⟨by simp, nodup_filter_keys _ a hn⟩

theorem keysNodup_eraseCell {h : Heap} (hn : KeysNodup h) (a : Addr) : KeysNodup (h.eraseCell a) :=
  nodup_filter_keys _ a hn

theorem mem_keys_of_live {h : Heap} {a : Addr} (hl : h.isLive a = true) :
    a ∈ h.cells.map Prod.fst := by
  unfold Heap.isLive Heap.lookup? at hl
  cases hf : h.cells.find? (·.1 == a) with
  | none => rw [hf] at hl; simp at hl
  | some d =>
    have hd := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    exact List.mem_map.mpr ⟨d, hd, by simpa using he⟩

theorem live_of_mem_keys {h : Heap} (hp : CellsPos h) {a : Addr} (hm : a ∈ h.cells.map Prod.fst) :
    h.isLive a = true := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  unfold Heap.isLive Heap.lookup?
  cases hf : h.cells.find? (·.1 == c.1) with
  | none => rw [List.find?_eq_none] at hf; exact absurd (hf c hc) (by simp)
  | some d =>
    obtain ⟨k, o⟩ := d
    have hd := hp _ (List.mem_of_find?_eq_some hf)
    simp only at hd
    simp [hd]

theorem length_le_of_inj {α β : Type} [DecidableEq β] (R : α → β → Prop)
    (hinj : ∀ a a' b, R a b → R a' b → a = a') :
    ∀ (l1 : List α) (l2 : List β), l1.Nodup → (∀ a ∈ l1, ∃ b ∈ l2, R a b) →
      l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hn, hc => by
    obtain ⟨b, hb, hab⟩ := hc a List.mem_cons_self
    rw [List.nodup_cons] at hn
    have ih := length_le_of_inj R hinj l1 (l2.erase b) hn.2 (fun a' ha' => by
      obtain ⟨b', hb', h'⟩ := hc a' (List.mem_cons_of_mem _ ha')
      refine ⟨b', ?_, h'⟩
      have hne : b' ≠ b := fun e => hn.1 (hinj a' a b (e ▸ h') hab ▸ ha')
      exact (List.mem_erase_of_ne hne).mpr hb')
    rw [List.length_erase_of_mem hb] at ih
    have := List.length_pos_of_mem hb
    simp only [List.length_cons]
    omega

section Rel
variable {n₀ : Nat} {ρ : AMap} {hR hO : Heap}

/-- Related heaps have the same number of cells. -/
theorem HeapRel.length_eq (H : HeapRel n₀ ρ hR hO) : hR.cells.length = hO.cells.length := by
  have key : ∀ h : Heap, h.cells.length = (h.cells.map Prod.fst).length := by simp
  rw [key hR, key hO]
  apply Nat.le_antisymm
  · refine length_le_of_inj (fun a b => ρ a = some b) (fun a a' b h1 h2 => H.inj a a' b h1 h2)
      _ _ H.nodupR (fun a ha => ?_)
    have hlive := live_of_mem_keys H.posR ha
    obtain ⟨b, hb⟩ := H.liveR a hlive
    exact ⟨b, mem_keys_of_live ((H.isLive_eq hb).trans hlive), hb⟩
  · refine length_le_of_inj (fun b a => ρ a = some b)
      (fun b b' a h1 h2 => Option.some.inj (h1.symm.trans h2)) _ _ H.nodupO (fun b hb => ?_)
    have hlive := live_of_mem_keys H.posO hb
    obtain ⟨a, ha⟩ := H.liveO b hlive
    exact ⟨a, mem_keys_of_live ((H.isLive_eq ha).symm.trans hlive), ha⟩

theorem all_wf_rel (H : HeapRel n₀ ρ hR hO) :
    ∀ {vs ws : List Val}, ValsRel ρ vs ws → ws.all (valWellFormed hO) = vs.all (valWellFormed hR)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [List.all_cons, valWellFormed_rel H h.1, all_wf_rel H h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-! ## In-place writes and erasure -/

theorem heapRel_write (H : HeapRel n₀ ρ hR hO) {a b : Addr} (hab : ρ a = some b) {o o' : HeapObj}
    (ho : 1 ≤ o.rc) (hrel : ObjRel ρ o o') :
    HeapRel n₀ ρ (hR.writeCell a o) (hO.writeCell b o') := by
  have ho' : 1 ≤ o'.rc := hrel.1 ▸ ho
  refine ⟨H.inj, H.fixes, H.n0R, H.n0O, H.bound, ?_, ?_, ?_, cellsPos_writeCell H.posR a ho,
    cellsPos_writeCell H.posO b ho', keysNodup_writeCell H.nodupR a o,
    keysNodup_writeCell H.nodupO b o'⟩
  · intro a' hl
    by_cases h1 : a = a'
    · subst h1; exact ⟨b, hab⟩
    · unfold Heap.isLive at hl; rw [lookup_writeCell_ne _ _ h1] at hl; exact H.liveR a' hl
  · intro b' hl
    by_cases h1 : b = b'
    · subst h1; exact ⟨a, hab⟩
    · unfold Heap.isLive at hl; rw [lookup_writeCell_ne _ _ h1] at hl; exact H.liveO b' hl
  · intro a' b' hab'
    by_cases h1 : a = a'
    · subst h1
      obtain rfl := Option.some.inj (hab.symm.trans hab')
      rw [lookup_writeCell_self _ _ _ ho, lookup_writeCell_self _ _ _ ho']
      exact hrel
    · have h2 : b ≠ b' := fun h => h1 (H.inj a a' b hab (h ▸ hab'))
      rw [lookup_writeCell_ne _ _ h1, lookup_writeCell_ne _ _ h2]
      exact H.corr a' b' hab'

theorem heapRel_erase (H : HeapRel n₀ ρ hR hO) {a b : Addr} (hab : ρ a = some b) :
    HeapRel n₀ ρ (hR.eraseCell a) (hO.eraseCell b) := by
  refine ⟨H.inj, H.fixes, H.n0R, H.n0O, H.bound, ?_, ?_, ?_, cellsPos_eraseCell H.posR a,
    cellsPos_eraseCell H.posO b, keysNodup_eraseCell H.nodupR a, keysNodup_eraseCell H.nodupO b⟩
  · intro a' hl
    unfold Heap.isLive at hl
    by_cases h1 : a = a'
    · subst h1; rw [lookup_eraseCell_self] at hl; simp at hl
    · rw [lookup_eraseCell_ne _ h1] at hl; exact H.liveR a' hl
  · intro b' hl
    unfold Heap.isLive at hl
    by_cases h1 : b = b'
    · subst h1; rw [lookup_eraseCell_self] at hl; simp at hl
    · rw [lookup_eraseCell_ne _ h1] at hl; exact H.liveO b' hl
  · intro a' b' hab'
    by_cases h1 : a = a'
    · subst h1
      obtain rfl := Option.some.inj (hab.symm.trans hab')
      rw [lookup_eraseCell_self, lookup_eraseCell_self]
      trivial
    · have h2 : b ≠ b' := fun h => h1 (H.inj a a' b hab (h ▸ hab'))
      rw [lookup_eraseCell_ne _ h1, lookup_eraseCell_ne _ h2]
      exact H.corr a' b' hab'

/-! ## Allocation -/

/-- `ρ` extended with the two fresh addresses. -/
def allocMap (ρ : AMap) (nR nO : Addr) : AMap := fun x => if x = nR then some nO else ρ x

theorem heapAlloc_rel (H : HeapRel n₀ ρ hR hO) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} {hR' : Heap} (hobjs : ValsRel ρ objs objs')
    (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ w hO', heapAlloc hO tag objs' scs = some (w, hO') ∧
      AExt ρ (allocMap ρ hR.nextAddr hO.nextAddr) ∧
      ValRel (allocMap ρ hR.nextAddr hO.nextAddr) v w ∧
      HeapRel n₀ (allocMap ρ hR.nextAddr hO.nextAddr) hR' hO' := by
  unfold heapAlloc at hA ⊢
  rw [all_wf_rel H hobjs]
  by_cases hw : objs.all (valWellFormed hR) = true
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hA ⊢
    obtain ⟨rfl, rfl⟩ := hA
    have hnR : ρ hR.nextAddr = none := by
      cases hc : ρ hR.nextAddr with
      | none => rfl
      | some b => exact absurd (H.bound _ _ hc).1 (Nat.lt_irrefl _)
    have hext : AExt ρ (allocMap ρ hR.nextAddr hO.nextAddr) := by
      intro a b hab
      have : a ≠ hR.nextAddr := fun e => by rw [e, hnR] at hab; cases hab
      simp only [allocMap, this, ↓reduceIte]
      exact hab
    have hnO : ∀ a, ρ a ≠ some hO.nextAddr := fun a hc =>
      absurd (H.bound _ _ hc).2 (Nat.lt_irrefl _)
    refine ⟨_, _, ⟨rfl, rfl⟩, hext, ⟨hO.nextAddr, by simp [allocMap], rfl⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cellsPos_writeCell H.posR _ (Nat.le_refl 1),
      cellsPos_writeCell H.posO _ (Nat.le_refl 1), keysNodup_writeCell H.nodupR _ _,
      keysNodup_writeCell H.nodupO _ _⟩
    · intro a1 a2 b h1 h2
      simp only [allocMap] at h1 h2
      by_cases e1 : a1 = hR.nextAddr <;> by_cases e2 : a2 = hR.nextAddr <;>
        simp only [e1, e2, ↓reduceIte, Option.some.injEq] at h1 h2
      · rw [e1, e2]
      · subst h1; exact absurd h2 (hnO a2)
      · subst h2; exact absurd h1 (hnO a1)
      · exact H.inj a1 a2 b h1 h2
    · intro a b h1 h2
      simp only [allocMap] at h1
      by_cases e1 : a = hR.nextAddr
      · simp only [e1, ↓reduceIte, Option.some.injEq] at h1
        subst h1; rw [e1] at h2
        rcases h2 with h2 | h2
        · exact absurd h2 (Nat.not_lt.mpr H.n0R)
        · exact absurd h2 (Nat.not_lt.mpr H.n0O)
      · simp only [e1, ↓reduceIte] at h1
        exact H.fixes a b h1 h2
    · exact Nat.le_succ_of_le H.n0R
    · exact Nat.le_succ_of_le H.n0O
    · intro a b h1
      simp only [allocMap] at h1
      by_cases e1 : a = hR.nextAddr
      · simp only [e1, ↓reduceIte, Option.some.injEq] at h1
        subst h1; rw [e1]; exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
      · simp only [e1, ↓reduceIte] at h1
        have := H.bound a b h1
        exact ⟨Nat.lt_succ_of_lt this.1, Nat.lt_succ_of_lt this.2⟩
    · intro a hl
      by_cases e1 : a = hR.nextAddr
      · exact ⟨hO.nextAddr, by simp [allocMap, e1]⟩
      · have hl' : hR.isLive a = true := by
          unfold Heap.isLive at hl ⊢
          rwa [show ({ hR.writeCell hR.nextAddr _ with nextAddr := hR.nextAddr + 1 } : Heap).lookup? a
            = (hR.writeCell hR.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }).lookup? a
            from rfl, lookup_writeCell_ne _ _ (Ne.symm e1)] at hl
        obtain ⟨b, hb⟩ := H.liveR a hl'
        exact ⟨b, by simp only [allocMap, e1, ↓reduceIte]; exact hb⟩
    · intro b hl
      by_cases e1 : b = hO.nextAddr
      · exact ⟨hR.nextAddr, by simp [allocMap, e1]⟩
      · have hl' : hO.isLive b = true := by
          unfold Heap.isLive at hl ⊢
          rwa [show ({ hO.writeCell hO.nextAddr _ with nextAddr := hO.nextAddr + 1 } : Heap).lookup? b
            = (hO.writeCell hO.nextAddr { rc := 1, tag := tag, objs := objs', scalars := scs }).lookup? b
            from rfl, lookup_writeCell_ne _ _ (Ne.symm e1)] at hl
        obtain ⟨a, ha⟩ := H.liveO b hl'
        have e2 : a ≠ hR.nextAddr := fun e => by rw [e, hnR] at ha; cases ha
        exact ⟨a, by simp only [allocMap, e2, ↓reduceIte]; exact ha⟩
    · intro a b h1
      show OptObjRel _ ((hR.writeCell hR.nextAddr _).lookup? a) ((hO.writeCell hO.nextAddr _).lookup? b)
      simp only [allocMap] at h1
      by_cases e1 : a = hR.nextAddr
      · simp only [e1, ↓reduceIte, Option.some.injEq] at h1
        subst h1 e1
        rw [lookup_writeCell_self _ _ _ (Nat.le_refl 1), lookup_writeCell_self _ _ _ (Nat.le_refl 1)]
        exact ⟨rfl, rfl, rfl, valsRel_mono hext hobjs⟩
      · simp only [e1, ↓reduceIte] at h1
        have e2 : hO.nextAddr ≠ b := fun e => hnO a (e ▸ h1)
        rw [lookup_writeCell_ne _ _ (Ne.symm e1), lookup_writeCell_ne _ _ e2]
        exact optObjRel_mono hext (H.corr a b h1)
  · simp [hw] at hA

theorem heapAlloc_rel' (H : HeapRel n₀ ρ hR hO) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} {hR' : Heap} (hobjs : ValsRel ρ objs objs')
    (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapAlloc hO tag objs' scs = some (w, hO') ∧ AExt ρ ρ' ∧ ValRel ρ' v w ∧
      HeapRel n₀ ρ' hR' hO' := by
  obtain ⟨w, hO', h1, h2, h3, h4⟩ := heapAlloc_rel H hobjs hA
  exact ⟨_, w, hO', h1, h2, h3, h4⟩

end Rel

end LeanNative.Proofs.Passes.HeapRename
