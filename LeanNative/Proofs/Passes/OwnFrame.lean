import LeanNative.Proofs.Passes.OwnStatic
import LeanNative.Proofs.Passes.OwnAdm
import LeanNative.Proofs.Passes.PerceusUniqStep

/-!
# The frame invariant (`LeanNative.Proofs.Passes.OwnFrame`)

The reference-side invariant of one frame of `perceus_osim`, for a static state `S`, a caller
credit `R`, a reference environment `env` and heap `h`:

* `RcInv h (R ++ FT S.2.1 env)`: the counts cover the caller's credit and this frame's tokens;
* `HeapShaped h`: heap fields are pointers or immediates;
* `KindL`: per class, kind `1` and `4` values are not pointers, other values are object-shaped,
  stable (`2`) pointers are reachable from `R`, and a derived (`3`) pointer with a usable parent is a
  field of the parent's live cell.

The key consequence is `usable_reach`: the value of a usable class is reachable from
`R ++ FT S.2.1 env`. Heap steps that preserve every cell reachable from the remaining tokens keep
the invariant (`kindL_transport`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

/-- Heap fields are pointers or immediates. -/
def HeapShaped (h : Heap) : Prop := ∀ c o, h.lookup? c = some o → ∀ v ∈ o.objs, ObjShaped v

/-- The invariant of one class `(c, k, p)`, given the classes `rest` older than it. -/
def KOne (R : List Val) (h : Heap) (env : VarEnv) (rest : CList) (c : VarId) (k : Nat) (p : VarId) :
    Prop :=
  ((k = 1 ∨ k = 4) → ∀ a, cv env c ≠ .ptr a) ∧ (k ≠ 1 → ObjShaped (cv env c)) ∧
    (k = 2 → ∀ a, cv env c = .ptr a → Reach R h a) ∧
    (k = 3 → usableL rest p = true → ∀ a, cv env c = .ptr a →
      ∃ b o, cv env p = .ptr b ∧ h.lookup? b = some o ∧ Val.ptr a ∈ o.objs)

/-- `KOne` for every class. -/
def KindL (R : List Val) (h : Heap) (env : VarEnv) : CList → Prop
  | [] => True
  | (c, _, k, p) :: rest => KOne R h env rest c k p ∧ KindL R h env rest

theorem pc_FT_mem {env : VarEnv} (a : Addr) : ∀ {I : CList} {e : VarId × CInfo}, e ∈ I →
    pc a (List.replicate e.2.1 (cv env e.1)) ≤ pc a (FT I env)
  | e' :: I, e, hm => by
    rw [FT_cons, pc_append]
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := pc_FT_mem (env := env) a hm; omega

theorem reach_append_right {R T : List Val} {h : Heap} {a : Addr} (hr : Reach T h a) : Reach (R ++ T) h a :=
  reach_mono (fun b hb => by rw [pc_append]; omega) hr

theorem reach_append_left {R T : List Val} {h : Heap} {a : Addr} (hr : Reach R h a) : Reach (R ++ T) h a :=
  reach_mono (fun b hb => by rw [pc_append]; omega) hr

theorem reach_field {T : List Val} {h : Heap} {b a : Addr} {o : HeapObj} (hr : Reach T h b)
    (hl : h.lookup? b = some o) (hm : Val.ptr a ∈ o.objs) : Reach T h a := by
  obtain ⟨k, hk⟩ := hr
  exact ⟨k + 1, Or.inr ⟨b, o, hl, hm, hk⟩⟩

theorem reach_of_pc {T : List Val} {h : Heap} {a : Addr} (hp : 0 < pc a T) : Reach T h a := ⟨0, hp⟩

/-- **Usable values are reachable** from the credit and the frame's tokens. -/
theorem usable_reach {R : List Val} {h : Heap} {env : VarEnv} {I0 : CList} :
    ∀ {I : CList}, (∀ e ∈ I, e ∈ I0) → KindL R h env I → ∀ {c : VarId}, usableL I c = true →
      ∀ a, cv env c = .ptr a → Reach (R ++ FT I0 env) h a
  | [], _, _, _, hu, _, _ => by simp [usableL] at hu
  | (c', t, k, p) :: rest, hsub, ⟨hK, hKr⟩, c, hu, a, ha => by
    have hsub' : ∀ e ∈ rest, e ∈ I0 := fun e he => hsub e (List.mem_cons_of_mem _ he)
    unfold usableL at hu
    by_cases hc : (c' == c) = true
    · rw [ifp hc] at hu
      have hc' : c' = c := by simpa using hc
      subst hc'
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true] at hu
      rcases hu with ((((ht | h1) | h2) | h4) | ⟨h3, hp⟩)
      · have := pc_FT_mem (env := env) a (hsub _ List.mem_cons_self)
        simp only [pc_replicate, ha, ↓reduceIte] at this
        exact reach_append_right (reach_of_pc (by omega))
      · exact absurd ha (hK.1 (Or.inl h1) a)
      · exact reach_append_left (hK.2.2.1 h2 a ha)
      · exact absurd ha (hK.1 (Or.inr h4) a)
      · obtain ⟨b, o, hb, hl, hm⟩ := hK.2.2.2 h3 hp a ha
        exact reach_field (usable_reach hsub' hKr hp b hb) hl hm
    · rw [ifn hc] at hu
      exact usable_reach hsub' hKr hu a ha

theorem usable_reach' {R : List Val} {h : Heap} {env : VarEnv} {I : CList} (hK : KindL R h env I)
    {c : VarId} (hu : usableL I c = true) (a : Addr) (ha : cv env c = .ptr a) :
    Reach (R ++ FT I env) h a :=
  usable_reach (fun _ he => he) hK hu a ha

/-! ## Transport along heap steps -/

/-- If every cell reachable from the credit and the tokens survives, `KindL` survives. -/
theorem kindL_transport {R : List Val} {h h' : Heap} {env : VarEnv} {I0 : CList}
    (hK0 : KindL R h env I0) (hP : Pres (R ++ FT I0 env) h h') :
    ∀ {I : CList}, (∀ e ∈ I, e ∈ I0) → KindL R h env I → KindL R h' env I
  | [], _, _ => trivial
  | (c, t, k, p) :: rest, hsub, ⟨⟨k1, k2, k3, k4⟩, hKr⟩ => by
    have hsub' : ∀ e ∈ rest, e ∈ I0 := fun e he => hsub e (List.mem_cons_of_mem _ he)
    refine ⟨⟨k1, k2, fun h2 a ha => ?_, fun h3 hp a ha => ?_⟩, kindL_transport hK0 hP hsub' hKr⟩
    · have hr := k3 h2 a ha
      exact reach_transport hP (fun b hb => by rw [pc_append]; omega) hr
    · obtain ⟨b, o, hb, hl, hm⟩ := k4 h3 hp a ha
      have hr := usable_reach hsub' hKr hp b hb
      obtain ⟨o1, o', hl1, hl', he, -, -⟩ := hP b hr
      rw [hl] at hl1; cases hl1
      exact ⟨b, o', hb, hl', he ▸ hm⟩

/-! ## Token changes -/

/-- Fewer tokens: every usable class stays usable in the bigger list, so `KindL` transfers. -/
theorem kindL_tokLe {R : List Val} {h : Heap} {env : VarEnv} :
    ∀ {I I' : CList}, TokLe I' I → KindL R h env I → KindL R h env I'
  | [], [], _, hK => hK
  | (c, t, k, p) :: rest, (c', t', k', p') :: rest', ⟨e1, e2, _, e4⟩, ⟨⟨k1, k2, k3, k4⟩, hKr⟩ => by
    simp only at e1 e2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2; subst e1
    exact ⟨⟨k1, k2, k3, fun h3 hp => k4 h3 (usableL_mono e4 hp)⟩, kindL_tokLe e4 hKr⟩

/-- Adding tokens to a usable class makes no other class usable. -/
theorem usable_setTok_up {c : VarId} {t' : Nat} : ∀ {I : CList}, (keys I).Nodup → usableL I c = true →
    ∀ {x : VarId}, usableL (setTok I c t') x = true → usableL I x = true
  | [], _, _, _, hu => hu
  | (y, ty, ky, py) :: r, hn, hc, x, hu => by
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    have hs : setTok ((y, ty, ky, py) :: r) c t' =
        (if y == c then (y, t', ky, py) else (y, ty, ky, py)) :: setTok r c t' := rfl
    rw [hs] at hu
    by_cases hyc : y = c
    · subst hyc
      rw [setTok_of_not_mem t' hn.1] at hu
      simp only [beq_self_eq_true, ↓reduceIte] at hu
      unfold usableL at hu ⊢
      by_cases hyx : (y == x) = true
      · have : y = x := by simpa using hyx
        subst this; simpa [usableL] using hc
      · rw [ifn hyx] at hu ⊢; exact hu
    · have hyc' : (y == c) = false := by simpa using hyc
      simp only [hyc', Bool.false_eq_true, ↓reduceIte] at hu
      have hc' : usableL r c = true := by unfold usableL at hc; rwa [ifn (by simpa using hyc)] at hc
      unfold usableL at hu ⊢
      by_cases hyx : (y == x) = true
      · rw [ifp hyx] at hu ⊢
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hu ⊢
        rcases hu with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, usable_setTok_up hn.2 hc' h2⟩
      · rw [ifn hyx] at hu ⊢; exact usable_setTok_up hn.2 hc' hu

theorem kindL_setTok_up {R : List Val} {h : Heap} {env : VarEnv} {c : VarId} {t' : Nat} :
    ∀ {I : CList}, (keys I).Nodup → usableL I c = true → KindL R h env I → KindL R h env (setTok I c t')
  | [], _, _, hK => hK
  | (y, ty, ky, py) :: r, hn, hc, ⟨⟨k1, k2, k3, k4⟩, hKr⟩ => by
    have hn' := hn
    simp only [keys, List.map_cons, List.nodup_cons] at hn'
    have hs : setTok ((y, ty, ky, py) :: r) c t' =
        (if y == c then (y, t', ky, py) else (y, ty, ky, py)) :: setTok r c t' := rfl
    rw [hs]
    by_cases hyc : y = c
    · subst hyc
      rw [setTok_of_not_mem t' hn'.1]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨⟨k1, k2, k3, k4⟩, hKr⟩
    · have hyc' : (y == c) = false := by simpa using hyc
      simp only [hyc', Bool.false_eq_true, ↓reduceIte]
      have hc' : usableL r c = true := by unfold usableL at hc; rwa [ifn (by simpa using hyc)] at hc
      exact ⟨⟨k1, k2, k3, fun h3 hp => k4 h3 (usable_setTok_up hn'.2 hc' hp)⟩,
        kindL_setTok_up hn'.2 hc' hKr⟩

/-! ## Environment changes -/

theorem kindL_congr {R : List Val} {h : Heap} {env env' : VarEnv} {I0 : CList}
    (hc : ∀ c ∈ keys I0, cv env c = cv env' c) (hp : ∀ e ∈ I0, e.2.2.1 = 3 → e.2.2.2 ∈ keys I0) :
    ∀ {I : CList}, (∀ e ∈ I, e ∈ I0) → KindL R h env I → KindL R h env' I
  | [], _, hK => hK
  | (c, t, k, p) :: rest, hsub, ⟨⟨k1, k2, k3, k4⟩, hKr⟩ => by
    have hm := hsub _ List.mem_cons_self
    have hck : c ∈ keys I0 := List.mem_map.mpr ⟨_, hm, rfl⟩
    rw [hc c hck] at k1 k2 k3 k4
    refine ⟨⟨k1, k2, k3, fun h3 hu a ha => ?_⟩,
      kindL_congr hc hp (fun e he => hsub e (List.mem_cons_of_mem _ he)) hKr⟩
    rw [← hc p (hp _ hm h3)]
    exact k4 h3 hu a ha

theorem cv_bind_ne (env : VarEnv) {x c : VarId} (v : Val) (h : c ≠ x) : cv (env.bind x v) c = cv env c := by
  simp [cv, AiPccJoinProofs.lookup_bind, h]

theorem cv_bind_self (env : VarEnv) (x : VarId) (v : Val) : cv (env.bind x v) x = v := by
  simp [cv, AiPccJoinProofs.lookup_bind]

/-! ## Allocation -/

theorem not_key_next {h : Heap} (hp : CellsPos h) (hlive : ∀ a, h.isLive a = true → a < h.nextAddr) :
    h.nextAddr ∉ h.cells.map Prod.fst := fun hm =>
  Nat.lt_irrefl _ (hlive _ (HeapRename.live_of_mem_keys hp hm))

theorem refs_write_fresh {h : Heap} {N : Addr} (hN : N ∉ h.cells.map Prod.fst) (o : HeapObj) (c : Addr) :
    refs (h.writeCell N o) c = pc c o.objs + refs h c := by
  have hf : h.cells.filter (·.1 != N) = h.cells := by
    rw [List.filter_eq_self]; intro e he
    have : e.1 ≠ N := fun e' => hN (e' ▸ List.mem_map_of_mem he)
    simpa using this
  simp [refs, Heap.writeCell, refsL, hf]

theorem heapAlloc_cells {h h' : Heap} {objs : List Val} {tag : Nat} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) :
    v = .ptr h.nextAddr ∧ h'.nextAddr = h.nextAddr + 1 ∧
      (∀ c, h'.lookup? c = (h.writeCell h.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }).lookup? c) ∧
      (∀ c, refs h' c = refs (h.writeCell h.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }) c) ∧
      (∀ c, rcOf h' c = rcOf (h.writeCell h.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }) c) ∧
      h'.cells = (h.writeCell h.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }).cells := by
  obtain ⟨-, rfl, rfl⟩ := PerceusUniq.heapAlloc_eq hA
  exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- An allocation moves the field tokens into the new cell and adds one token for it. -/
theorem rcInv_alloc {h h' : Heap} {T objs : List Val} {tag : Nat} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hI : RcInv h (objs ++ T)) (hlive : ∀ a, h.isLive a = true → a < h.nextAddr)
    (hA : heapAlloc h tag objs scs = some (v, h')) :
    RcInv h' (v :: T) ∧ Pres (objs ++ T) h h' ∧ v = .ptr h.nextAddr ∧
      (∀ a, h'.isLive a = true → a < h'.nextAddr) := by
  obtain ⟨rfl, hnx, hlk, hrf, hrc, hcl⟩ := heapAlloc_cells hA
  have hN := not_key_next hI.1 hlive
  have hdead : rcOf h h.nextAddr = 0 := by
    cases hl : h.lookup? h.nextAddr with
    | none => simp [rcOf, hl]
    | some o => exact absurd (by simp [Heap.isLive, hl]) (fun e => Nat.lt_irrefl _ (hlive _ e))
  refine ⟨⟨?_, ?_, fun a => ?_⟩, fun c hc => ?_, rfl, fun a ha => ?_⟩
  · unfold CellsPos; rw [hcl]; exact HeapRename.cellsPos_writeCell hI.1 _ (Nat.le_refl 1)
  · unfold KeysNodup; rw [hcl]; exact HeapRename.keysNodup_writeCell hI.2.1 _ _
  · have hC := hI.2.2 a
    rw [hrf, hrc, refs_write_fresh hN]
    rw [pc_append] at hC
    simp only [pc]
    by_cases ha : h.nextAddr = a
    · subst ha
      rw [rcOf_write_self _ _ (Nat.le_refl 1)]
      rw [hdead] at hC; simp only [↓reduceIte]; omega
    · rw [rcOf_write_ne _ _ ha]; simp only [ha, ↓reduceIte]; omega
  · obtain ⟨o, ho⟩ := reach_live hI hc
    have hne : h.nextAddr ≠ c := fun e => Nat.lt_irrefl _ (e ▸ hlive c (by simp [Heap.isLive, ho]))
    exact ⟨o, o, ho, by rw [hlk, HeapRename.lookup_writeCell_ne _ _ hne]; exact ho, rfl, rfl, rfl⟩
  · rw [hnx]
    by_cases hna : h.nextAddr = a
    · subst hna; exact Nat.lt_succ_self _
    · have : h.isLive a = true := by
        simpa [Heap.isLive, hlk, HeapRename.lookup_writeCell_ne _ _ hna] using ha
      exact Nat.lt_succ_of_lt (hlive a this)

theorem heapShaped_alloc {h h' : Heap} {objs : List Val} {tag : Nat} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hS : HeapShaped h) (ho : ∀ u ∈ objs, ObjShaped u) (hA : heapAlloc h tag objs scs = some (v, h')) :
    HeapShaped h' := by
  obtain ⟨-, -, hlk, -⟩ := heapAlloc_cells hA
  intro c o hl u hu
  rw [hlk] at hl
  by_cases hc : h.nextAddr = c
  · subst hc
    rw [HeapRename.lookup_writeCell_self h h.nextAddr _ (Nat.le_refl 1)] at hl
    cases hl; exact ho u hu
  · rw [HeapRename.lookup_writeCell_ne _ _ hc] at hl; exact hS c o hl u hu

/-! ## Spending tokens -/

theorem rcInv_spend {R : List Val} {h : Heap} {env : VarEnv} {I : CList} (hI : RcInv h (R ++ FT I env))
    (hn : (keys I).Nodup) {c : VarId} {t : Nat} {i : Nat × VarId} (hl : lk I c = some (t, i)) {n : Nat}
    (hle : n ≤ t) : RcInv h (List.replicate n (cv env c) ++ (R ++ FT (setTok I c (t - n)) env)) :=
  rcInv_sub hI (fun a => by
    have := pc_FT_setTok (env := env) a hn hl (t - n)
    simp only [pc_append, pc_replicate] at this ⊢
    split <;> split at this <;> omega)

/-! ## Suffixes, credit, stability -/

theorem kindL_append_right {R : List Val} {h : Heap} {env : VarEnv} :
    ∀ {P I : CList}, KindL R h env (P ++ I) → KindL R h env I
  | [], _, hK => hK
  | (_, _, _, _) :: _, _, ⟨_, hK⟩ => kindL_append_right hK

theorem kindL_credit {R R' : List Val} {h : Heap} {env : VarEnv} (hR : ∀ a, Reach R h a → Reach R' h a) :
    ∀ {I : CList}, KindL R h env I → KindL R' h env I
  | [], hK => hK
  | (_, _, _, _) :: _, ⟨⟨k1, k2, k3, k4⟩, hK⟩ =>
    ⟨⟨k1, k2, fun h2 a ha => hR a (k3 h2 a ha), k4⟩, kindL_credit hR hK⟩

/-- Stable values are reachable from the credit alone. -/
theorem stable_reach {R : List Val} {h : Heap} {env : VarEnv} (hI : RcInv h R) :
    ∀ {I : CList}, KindL R h env I → ∀ {c : VarId}, stableL I c = true →
      ∀ a, cv env c = .ptr a → Reach R h a
  | [], _, _, hs, _, _ => by simp [stableL] at hs
  | (c', t, k, p) :: rest, ⟨hK, hKr⟩, c, hs, a, ha => by
    unfold stableL at hs
    by_cases hc : (c' == c) = true
    · rw [ifp hc] at hs
      have hc' : c' = c := by simpa using hc
      subst hc'
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
      rcases hs with ((h1 | h2) | h4) | ⟨h3, hp⟩
      · exact absurd ha (hK.1 (Or.inl h1) a)
      · exact hK.2.2.1 h2 a ha
      · exact absurd ha (hK.1 (Or.inr h4) a)
      · obtain ⟨b, o, hb, hl, hm⟩ := hK.2.2.2 h3 (usableL_of_stableL hp) a ha
        exact reach_field (stable_reach hI hKr hp b hb) hl hm
    · rw [ifn hc] at hs
      exact stable_reach hI hKr hs a ha

/-! ## Leftover tokens -/

/-- Pointwise leftover tokens of `J` over `I` (same shape). -/
def FTD (env : VarEnv) : CList → CList → List Val
  | (_, t, _) :: I, (c', t', _) :: J => List.replicate (t' - t) (cv env c') ++ FTD env I J
  | _, _ => []

theorem pc_FTD {env : VarEnv} (a : Addr) : ∀ {I J : CList}, TokLe I J →
    pc a (FT I env) + pc a (FTD env I J) = pc a (FT J env)
  | [], [], _ => by simp [FT, FTD, pc]
  | (c, t, i) :: I, (c', t', i') :: J, ⟨e1, _, e3, e4⟩ => by
    simp only at e1 e3; subst e1
    simp only [FTD, FT_cons, pc_append, pc_replicate]
    have := pc_FTD (env := env) a e4
    split <;> omega

end LeanNative.Proofs.Passes.Own
