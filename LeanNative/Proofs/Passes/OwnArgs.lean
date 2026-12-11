import LeanNative.Proofs.Passes.OwnFrame

/-!
# Token accounting of the checker's list operations (`LeanNative.Proofs.Passes.OwnArgs`)

`take`, `give`, `payArgs`, `takeAll` and `bindParams` move tokens between the frame and the
values they hand over; these lemmas account for every token with `pc`.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

theorem ty_ne_obj (t : LNIRType) : (t != .obj) = true ↔ t ≠ .obj := by cases t <;> simp <;> rfl

theorem ty_eq_obj (t : LNIRType) : (t == .obj) = true ↔ t = .obj := by cases t <;> simp <;> rfl

theorem ty_eq_obj_false (t : LNIRType) : (t == .obj) = false ↔ t ≠ .obj := by cases t <;> simp <;> rfl

theorem kone_of_mem {R : List Val} {h : Heap} {env : VarEnv} :
    ∀ {I : CList}, KindL R h env I → ∀ {c : VarId} {t k : Nat} {p : VarId}, (c, t, k, p) ∈ I →
      ((k = 1 ∨ k = 4) → ∀ a, cv env c ≠ .ptr a) ∧ (k ≠ 1 → ObjShaped (cv env c))
  | [], _, _, _, _, _, hm => absurd hm List.not_mem_nil
  | (_, _, _, _) :: _, ⟨hK, hKr⟩, _, _, _, _, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ⟨hK.1, hK.2.1⟩
    · exact kone_of_mem hKr hm

theorem kone_of_lk {R : List Val} {h : Heap} {env : VarEnv} {I : CList} (hK : KindL R h env I)
    {c : VarId} {t k : Nat} {p : VarId} (hl : lk I c = some (t, k, p)) :
    ((k = 1 ∨ k = 4) → ∀ a, cv env c ≠ .ptr a) ∧ (k ≠ 1 → ObjShaped (cv env c)) :=
  kone_of_mem hK (mem_of_lk hl)

theorem pc_nonptr {v : Val} (hv : ∀ a, v ≠ .ptr a) (a : Addr) (n : Nat) : pc a (List.replicate n v) = 0 := by
  rw [pc_replicate]; simp [hv a]

/-- `take` spends `n` copies of the class value (none for an immediate). -/
theorem take_spec {R : List Val} {h : Heap} {env : VarEnv} {S S' : OSt} {x : VarId} {n : Nat}
    (hW : SWF S) (hK : KindL R h env S.2.1) (hT : take S x n = some S') :
    ∃ c, lk S.1 x = some c ∧ S'.1 = S.1 ∧ S'.2.2 = S.2.2 ∧ SWF S' ∧ TokLe S'.2.1 S.2.1 ∧
      ObjShaped (cv env c) ∧
      ∀ a, pc a (FT S'.2.1 env) + pc a (List.replicate n (cv env c)) = pc a (FT S.2.1 env) := by
  obtain ⟨c, t, k, p, hc, hl, hk1, hcase⟩ := take_eq hT
  have hko := kone_of_lk hK hl
  refine ⟨c, hc, ?_⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨_, hle, rfl⟩
  · exact ⟨rfl, rfl, hW, tokLe_refl _, hko.2 (by decide), fun a => by
      rw [pc_nonptr (hko.1 (Or.inr rfl)) a n]; rfl⟩
  · refine ⟨rfl, rfl, swf_setTok hW c _, tokLe_setTok_le hW.1 hl (Nat.sub_le t n), hko.2 hk1, fun a => ?_⟩
    have := pc_FT_setTok (env := env) a hW.1 hl (t - n)
    simp only [pc_replicate] at this ⊢
    by_cases hv : cv env c = .ptr a
    · simp only [hv, ↓reduceIte] at this ⊢; omega
    · simp only [hv, ↓reduceIte] at this ⊢; omega

/-- `give` adds `n` copies of the class value (none for a non-pointer or an immediate). -/
theorem give_spec {R : List Val} {h : Heap} {env : VarEnv} {S S' : OSt} {x : VarId} {n : Nat}
    (hW : SWF S) (hK : KindL R h env S.2.1) (hu : varU S x = true) (hG : give S x n = some S') :
    ∃ c, lk S.1 x = some c ∧ S'.1 = S.1 ∧ S'.2.2 = S.2.2 ∧ SWF S' ∧ KindL R h env S'.2.1 ∧
      (∀ y, usableL S'.2.1 y = true → usableL S.2.1 y = true) ∧
      ∀ a, pc a (FT S'.2.1 env) = pc a (FT S.2.1 env) + pc a (List.replicate n (cv env c)) := by
  obtain ⟨c, t, k, p, hc, hl, hcase⟩ := give_eq hG
  have hko := kone_of_lk hK hl
  have huc : usableL S.2.1 c = true := by unfold varU at hu; rw [hc] at hu; exact hu
  refine ⟨c, hc, ?_⟩
  rcases hcase with ⟨hk, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨rfl, rfl, hW, hK, fun _ h => h, fun a => by rw [pc_nonptr (hko.1 hk) a n]; rfl⟩
  · refine ⟨rfl, rfl, swf_setTok hW c _, kindL_setTok_up hW.1 huc hK,
      fun y hy => usable_setTok_up hW.1 huc hy, fun a => ?_⟩
    have := pc_FT_setTok (env := env) a hW.1 hl (t + n)
    simp only [pc_replicate] at this ⊢
    by_cases hv : cv env c = .ptr a
    · simp only [hv, ↓reduceIte] at this ⊢; omega
    · simp only [hv, ↓reduceIte] at this ⊢; omega

theorem lk_shp : ∀ {I I' : CList}, Shp I I' → ∀ (c : VarId), (lk I c).map (·.2) = (lk I' c).map (·.2)
  | [], [], _, _ => rfl
  | (c1, t1, i1) :: r, (c2, t2, i2) :: r', ⟨e1, e2, e3⟩, c => by
    simp only at e1 e2; subst e1; subst e2
    rw [lk_cons, lk_cons]
    split
    · rfl
    · exact lk_shp e3 c

theorem varNonPtr_shp {S S' : OSt} (h1 : S'.1 = S.1) (h2 : Shp S'.2.1 S.2.1) (x : VarId) :
    varNonPtr S' x = varNonPtr S x := by
  unfold varNonPtr; rw [h1]
  split
  · rename_i c _
    have := lk_shp h2 c
    rcases ha : lk S'.2.1 c with _ | ⟨t, k, p⟩ <;> rcases hb : lk S.2.1 c with _ | ⟨t', k', p'⟩ <;>
      rw [ha, hb] at this <;> simp at this ⊢
    obtain ⟨rfl, rfl⟩ := this; rfl
  · rfl

/-- Owned argument values of a call or jump. -/
def ownedArgs : List Param → List Val → List Val
  | p :: ps, v :: vs => (if p.ty == .obj && !p.borrow then [v] else []) ++ ownedArgs ps vs
  | _, _ => []

/-- Class values agree with variable values. -/
def CV (S : OSt) (env : VarEnv) : Prop := ∀ x c, lk S.1 x = some c → ∃ v, env.lookup? x = some v ∧ cv env c = v

theorem payArgs_spec {R : List Val} {h : Heap} {env : VarEnv} :
    ∀ {S S1 : OSt} {ps : List Param} {xs : List VarId} {vs : List Val},
      SWF S → KindL R h env S.2.1 → CV S env → payArgs S ps xs = some S1 →
      xs.mapM env.lookup? = some vs →
      S1.1 = S.1 ∧ S1.2.2 = S.2.2 ∧ SWF S1 ∧ TokLe S1.2.1 S.2.1 ∧
        (∀ a, pc a (FT S1.2.1 env) + pc a (ownedArgs ps vs) = pc a (FT S.2.1 env)) ∧
        (∀ p v, (p, v) ∈ ps.zip vs → p.ty = .obj → p.borrow = false → ObjShaped v) ∧
        (∀ p x, (p, x) ∈ ps.zip xs → p.ty ≠ .obj → varNonPtr S x = true)
  | S, S1, [], [], vs, hW, _, _, hP, hm => by
    simp only [payArgs, Option.some.injEq] at hP; subst hP
    simp at hm; subst hm
    exact ⟨rfl, rfl, hW, tokLe_refl _, fun a => by simp [ownedArgs, pc], by simp, by simp⟩
  | S, S1, p :: ps, x :: xs, vs, hW, hK, hC, hP, hm => by
    obtain ⟨v, vs', hx, hxs, rfl⟩ := AiPccJoinProofs.mapM_cons_some hm
    unfold payArgs at hP
    by_cases hty : (p.ty != .obj) = true
    · rw [ifp hty] at hP
      split at hP
      · rename_i hnp
        obtain ⟨e1, e2, hW1, hT1, hpc, hsh, hnp'⟩ := payArgs_spec hW hK hC hP hxs
        have hne : p.ty ≠ .obj := (ty_ne_obj _).mp hty
        have hpo : (p.ty == .obj && !p.borrow) = false := by
          rw [(ty_eq_obj_false _).mpr hne]; rfl
        refine ⟨e1, e2, hW1, hT1, fun a => by simp only [ownedArgs, hpo]; simpa using hpc a,
          fun q u hq h1 h2 => ?_, fun q y hq hn => ?_⟩
        · rcases List.mem_cons.mp hq with e | hq
          · cases e; exact absurd h1 hne
          · exact hsh q u hq h1 h2
        · rcases List.mem_cons.mp hq with e | hq
          · cases e; exact hnp
          · exact hnp' q y hq hn
      · cases hP
    · rw [ifn hty] at hP
      have hobj : p.ty = .obj := Classical.byContradiction fun hn => hty ((ty_ne_obj _).mpr hn)
      by_cases hb : p.borrow = true
      · rw [ifp hb] at hP
        obtain ⟨e1, e2, hW1, hT1, hpc, hsh, hnp'⟩ := payArgs_spec hW hK hC hP hxs
        have hpo : (p.ty == .obj && !p.borrow) = false := by simp [hb]
        refine ⟨e1, e2, hW1, hT1, fun a => by simp only [ownedArgs, hpo]; simpa using hpc a,
          fun q u hq h1 h2 => ?_, fun q y hq hn => ?_⟩
        · rcases List.mem_cons.mp hq with e | hq
          · cases e; simp [hb] at h2
          · exact hsh q u hq h1 h2
        · rcases List.mem_cons.mp hq with e | hq
          · cases e; exact absurd hobj hn
          · exact hnp' q y hq hn
      · rw [ifn hb] at hP
        split at hP
        · rename_i S' hT
          obtain ⟨c, hc, f1, f2, hW', hT', hsh0, hpc0⟩ := take_spec hW hK hT
          obtain ⟨v', hv', hcv⟩ := hC x c hc
          rw [hx] at hv'; cases hv'
          have hK' := kindL_tokLe hT' hK
          have hC' : CV S' env := by rw [CV, f1]; exact hC
          obtain ⟨e1, e2, hW1, hT1, hpc, hsh, hnp'⟩ := payArgs_spec hW' hK' hC' hP hxs
          have hpo : (p.ty == .obj && !p.borrow) = true := by
            rw [(ty_eq_obj _).mpr hobj]; simpa using hb
          refine ⟨e1.trans f1, e2.trans f2, hW1, tokLe_trans hT1 hT', fun a => ?_,
            fun q u hq h1 h2 => ?_, fun q y hq hn => ?_⟩
          · simp only [ownedArgs, hpo, ↓reduceIte, pc_append]
            have h1 := hpc a; have h2 := hpc0 a
            rw [hcv, List.replicate_one] at h2
            have h3 : pc a [v] + pc a (ownedArgs ps vs') = pc a (v :: ownedArgs ps vs') := by
              rw [← pc_append]; rfl
            omega
          · rcases List.mem_cons.mp hq with e | hq
            · cases e; rw [← hcv]; exact hsh0
            · exact hsh q u hq h1 h2
          · rcases List.mem_cons.mp hq with e | hq
            · cases e; exact absurd hobj hn
            · rw [← varNonPtr_shp f1 (shp_of_tokLe hT')]; exact hnp' q y hq hn
        · cases hP
  | _, _, [], _ :: _, _, _, _, _, hP, _ => by simp [payArgs] at hP
  | _, _, _ :: _, [], _, _, _, _, hP, _ => by simp [payArgs] at hP

theorem takeAll_spec {R : List Val} {h : Heap} {env : VarEnv} :
    ∀ {S S1 : OSt} {xs : List VarId} {vs : List Val},
      SWF S → KindL R h env S.2.1 → CV S env → takeAll S xs = some S1 → xs.mapM env.lookup? = some vs →
      S1.1 = S.1 ∧ S1.2.2 = S.2.2 ∧ SWF S1 ∧ TokLe S1.2.1 S.2.1 ∧
        (∀ a, pc a (FT S1.2.1 env) + pc a vs = pc a (FT S.2.1 env)) ∧ (∀ v ∈ vs, ObjShaped v)
  | S, S1, [], vs, hW, _, _, hP, hm => by
    simp only [takeAll, Option.some.injEq] at hP; subst hP
    simp at hm; subst hm
    exact ⟨rfl, rfl, hW, tokLe_refl _, fun a => by simp [pc], by simp⟩
  | S, S1, x :: xs, vs, hW, hK, hC, hP, hm => by
    obtain ⟨v, vs', hx, hxs, rfl⟩ := AiPccJoinProofs.mapM_cons_some hm
    unfold takeAll at hP
    split at hP
    · rename_i S' hT
      obtain ⟨c, hc, f1, f2, hW', hT', hsh0, hpc0⟩ := take_spec hW hK hT
      obtain ⟨v', hv', hcv⟩ := hC x c hc
      rw [hx] at hv'; cases hv'
      have hC' : CV S' env := by rw [CV, f1]; exact hC
      obtain ⟨e1, e2, hW1, hT1, hpc, hsh⟩ := takeAll_spec hW' (kindL_tokLe hT' hK) hC' hP hxs
      refine ⟨e1.trans f1, e2.trans f2, hW1, tokLe_trans hT1 hT', fun a => ?_, fun u hu => ?_⟩
      · have h1 := hpc a; have h2 := hpc0 a
        rw [hcv, List.replicate_one] at h2
        have h3 : pc a (v :: vs') = pc a [v] + pc a vs' := by rw [← pc_append]; rfl
        omega
      · rcases List.mem_cons.mp hu with rfl | hu
        · rw [← hcv]; exact hsh0
        · exact hsh u hu
    · cases hP

/-- The class information of a parameter. -/
def pInfo (p : Param) : CInfo := if p.ty != .obj then (0, 1, 0) else if p.borrow then (0, 2, 0) else (1, 0, 0)

theorem pInfo_kind (p : Param) : (pInfo p).2.1 ≠ 3 := by
  unfold pInfo; split
  · simp
  · split <;> simp

theorem bindParams_spec : ∀ {S S' : OSt} {ps : List Param}, SWF S → bindParams S ps = some S' →
    S'.1 = (ps.map (fun p => (p.id, p.id))).reverse ++ S.1 ∧
      S'.2.1 = (ps.map (fun p => (p.id, pInfo p))).reverse ++ S.2.1 ∧ S'.2.2 = S.2.2 ∧ SWF S' ∧
      (ps.map (·.id)).Nodup ∧ ∀ p ∈ ps, lk S.1 p.id = none
  | S, S', [], hW, hb => by
    simp only [bindParams, Option.some.injEq] at hb; subst hb
    exact ⟨rfl, rfl, rfl, hW, List.nodup_nil, by simp⟩
  | S, S', p :: ps, hW, hb => by
    change (match fresh S p.id (pInfo p) with | some S' => bindParams S' ps | none => none) = some S' at hb
    split at hb
    · rename_i S1 hf
      have hW1 := swf_fresh hW hf (fun h3 => absurd h3 (pInfo_kind p))
      obtain ⟨hx, rfl⟩ := fresh_eq hf
      obtain ⟨e1, e2, e3, hW', hnd, hnone⟩ := bindParams_spec hW1 hb
      refine ⟨by rw [e1]; simp, by rw [e2]; simp [pInfo], e3, hW', ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
        have := hnone q hq
        rw [hqe, lk_cons] at this; simp at this
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hx
        · have := hnone q hq
          rw [lk_cons] at this
          split at this
          · cases this
          · exact this
    · cases hb

theorem bindFields_spec {par : VarId} : ∀ {S S' : OSt} {xs : List VarId}, SWF S → par ∈ keys S.2.1 →
    bindFields S par xs = some S' →
    S'.1 = (xs.map (fun x => (x, x))).reverse ++ S.1 ∧
      S'.2.1 = (xs.map (fun x => (x, ((0, 3, par) : CInfo)))).reverse ++ S.2.1 ∧ S'.2.2 = S.2.2 ∧ SWF S' ∧
      xs.Nodup ∧ ∀ x ∈ xs, lk S.1 x = none
  | S, S', [], hW, _, hb => by
    simp only [bindFields, Option.some.injEq] at hb; subst hb
    exact ⟨rfl, rfl, rfl, hW, List.nodup_nil, by simp⟩
  | S, S', x :: xs, hW, hp, hb => by
    unfold bindFields at hb
    split at hb
    · rename_i S1 hf
      have hW1 := swf_fresh hW hf (fun _ => hp)
      obtain ⟨hx, rfl⟩ := fresh_eq hf
      obtain ⟨e1, e2, e3, hW', hnd, hnone⟩ := bindFields_spec hW1 (List.mem_cons_of_mem _ hp) hb
      refine ⟨by rw [e1]; simp, by rw [e2]; simp, e3, hW', ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
        have := hnone x hm
        rw [lk_cons] at this; simp at this
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hx
        · have := hnone q hq
          rw [lk_cons] at this
          split at this
          · cases this
          · exact this
    · cases hb

theorem bindScalars_spec : ∀ {S S' : OSt} {xs : List (VarId × ScalarTy)}, SWF S →
    bindScalars S xs = some S' →
    S'.1 = (xs.map (fun x => (x.1, x.1))).reverse ++ S.1 ∧
      S'.2.1 = (xs.map (fun x => (x.1, ((0, 1, 0) : CInfo)))).reverse ++ S.2.1 ∧ S'.2.2 = S.2.2 ∧ SWF S' ∧
      (xs.map (·.1)).Nodup ∧ ∀ x ∈ xs, lk S.1 x.1 = none
  | S, S', [], hW, hb => by
    simp only [bindScalars, Option.some.injEq] at hb; subst hb
    exact ⟨rfl, rfl, rfl, hW, List.nodup_nil, by simp⟩
  | S, S', (x, sx) :: xs, hW, hb => by
    unfold bindScalars at hb
    split at hb
    · rename_i S1 hf
      have hW1 := swf_fresh hW hf (fun h3 => absurd h3 (by decide))
      obtain ⟨hx, rfl⟩ := fresh_eq hf
      obtain ⟨e1, e2, e3, hW', hnd, hnone⟩ := bindScalars_spec hW1 hb
      refine ⟨by rw [e1]; simp, by rw [e2]; simp, e3, hW', ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
        have := hnone q hq
        rw [hqe, lk_cons] at this; simp at this
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hx
        · have := hnone q hq
          rw [lk_cons] at this
          split at this
          · cases this
          · exact this
    · cases hb

end LeanNative.Proofs.Passes.Own
