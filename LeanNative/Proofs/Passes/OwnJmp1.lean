import LeanNative.Proofs.Passes.OwnJp

/-!
# Static and token accounting for the `jmp` case (`LeanNative.Proofs.Passes.OwnJmp1`)

At a jump the body starts from its defining state `Sd`, with the tokens of the classes it does not
need dropped (`restrict`). The jump covers the remaining tokens (`need`), so the restricted classes
are pointwise below the current ones (`tokLe_restrict_need`); every other token of the jumping
frame becomes the body's credit (`FTD`, `mem_FTD_restrict`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

theorem tokLe_split : ∀ {P I X : CList}, TokLe X (P ++ I) → ∃ P1 I1, X = P1 ++ I1 ∧ TokLe P1 P ∧ TokLe I1 I
  | [], I, X, h => ⟨[], X, rfl, trivial, h⟩
  | e :: P, I, x :: X, ⟨a1, a2, a3, a4⟩ => by
    obtain ⟨P1, I1, rfl, hP, hI⟩ := tokLe_split (P := P) a4
    exact ⟨x :: P1, I1, rfl, ⟨a1, a2, a3, hP⟩, hI⟩
  | _ :: _, _, [], h => h.elim

theorem keys_append {α : Type} (l1 l2 : List (VarId × α)) : keys (l1 ++ l2) = keys l1 ++ keys l2 := by
  simp [keys]

/-- The restricted classes are covered by the current tokens. -/
theorem tokLe_restrict_need (rel : List VarId) :
    ∀ {A B : CList}, Shp A B → (keys B).Nodup →
      (∀ e ∈ A, rel.contains e.1 = true → e.2.1 ≠ 0 → ∃ t i, lk B e.1 = some (t, i) ∧ e.2.1 ≤ t) →
      TokLe (A.map (fun e => if rel.contains e.1 then e else (e.1, 0, e.2.2))) B
  | [], [], _, _, _ => trivial
  | (c, t, i) :: A, (c', t', i') :: B, ⟨e1, e2, e3⟩, hn, hc => by
    simp only at e1 e2; subst e1; subst e2
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    have tail := tokLe_restrict_need rel e3 hn.2 (fun e he hr ht => by
      obtain ⟨t1, i1, hl, hle⟩ := hc e (List.mem_cons_of_mem _ he) hr ht
      have hne : c ≠ e.1 := fun h => hn.1 (by
        have hk := keys_shp e3; simp only [keys] at hk
        rw [h, ← hk]; exact List.mem_map.mpr ⟨e, he, rfl⟩)
      rw [lk_cons, ifn hne] at hl
      exact ⟨t1, i1, hl, hle⟩)
    simp only [List.map_cons]
    split
    · rename_i hr
      refine ⟨rfl, rfl, ?_, tail⟩
      by_cases ht : t = 0
      · simp [ht]
      · obtain ⟨t1, i1, hl, hle⟩ := hc _ List.mem_cons_self hr ht
        rw [lk_cons, ifp rfl] at hl
        cases hl; exact hle
    · exact ⟨rfl, rfl, Nat.zero_le _, tail⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- The body's credit holds every token of a class it does not need. -/
theorem mem_FTD_restrict {env : VarEnv} (rel : List VarId) {c : VarId} {t : Nat} {i : Nat × VarId}
    (hr : rel.contains c = false) (ht : t ≠ 0) :
    ∀ {A B : CList}, Shp A B → (c, t, i) ∈ B →
      cv env c ∈ FTD env (A.map (fun e => if rel.contains e.1 then e else (e.1, 0, e.2.2))) B
  | (c0, t0, i0) :: A, (c1, t1, i1) :: B, ⟨e1, _, e3⟩, hm => by
    simp only at e1; subst e1
    simp only [List.map_cons]
    rcases List.mem_cons.mp hm with he | hm
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [ifn (by rw [hr]; decide)]
      simp only [FTD, List.mem_append]
      exact .inl (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    · have := mem_FTD_restrict (env := env) rel hr ht e3 hm
      split <;> (simp only [FTD, List.mem_append]; exact .inr this)
  | [], [], _, hm => by simp at hm
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem mem_FT {env : VarEnv} {c : VarId} {t : Nat} {i : Nat × VarId} (ht : t ≠ 0) :
    ∀ {I : CList}, (c, t, i) ∈ I → cv env c ∈ FT I env
  | e :: I, hm => by
    rw [FT_cons, List.mem_append]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl (List.mem_replicate.mpr ⟨ht, rfl⟩)
    · exact .inr (mem_FT ht hm)

theorem swf_restrict {Sd : OSt} (hW : SWF Sd) (rel : List VarId) (J : List JEnt) :
    SWF (Sd.1, restrict Sd rel, J) := by
  have hk : keys (restrict Sd rel) = keys Sd.2.1 := keys_shp (shp_restrict _ _)
  refine ⟨?_, fun c hc => ?_, fun x c hx => ?_, fun e he h3 => ?_⟩
  · show (keys (restrict Sd rel)).Nodup; rw [hk]; exact hW.1
  · exact hW.2.1 c (by simpa [hk] using hc)
  · show c ∈ keys (restrict Sd rel); rw [hk]; exact hW.2.2.1 x c hx
  · show e.2.2.2 ∈ keys (restrict Sd rel)
    rw [hk]
    simp only [restrict, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    have e22 : (if rel.contains e0.1 then e0 else (e0.1, 0, e0.2.2)).2.2 = e0.2.2 := by split <;> rfl
    rw [e22] at h3 ⊢
    exact hW.2.2.2 e0 he0 h3

/-! ## Parameters -/

theorem bpl_length : ∀ {ps : List Param} {vs : List Val} {cap env' : VarEnv},
    bindParamList ps vs cap = some env' → ps.length = vs.length
  | [], [], _, _, _ => rfl
  | _ :: ps, _ :: vs, _, _, hb => by
    simp only [bindParamList] at hb; simp [bpl_length hb]
  | [], _ :: _, _, _, hb | _ :: _, [], _, _, hb => by simp [bindParamList] at hb

theorem bpl_notin {y : VarId} : ∀ {ps : List Param} {vs : List Val} {cap env' : VarEnv},
    bindParamList ps vs cap = some env' → y ∉ ps.map (·.id) → env'.lookup? y = cap.lookup? y
  | [], [], _, _, hb, _ => by simp only [bindParamList, Option.some.injEq] at hb; rw [hb]
  | p :: ps, v :: vs, cap, env', hb, hy => by
    simp only [List.map_cons, List.mem_cons, not_or] at hy
    simp only [bindParamList] at hb
    rw [bpl_notin hb hy.2, lookup_bind, ifn hy.1]
  | [], _ :: _, _, _, hb, _ | _ :: _, [], _, _, hb, _ => by simp [bindParamList] at hb

theorem bpl_mem : ∀ {ps : List Param} {vs : List Val} {cap env' : VarEnv},
    bindParamList ps vs cap = some env' → (ps.map (·.id)).Nodup → ∀ p v, (p, v) ∈ ps.zip vs →
      env'.lookup? p.id = some v
  | [], _, _, _, _, _, _, _, hm => by simp at hm
  | p :: ps, v :: vs, cap, env', hb, hn, q, u, hm => by
    simp only [bindParamList] at hb
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with he | hm
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      rw [bpl_notin hb hn.1, lookup_bind]; simp
    · exact bpl_mem hb hn.2 q u hm
  | _ :: _, [], _, _, hb, _, _, _, _ => by simp [bindParamList] at hb

theorem pc_FT_reverse {env : VarEnv} (a : Addr) : ∀ (L : CList), pc a (FT L.reverse env) = pc a (FT L env)
  | [] => rfl
  | e :: L => by
    rw [List.reverse_cons, FT_append, FT_cons, pc_append, pc_append, pc_FT_reverse a L]
    simp only [FT, List.flatMap_cons, List.flatMap_nil, pc_append] at *
    have : pc a ([] : List Val) = 0 := rfl
    omega

theorem pc_FT_params {env : VarEnv} (a : Addr) : ∀ {ps : List Param} {vs : List Val},
    (∀ p v, (p, v) ∈ ps.zip vs → cv env p.id = v) → ps.length = vs.length →
    pc a (FT (ps.map fun p => (p.id, pInfo p)) env) = pc a (ownedArgs ps vs)
  | [], [], _, _ => rfl
  | p :: ps, v :: vs, hv, hl => by
    simp only [List.map_cons, FT_cons, ownedArgs, pc_append]
    rw [pc_FT_params a (fun q u hm => hv q u (List.mem_cons_of_mem _ hm)) (by simpa using hl),
      hv p v List.mem_cons_self]
    unfold pInfo
    cases hb : p.borrow <;> cases ht : (p.ty == .obj) <;>
      simp [bne, ht, pc]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem kone_rest {R : List Val} {h : Heap} {env : VarEnv} {rest rest' : CList} {c : VarId} {k : Nat}
    {p : VarId} (hk : k ≠ 3) (hK : KOne R h env rest c k p) : KOne R h env rest' c k p :=
  ⟨hK.1, hK.2.1, hK.2.2.1, fun h3 => absurd h3 hk⟩

theorem kindL_append_left {R : List Val} {h : Heap} {env : VarEnv} {I : CList} (hI : KindL R h env I) :
    ∀ {P : CList}, (∀ e ∈ P, e.2.2.1 ≠ 3 ∧ KOne R h env [] e.1 e.2.2.1 e.2.2.2) → KindL R h env (P ++ I)
  | [], _ => hI
  | (c, t, k, p) :: P, hP => by
    have h1 := hP _ List.mem_cons_self
    exact ⟨kone_rest h1.1 h1.2, kindL_append_left hI (fun e he => hP e (List.mem_cons_of_mem _ he))⟩

theorem kone_param {R : List Val} {h : Heap} {env : VarEnv} {rest : CList} {p : Param} {v : Val}
    (hc : cv env p.id = v) (hs : p.ty ≠ .obj → ∀ a, v ≠ .ptr a) (ho : p.ty = .obj → ObjShaped v)
    (hb : p.ty = .obj → p.borrow = true → ∀ a, v = .ptr a → Reach R h a) :
    KOne R h env rest p.id (pInfo p).2.1 (pInfo p).2.2 := by
  subst hc
  unfold pInfo
  by_cases ht : p.ty = .obj
  · have hne : (p.ty != .obj) = false := by simp [bne, ht]; rfl
    rw [hne]
    cases hbb : p.borrow
    · exact ⟨fun e => by rcases e with e | e <;> simp at e, fun _ => ho ht, fun e => by simp at e,
        fun e => by simp at e⟩
    · exact ⟨fun e => by rcases e with e | e <;> simp at e, fun _ => ho ht, fun _ => hb ht hbb,
        fun e => by simp at e⟩
  · have hne : (p.ty != .obj) = true := (ty_ne_obj p.ty).mpr ht
    rw [hne]
    exact ⟨fun _ => hs ht, fun e => absurd rfl e, fun e => by simp at e, fun e => by simp at e⟩

end LeanNative.Proofs.Passes.Own
