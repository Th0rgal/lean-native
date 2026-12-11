import LeanNative.Proofs.Passes.OwnFused

/-!
# The `cases` case of `perceus_osim` (`LeanNative.Proofs.Passes.OwnCases6`)

The matched alternative binds the fields of the scrutinee's cell as borrowed projections of its
class (kind `3`) and its scalars as non-pointers (kind `1`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## Binding fields and scalars -/

theorem key_fresh {S S' : OSt} {x : VarId} {i : CInfo} (hf : fresh S x i = some S') {c : VarId}
    (hc : c ∈ keys S.2.1) : c ∈ keys S'.2.1 := by
  obtain ⟨-, rfl⟩ := fresh_eq hf
  exact List.mem_cons_of_mem _ hc

theorem finv_bindFields {R : List Val} {h : Heap} {c : VarId} {a0 : Addr} {o : HeapObj}
    (hlo : h.lookup? a0 = some o) :
    ∀ {S S' : OSt} {env : VarEnv} {xs : List VarId} {vs : List Val},
      FInv S R env h → bindFields S c xs = some S' → xs.length = vs.length → c ∈ keys S.2.1 →
      cv env c = .ptr a0 → (∀ v ∈ vs, v ∈ o.objs) →
      FInv S' R ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) env) h
  | S, S', env, [], vs, hF, hb, _, _, _, _ => by
    simp only [bindFields, Option.some.injEq] at hb; subst hb; simpa using hF
  | S, S', env, x :: xs, [], _, _, hl, _, _, _ => by simp at hl
  | S, S', env, x :: xs, v :: vs, hF, hb, hl, hck, hca, hvs => by
    unfold bindFields at hb
    split at hb
    · rename_i S1 hf
      have hxk := not_key_of_fresh hF.1 (fresh_eq hf).1
      have hcx : c ≠ x := fun e => hxk (e ▸ hck)
      have hv : v ∈ o.objs := hvs v List.mem_cons_self
      have hF1 := finv_fresh (v := v) hF hf (fun _ => hck)
        ⟨fun e => by rcases e with e | e <;> simp at e,
         fun _ => by rw [cv_bind_self]; exact hF.2.2.2.2.2.1 a0 o hlo v hv,
         fun e => by simp at e,
         fun _ _ a' ha' => ⟨a0, o, by rw [cv_bind_ne _ _ hcx]; exact hca, hlo,
           by rw [cv_bind_self] at ha'; rw [← ha']; exact hv⟩⟩
        (by simpa using hF.2.2.2.2.1)
      simp only [List.zip_cons_cons, List.foldl_cons]
      exact finv_bindFields hlo hF1 hb (by simpa using hl) (key_fresh hf hck)
        (by rw [cv_bind_ne _ _ hcx]; exact hca) (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    · cases hb

theorem finv_bindScalars {R : List Val} {h : Heap} :
    ∀ {S S' : OSt} {env : VarEnv} {xs : List (VarId × ScalarTy)} {vs : List Val},
      FInv S R env h → bindScalars S xs = some S' → xs.length = vs.length →
      (∀ v ∈ vs, ∀ a, v ≠ .ptr a) →
      FInv S' R (((xs.map Prod.fst).zip vs).foldl (fun e (x, v) => e.bind x v) env) h
  | S, S', env, [], vs, hF, hb, _, _ => by
    simp only [bindScalars, Option.some.injEq] at hb; subst hb; simpa using hF
  | S, S', env, _ :: _, [], _, _, hl, _ => by simp at hl
  | S, S', env, (x, s) :: xs, v :: vs, hF, hb, hl, hvs => by
    unfold bindScalars at hb
    split at hb
    · rename_i S1 hf
      have hF1 := finv_fresh (v := v) hF hf (fun e => absurd e (by decide))
        (kone_nonptr (hvs v List.mem_cons_self) (cv_bind_self _ _ _)) (by simpa using hF.2.2.2.2.1)
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      exact finv_bindScalars hF1 hb (by simpa using hl) (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    · cases hb

/-! ## The matched alternative on the reference side -/

/-- The fields' environment of a matched constructor alternative. -/
def fieldEnv (env : VarEnv) (ob : List VarId) (sb : List (VarId × ScalarTy)) (o : HeapObj) : VarEnv :=
  ((sb.map Prod.fst).zip (o.scalars.map fun (s, bv) => Val.word s (s.clamp bv))).foldl
    (fun e (x, v) => e.bind x v) ((ob.zip o.objs).foldl (fun e (x, v) => e.bind x v) env)

theorem matchCases_ref {sv : Val} {h : Heap} {env : VarEnv} :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {br : Code},
      matchCases sv h env alts d = some (env', br) →
      (d = some br ∧ env' = env) ∨ ∃ a ∈ alts, br = altBody a ∧
        ((env' = env ∧ ∀ tag ob sb body, a = .ctorAlt tag ob sb body → ob = [] ∧ sb = []) ∨
          ∃ tag ob sb body a0 o, a = .ctorAlt tag ob sb body ∧ sv = .ptr a0 ∧ h.lookup? a0 = some o ∧
            ob.length = o.objs.length ∧ sb.length = o.scalars.length ∧ env' = fieldEnv env ob sb o)
  | [], d, env', br, hM => by
    cases d with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM; exact .inl ⟨rfl, rfl⟩
  | .litAlt l body :: rest, d, env', br, hM => by
    simp only [matchCases] at hM
    split at hM
    · simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
      exact .inr ⟨_, List.mem_cons_self, rfl, .inl ⟨rfl, fun _ _ _ _ e => by cases e⟩⟩
    · rcases matchCases_ref hM with hd | ⟨a, ha, hb, hr⟩
      · exact .inl hd
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, hb, hr⟩
  | .ctorAlt tag ob sb body :: rest, d, env', br, hM => by
    have tail : matchCases sv h env rest d = some (env', br) →
        (d = some br ∧ env' = env) ∨ ∃ a ∈ .ctorAlt tag ob sb body :: rest, br = altBody a ∧
          ((env' = env ∧ ∀ tag ob sb body, a = .ctorAlt tag ob sb body → ob = [] ∧ sb = []) ∨
            ∃ tag ob sb body a0 o, a = .ctorAlt tag ob sb body ∧ sv = .ptr a0 ∧
              h.lookup? a0 = some o ∧ ob.length = o.objs.length ∧ sb.length = o.scalars.length ∧
              env' = fieldEnv env ob sb o) := fun hM => by
      rcases matchCases_ref hM with hd | ⟨a, ha, hb, hr⟩
      · exact .inl hd
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, hb, hr⟩
    simp only [matchCases] at hM
    split at hM
    · split at hM
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
        exact .inr ⟨_, List.mem_cons_self, rfl, .inl ⟨rfl, fun _ _ _ _ e => by
          cases e; exact ⟨hc.1.2, hc.2⟩⟩⟩
      · exact tail hM
    · rename_i a0
      split at hM
      · cases hM
      · rename_i o ho
        split at hM
        · split at hM
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
            exact .inr ⟨_, List.mem_cons_self, rfl, .inl ⟨rfl, fun _ _ _ _ e => by
              cases e; exact hc⟩⟩
          · split at hM
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              have hl2 := length_eq_of_beq hc.2
              simp only [List.length_map] at hl2
              exact .inr ⟨_, List.mem_cons_self, rfl, .inr ⟨tag, ob, sb, body, a0, o, rfl, rfl, ho, hc.1,
                hl2, rfl⟩⟩
            · cases hM
        · exact tail hM
    · cases hM

/-! ## Static extension by fresh binders -/

/-- `S2`, `env2` extend `S`, `env` by fresh binders. -/
def ExtE (S : OSt) (env : VarEnv) (S2 : OSt) (env2 : VarEnv) : Prop :=
  Older S S2 ∧ S2.2.2 = S.2.2 ∧ ∀ y, lk S.1 y ≠ none →
    lk S2.1 y = lk S.1 y ∧ varU S2 y = varU S y ∧ env2.lookup? y = env.lookup? y

theorem extE_trans {S1 S2 S3 : OSt} {e1 e2 e3 : VarEnv} (h12 : ExtE S1 e1 S2 e2) (h23 : ExtE S2 e2 S3 e3) :
    ExtE S1 e1 S3 e3 := by
  refine ⟨older_trans h12.1 h23.1, h23.2.1.trans h12.2.1, fun y hy => ?_⟩
  obtain ⟨a1, b1, c1⟩ := h12.2.2 y hy
  obtain ⟨a2, b2, c2⟩ := h23.2.2 y (by rw [a1]; exact hy)
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩

theorem lk_append_none {α : Type} {P L : List (VarId × α)} {x : VarId} (h : lk (P ++ L) x = none) :
    lk L x = none := by
  rw [lk_append] at h; split at h
  · cases h
  · exact h

theorem mem_keys_pairs {α : Type} {xs : List VarId} {f : VarId → α} {x : VarId}
    (h : x ∈ keys (xs.map fun y => (y, f y)).reverse) : x ∈ xs := by
  simpa [keys] using h

theorem lookup_foldl_agree {y : VarId} : ∀ {xs : List VarId} {vs : List Val} {env : VarEnv}, y ∉ xs →
    ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) env).lookup? y = env.lookup? y
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, v :: vs, env, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [lookup_foldl_agree h.2, lookup_bind, ifn h.1]

theorem extE_prefix {S S2 : OSt} {env env2 : VarEnv} (hW : SWF S) {P : List (VarId × VarId)} {Q : CList}
    (h1 : S2.1 = P ++ S.1) (h2 : S2.2.1 = Q ++ S.2.1) (h3 : S2.2.2 = S.2.2)
    (hP : ∀ x ∈ keys P, lk S.1 x = none) (hQ : ∀ c ∈ keys Q, lk S.1 c = none)
    (hE : ∀ y, lk S.1 y ≠ none → env2.lookup? y = env.lookup? y) : ExtE S env S2 env2 := by
  refine ⟨⟨⟨P, h1⟩, Q, S.2.1, h2, shp_refl _⟩, h3, fun y hy => ?_⟩
  have e1 : lk S2.1 y = lk S.1 y := by rw [h1, lk_append_right (fun hm => hy (hP y hm))]
  refine ⟨e1, ?_, hE y hy⟩
  unfold varU; rw [e1, h2]
  split
  · rename_i c hc
    have hck := hW.2.2.1 y c hc
    exact usableL_append _ (fun hm => by have := hQ c hm; rw [hW.2.1 c hck] at this; cases this)
  · rfl

theorem extE_bindFields {S S' : OSt} {par : VarId} {xs : List VarId} (hW : SWF S) (hp : par ∈ keys S.2.1)
    (hb : bindFields S par xs = some S') (env : VarEnv) (vs : List Val) :
    ExtE S env S' ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) env) ∧ ∀ x ∈ xs, lk S.1 x = none := by
  obtain ⟨e1, e2, e3, -, -, hn⟩ := bindFields_spec hW hp hb
  refine ⟨extE_prefix hW e1 e2 e3 (fun x hx => hn x (mem_keys_pairs hx))
    (fun x hx => hn x (mem_keys_pairs hx)) (fun y hy => lookup_foldl_agree (fun hm => hy (hn y hm))), hn⟩

theorem extE_bindScalars {S S' : OSt} {xs : List (VarId × ScalarTy)} (hW : SWF S)
    (hb : bindScalars S xs = some S') (env : VarEnv) (vs : List Val) :
    ExtE S env S' (((xs.map Prod.fst).zip vs).foldl (fun e (x, v) => e.bind x v) env) ∧
      ∀ x ∈ xs.map Prod.fst, lk S.1 x = none := by
  obtain ⟨e1, e2, e3, -, -, hn⟩ := bindScalars_spec hW hb
  have hn' : ∀ x ∈ xs.map Prod.fst, lk S.1 x = none := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hn q hq
  refine ⟨extE_prefix hW e1 e2 e3 (fun x hx => hn' x ?_) (fun x hx => hn' x ?_)
    (fun y hy => lookup_foldl_agree (fun hm => hy (hn' y hm))), hn'⟩
  · simpa [keys] using hx
  · simpa [keys] using hx

theorem mem_dead {S : OSt} {y : VarId} : y ∈ deadOf S ↔ lk S.1 y ≠ none ∧ varU S y = false := by
  constructor
  · intro hm
    refine ⟨fun hn => not_dead_of_unbound hn hm, ?_⟩
    cases hu : varU S y
    · rfl
    · exact absurd hm (not_dead_of_usable hu)
  · rintro ⟨hb, hu⟩
    exact Classical.byContradiction fun hd => by rw [varU_of_not_dead hd hb] at hu; cases hu

theorem dead_extE {S S2 : OSt} {env env2 : VarEnv} (hX : ExtE S env S2 env2) {y : VarId}
    (hy : y ∈ deadOf S) : y ∈ deadOf S2 := by
  obtain ⟨hb, hu⟩ := mem_dead.mp hy
  obtain ⟨e1, e2, -⟩ := hX.2.2 y hb
  exact mem_dead.mpr ⟨by rw [e1]; exact hb, by rw [e2]; exact hu⟩

theorem ojps_extE {sig : Sig} {rt : Bool} {ρ : AMap} {S S2 : OSt} {env env2 : VarEnv}
    {l1 l2 : List JPEntry} (hX : ExtE S env S2 env2) (hJ : OJpsRel sig rt ρ S env S S.2.2 l1 l2) :
    OJpsRel sig rt ρ S2 env2 S2 S2.2.2 l1 l2 := by
  rw [hX.2.1]
  refine ojps_transfer hX.1 (fun y hy => (hX.2.2 y hy).2.2) (fun y hy hu => ?_) (fun _ _ _ _ _ _ h => h) hJ
  rwa [(hX.2.2 y hy).2.1] at hu

end LeanNative.Proofs.Passes.Own
