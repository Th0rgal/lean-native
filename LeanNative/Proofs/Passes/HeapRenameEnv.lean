import LeanNative.Proofs.Passes.HeapRename

/-!
# Heap renaming: environments, guards and pattern matching (`LeanNative.Proofs.Passes.HeapRenameEnv`)

Congruences of `EnvRel ρ D` for binding (`envRel_bind`, `envRel_bind_dead`), argument reads
(`mapM_rel`, `scalars_rel`), parameter binding (`bindParamList_rel`), guards (`evalGuard_rel`)
and `matchCases` over alternatives with the same patterns (`matchCases_rel`). The last one is
used both for unchanged code and for passes that rewrite only the alternative bodies.
-/

namespace LeanNative.Proofs.Passes.HeapRename

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

variable {ρ : AMap}

/-! ## Binding -/

theorem envRel_bind {D : List VarId} {envR envO : VarEnv} (x : VarId) {v w : Val} (hv : ValRel ρ v w)
    (h : EnvRel ρ D envR envO) : EnvRel ρ (D.filter (· != x)) (envR.bind x v) (envO.bind x w) := by
  intro y hy
  rw [lookup_bind, lookup_bind]
  by_cases hyx : y = x
  · simp only [hyx, ↓reduceIte]; exact hv
  · simp only [hyx, ↓reduceIte]
    exact h y fun hm => hy (List.mem_filter.mpr ⟨hm, by simp [hyx]⟩)

theorem envRel_bind' {D : List VarId} {envR envO : VarEnv} (x : VarId) {v w : Val} (hv : ValRel ρ v w)
    (h : EnvRel ρ D envR envO) : EnvRel ρ D (envR.bind x v) (envO.bind x w) :=
  envRel_mono (aext_refl ρ) (fun _ hm => (List.mem_filter.mp hm).1) (envRel_bind x hv h)

/-- Binding a variable only on the reference side makes it dead. -/
theorem envRel_bind_dead {D : List VarId} {envR envO : VarEnv} (x : VarId) (v : Val)
    (h : EnvRel ρ D envR envO) : EnvRel ρ (x :: D) (envR.bind x v) envO := by
  intro y hy
  have hyx : y ≠ x := fun he => hy (he ▸ List.mem_cons_self)
  rw [lookup_bind]
  simp only [hyx, ↓reduceIte]
  exact h y fun hm => hy (List.mem_cons_of_mem _ hm)

theorem envRel_lookup {D : List VarId} {envR envO : VarEnv} (h : EnvRel ρ D envR envO) {x : VarId}
    (hx : x ∉ D) {v : Val} (hl : envR.lookup? x = some v) :
    ∃ w, envO.lookup? x = some w ∧ ValRel ρ v w := by
  have := h x hx
  rw [hl] at this
  revert this
  cases envO.lookup? x with
  | none => intro h; exact h.elim
  | some w => intro h; exact ⟨w, rfl, h⟩

theorem mapM_rel {D : List VarId} {envR envO : VarEnv} (h : EnvRel ρ D envR envO) :
    ∀ {xs : List VarId} {vs : List Val}, (∀ x ∈ xs, x ∉ D) → xs.mapM envR.lookup? = some vs →
      ∃ ws, xs.mapM envO.lookup? = some ws ∧ ValsRel ρ vs ws
  | [], vs, _, hm => by simp at hm; subst hm; exact ⟨[], rfl, trivial⟩
  | x :: xs, vs, hx, hm => by
    obtain ⟨v, vs', hv, hr, rfl⟩ := mapM_cons_some hm
    obtain ⟨w, hw, hvw⟩ := envRel_lookup h (hx x List.mem_cons_self) hv
    obtain ⟨ws, hws, hrel⟩ := mapM_rel h (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hr
    exact ⟨w :: ws, by simp [List.mapM_cons, hw, hws], hvw, hrel⟩

theorem mapM_some_mono {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ r, f x = some r → g x = some r) →
      xs.mapM f = some ys → xs.mapM g = some ys
  | [], _, _, h => h
  | x :: xs, ys, hfg, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨r, hr, rs, hrs, he⟩ := h
    exact ⟨r, hfg x List.mem_cons_self r hr, rs,
      mapM_some_mono (fun y hy => hfg y (List.mem_cons_of_mem _ hy)) hrs, he⟩

/-- The scalar-field reader of `alloc`/`reuse`. -/
def scRead (env : VarEnv) : VarId × ScalarTy → Option (ScalarTy × BitVec 64) :=
  fun (x, s) => do
    match ← env.lookup? x with
    | .word s' bv => if s == s' then some (s, s.clamp bv) else none
    | _ => none

theorem scalars_rel {D : List VarId} {envR envO : VarEnv} (h : EnvRel ρ D envR envO)
    {scs : List (VarId × ScalarTy)} {sp : List (ScalarTy × BitVec 64)} (hx : ∀ p ∈ scs, p.1 ∉ D)
    (hs : scs.mapM (scRead envR) = some sp) : scs.mapM (scRead envO) = some sp := by
  refine mapM_some_mono (fun p hp r hr => ?_) hs
  rcases p with ⟨x, s⟩
  simp only [scRead, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
  obtain ⟨v, hv, hr⟩ := hr
  obtain ⟨w, hw, hvw⟩ := envRel_lookup h (hx _ hp) hv
  refine ⟨w, hw, ?_⟩
  rcases valRel_cases hvw with ⟨a, b, rfl, -, -⟩ | ⟨rfl, -⟩
  · exact absurd hr (by simp)
  · exact hr

theorem bindParamList_rel {D : List VarId} :
    ∀ {ps : List Param} {vs ws : List Val} {envR envO envR' : VarEnv}, ValsRel ρ vs ws →
      EnvRel ρ D envR envO → bindParamList ps vs envR = some envR' →
      ∃ envO', bindParamList ps ws envO = some envO' ∧
        EnvRel ρ (D.filter fun x => !(ps.map (·.id)).contains x) envR' envO'
  | [], [], [], _, _, _, _, h, hb => by
    simp [bindParamList] at hb; subst hb
    have hD : ∀ l : List VarId, l.filter (fun _ => true) = l := fun l => by
      induction l <;> simp_all
    refine ⟨_, rfl, ?_⟩
    simp only [List.map_nil, List.contains_nil, Bool.not_false, hD]
    exact h
  | p :: ps, v :: vs, w :: ws, _, _, _, hr, h, hb => by
    simp only [bindParamList] at hb ⊢
    obtain ⟨o, ho, hrel⟩ := bindParamList_rel hr.2 (envRel_bind p.id hr.1 h) hb
    refine ⟨o, ho, envRel_mono (aext_refl ρ) (fun y hy => ?_) hrel⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
    obtain ⟨h3, h4⟩ := List.mem_filter.mp h1
    exact List.mem_filter.mpr ⟨h3, by simp_all⟩
  | [], _ :: _, _, _, _, _, _, _, hb => by simp [bindParamList] at hb
  | _ :: _, [], _, _, _, _, _, _, hb => by simp [bindParamList] at hb
  | [], [], _ :: _, _, _, _, hr, _, _ => hr.elim
  | _ :: _, _ :: _, [], _, _, _, hr, _, _ => hr.elim

/-! ## Guards -/

theorem lookup_map_rel {n₀ : Nat} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {a b : Addr}
    (hab : ρ a = some b) {β : Type} (f : HeapObj → β) (hf : ∀ o o', ObjRel ρ o o' → f o' = f o) :
    (hO.lookup? b).map f = (hR.lookup? a).map f := by
  cases hl : hR.lookup? a with
  | none => rw [lookup_none_rel H hab hl]
  | some o => obtain ⟨o', ho', hr⟩ := lookup_rel H hab hl; rw [ho']; simp [hf o o' hr]

theorem evalGuard_rel {n₀ : Nat} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {D : List VarId}
    {envR envO : VarEnv} (hE : EnvRel ρ D envR envO) :
    ∀ (g : GuardCond), (∀ x ∈ g.readVars, x ∉ D) → evalGuard g envO hO = evalGuard g envR hR
  | .constBool _, _ => rfl
  | .varTrue v, hx => by
    rcases optValRel_cases (hE v (hx v (by simp [GuardCond.readVars]))) with ⟨h1, h2⟩ | ⟨v1, w1, h1, h2, hr⟩
    · simp only [evalGuard, h1, h2]
    · simp only [evalGuard, h1, h2]
      rcases valRel_cases hr with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  | .wordEq _ a b, hx => by
    rcases optValRel_cases (hE a (hx a (by simp [GuardCond.readVars]))) with ⟨h1, h2⟩ | ⟨v1, w1, h1, h2, hr⟩ <;>
    rcases optValRel_cases (hE b (hx b (by simp [GuardCond.readVars]))) with ⟨h3, h4⟩ | ⟨v2, w2, h3, h4, hr2⟩ <;>
    simp only [evalGuard, h1, h2, h3, h4] <;>
    (try rcases valRel_cases hr with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩) <;>
    (try rcases valRel_cases hr2 with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩) <;> (try cases v1) <;>
    (try cases v2) <;> (try cases w1) <;> (try cases w2) <;> rfl
  | .wordUlt _ a b, hx => by
    rcases optValRel_cases (hE a (hx a (by simp [GuardCond.readVars]))) with ⟨h1, h2⟩ | ⟨v1, w1, h1, h2, hr⟩ <;>
    rcases optValRel_cases (hE b (hx b (by simp [GuardCond.readVars]))) with ⟨h3, h4⟩ | ⟨v2, w2, h3, h4, hr2⟩ <;>
    simp only [evalGuard, h1, h2, h3, h4] <;>
    (try rcases valRel_cases hr with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩) <;>
    (try rcases valRel_cases hr2 with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩) <;> (try cases v1) <;>
    (try cases v2) <;> (try cases w1) <;> (try cases w2) <;> rfl
  | .nonZero _ v, hx => by
    rcases optValRel_cases (hE v (hx v (by simp [GuardCond.readVars]))) with ⟨h1, h2⟩ | ⟨v1, w1, h1, h2, hr⟩
    · simp only [evalGuard, h1, h2]
    · simp only [evalGuard, h1, h2]
      rcases valRel_cases hr with ⟨_, _, rfl, rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  | .hasTag v tag, hx => by
    rcases optValRel_cases (hE v (hx v (by simp [GuardCond.readVars]))) with ⟨h1, h2⟩ | ⟨v1, w1, h1, h2, hr⟩
    · simp only [evalGuard, h1, h2]; try rfl
    · simp only [evalGuard, h1, h2]
      rcases valRel_cases hr with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, _⟩
      · exact lookup_map_rel H hab (·.tag == tag) fun o o' h => by simp [h.2.1]
      · cases w1 <;> simp_all
  | .isUniqueObj v, hx => by
    rcases optValRel_cases (hE v (hx v (by simp [GuardCond.readVars]))) with ⟨h1, h2⟩ | ⟨v1, w1, h1, h2, hr⟩
    · simp only [evalGuard, h1, h2]; try rfl
    · simp only [evalGuard, h1, h2]
      rcases valRel_cases hr with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, _⟩
      · exact lookup_map_rel H hab (·.rc == 1) fun o o' h => by simp [h.1]
      · cases w1 <;> simp_all
  | .ptrDisjoint a b, hx => by
    rcases optValRel_cases (hE a (hx a (by simp [GuardCond.readVars]))) with ⟨h1, h2⟩ | ⟨v1, w1, h1, h2, hr⟩
    · simp only [evalGuard, h1, h2]; try rfl
    rcases optValRel_cases (hE b (hx b (by simp [GuardCond.readVars]))) with ⟨h3, h4⟩ | ⟨v2, w2, h3, h4, hr2⟩
    · simp only [evalGuard, h1, h2, h3, h4]; try rfl
    simp only [evalGuard, h1, h2, h3, h4]
    rcases valRel_cases hr with ⟨pa, pa', rfl, rfl, ha⟩ | ⟨rfl, hna⟩ <;>
    rcases valRel_cases hr2 with ⟨pb, pb', rfl, rfl, hb⟩ | ⟨rfl, hnb⟩
    · have e1 : hO.isLive pa' = hR.isLive pa := H.isLive_eq ha
      have e2 : hO.isLive pb' = hR.isLive pb := H.isLive_eq hb
      have e3 : (pa' != pb') = (pa != pb) := by
        by_cases hp : pa = pb
        · subst hp; rw [ha] at hb; cases hb; simp
        · have : pa' ≠ pb' := fun he => hp (H.inj pa pb pa' ha (he ▸ hb))
          have h1 : (pa' == pb') = false := by simpa using this
          have h2 : (pa == pb) = false := by simpa using hp
          simp only [bne, h1, h2]
      show (if (hO.isLive pa' && hO.isLive pb') = true then some (pa' != pb') else none) =
        (if (hR.isLive pa && hR.isLive pb) = true then some (pa != pb) else none)
      rw [e1, e2, e3]
    all_goals ((try cases w1) <;> (try cases w2) <;> first | rfl | (exfalso; simp_all))
  | .conj g1 g2, hx => by
    simp only [evalGuard]
    rw [evalGuard_rel H hE g1 (fun x hm => hx x (by simp [GuardCond.readVars, hm])),
      evalGuard_rel H hE g2 (fun x hm => hx x (by simp [GuardCond.readVars, hm]))]

/-! ## Pattern matching -/

def SamePat : Alt Code → Alt Code → Prop
  | .ctorAlt t ob sb _, .ctorAlt t' ob' sb' _ => t = t' ∧ ob = ob' ∧ sb = sb'
  | .litAlt l _, .litAlt l' _ => l = l'
  | _, _ => False

def altBody : Alt Code → Code
  | .ctorAlt _ _ _ b => b
  | .litAlt _ b => b

def altBinders : Alt Code → List VarId
  | .ctorAlt _ ob sb _ => ob ++ sb.map Prod.fst
  | .litAlt _ _ => []

/-- Alternatives with the same patterns whose bodies satisfy `P`. -/
def AltsRel (P : Alt Code → Alt Code → Prop) : List (Alt Code) → List (Alt Code) → Prop
  | [], [] => True
  | a :: r, a' :: r' => SamePat a a' ∧ P a a' ∧ AltsRel P r r'
  | _, _ => False

theorem filter_true' (D : List VarId) : D.filter (fun _ => true) = D := by
  induction D <;> simp_all

theorem filter_nil_contains (D : List VarId) :
    D.filter (fun x => !([] : List VarId).contains x) = D := by
  induction D <;> simp_all

theorem foldl_bind_rel {D : List VarId} :
    ∀ {xs : List VarId} {vs ws : List Val} {envR envO : VarEnv}, ValsRel ρ vs ws →
      xs.length = vs.length → EnvRel ρ D envR envO →
      EnvRel ρ (D.filter fun y => !xs.contains y)
        ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) envR)
        ((xs.zip ws).foldl (fun e (x, v) => e.bind x v) envO)
  | [], [], [], _, _, _, _, h => by simpa [filter_nil_contains, filter_true'] using h
  | x :: xs, v :: vs, w :: ws, _, _, hr, hl, h => by
    simp only [List.zip_cons_cons, List.foldl_cons]
    refine envRel_mono (aext_refl ρ) (fun y hy => ?_)
      (foldl_bind_rel hr.2 (by simpa using hl) (envRel_bind x hr.1 h))
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
    obtain ⟨h3, h4⟩ := List.mem_filter.mp h1
    exact List.mem_filter.mpr ⟨h3, by simp_all⟩
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | _, [], _ :: _, _, _, hr, _, _ => hr.elim
  | _, _ :: _, [], _, _, hr, _, _ => hr.elim

theorem valsRel_refl_words (ρ : AMap) :
    ∀ (sc : List (ScalarTy × BitVec 64)),
      ValsRel ρ (sc.map fun (s, bv) => Val.word s (s.clamp bv)) (sc.map fun (s, bv) => Val.word s (s.clamp bv))
  | [] => trivial
  | _ :: r => ⟨rfl, valsRel_refl_words ρ r⟩

theorem length_eq_of_beq {α : Type} [BEq α] :
    ∀ {l1 l2 : List α}, (l1 == l2) = true → l1.length = l2.length
  | [], [], _ => rfl
  | _ :: r1, _ :: r2, h => by
    simp only [List.cons_beq_cons, Bool.and_eq_true] at h
    simp [length_eq_of_beq h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem evalLit_ne_ptr (l : Lit) (a : Addr) : evalLit l ≠ .ptr a := by
  cases l <;> simp [evalLit]

theorem matchCases_rel {n₀ : Nat} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {D : List VarId}
    {envR envO : VarEnv} (hE : EnvRel ρ D envR envO) {sR sO : Val} (hs : ValRel ρ sR sO)
    (P : Alt Code → Alt Code → Prop) (Qd : Code → Code → Prop) :
    ∀ {alts alts' : List (Alt Code)} {dR dO : Option Code} {envR' : VarEnv} {br : Code},
      AltsRel P alts alts' → (∀ c, dR = some c → ∃ c', dO = some c' ∧ Qd c c') →
      matchCases sR hR envR alts dR = some (envR', br) →
      ∃ envO' br', matchCases sO hO envO alts' dO = some (envO', br') ∧
        ((∃ a a', SamePat a a' ∧ P a a' ∧ br = altBody a ∧ br' = altBody a' ∧
            EnvRel ρ (D.filter fun x => !(altBinders a).contains x) envR' envO') ∨
          (Qd br br' ∧ EnvRel ρ D envR' envO'))
  | [], [], dR, dO, envR', br, _, hd, hM => by
    cases dR with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      obtain ⟨c', rfl, hq⟩ := hd c rfl
      exact ⟨envO, c', rfl, .inr ⟨hq, hE⟩⟩
  | .litAlt l body :: rest, .litAlt l' body' :: rest', dR, dO, envR', br, hA, hd, hM => by
    obtain ⟨rfl, hP, hR'⟩ := hA
    have heq : (evalLit l.normalized == sO) = (evalLit l.normalized == sR) := by
      rcases valRel_cases hs with ⟨a, b, rfl, rfl, -⟩ | ⟨rfl, -⟩
      · cases l.normalized <;> rfl
      · rfl
    simp only [matchCases] at hM ⊢
    rw [heq]
    split
    · rename_i hc
      simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      refine ⟨envO, body', rfl, .inl ⟨.litAlt l body, .litAlt l body', rfl, hP, rfl, rfl, ?_⟩⟩
      simpa [altBinders, filter_nil_contains, filter_true'] using hE
    · rename_i hc
      simp only [hc] at hM
      exact matchCases_rel H hE hs P Qd hR' hd hM
  | .ctorAlt tag ob sb body :: rest, .ctorAlt tag' ob' sb' body' :: rest', dR, dO, envR', br, hA, hd,
      hM => by
    obtain ⟨⟨rfl, rfl, rfl⟩, hP, hR'⟩ := hA
    have hemp : ∀ (h1 : ob.isEmpty = true) (h2 : sb.isEmpty = true),
        EnvRel ρ (D.filter fun x => !(altBinders (.ctorAlt tag ob sb body)).contains x) envR envO := by
      intro h1 h2
      simp only [List.isEmpty_iff] at h1 h2
      subst h1; subst h2
      simpa [altBinders, filter_nil_contains, filter_true'] using hE
    rcases valRel_cases hs with ⟨a, b, rfl, rfl, hab⟩ | ⟨hso, hnp⟩
    · simp only [matchCases] at hM ⊢
      cases hl : hR.lookup? a with
      | none => rw [hl] at hM; cases hM
      | some o =>
        rw [hl] at hM
        obtain ⟨o', ho', hrc, htag, hsc, hobjs⟩ := lookup_rel H hab hl
        rw [ho']
        simp only [htag, hsc, valsRel_length hobjs]
        by_cases ht : (o.tag == tag) = true
        · by_cases he : (ob.isEmpty && sb.isEmpty) = true
          · simp only [ht, he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM ⊢
            obtain ⟨rfl, rfl⟩ := hM
            simp only [Bool.and_eq_true] at he
            exact ⟨envO, body', ⟨rfl, rfl⟩, .inl ⟨.ctorAlt tag ob sb body, .ctorAlt tag ob sb body',
              ⟨rfl, rfl, rfl⟩, hP, rfl, rfl, hemp he.1 he.2⟩⟩
          · by_cases h2 : (ob.length == o.objs.length && sb.map Prod.snd == o.scalars.map Prod.fst) = true
            · simp only [ht, he, h2, ↓reduceIte] at hM ⊢
              obtain ⟨rfl, rfl⟩ := hM
              refine ⟨_, body', rfl, .inl ⟨.ctorAlt tag ob sb body, .ctorAlt tag ob sb body',
                ⟨rfl, rfl, rfl⟩, hP, rfl, rfl, ?_⟩⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              have h2l := length_eq_of_beq h2.2
              have hrel := foldl_bind_rel (D := D.filter fun y => !ob.contains y)
                (xs := sb.map Prod.fst) (valsRel_refl_words ρ o.scalars)
                (by simpa using h2l)
                (foldl_bind_rel hobjs h2.1 hE)
              refine envRel_mono (aext_refl ρ) (fun y hy => ?_) hrel
              obtain ⟨h3, h4⟩ := List.mem_filter.mp hy
              obtain ⟨h5, h6⟩ := List.mem_filter.mp h3
              exact List.mem_filter.mpr ⟨h5, by simp_all [altBinders]⟩
            · simp only [ht, he, h2, ↓reduceIte] at hM
              cases hM
        · simp only [ht] at hM ⊢
          exact matchCases_rel H hE hs P Qd hR' hd hM
    · rw [hso] at hs ⊢
      cases sR with
      | ptr a => exact absurd rfl (hnp a)
      | imm t =>
        simp only [matchCases] at hM ⊢
        split
        · rename_i h1
          simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM
          obtain ⟨rfl, rfl⟩ := hM
          simp only [Bool.and_eq_true] at h1
          exact ⟨envO, body', rfl, .inl ⟨.ctorAlt tag ob sb body, .ctorAlt tag ob sb body',
            ⟨rfl, rfl, rfl⟩, hP, rfl, rfl, hemp h1.1.2 h1.2⟩⟩
        · rename_i h1
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hM
          exact matchCases_rel H hE hs P Qd hR' hd hM
      | word _ _ => simp [matchCases] at hM
      | unit => simp [matchCases] at hM
  | [], _ :: _, _, _, _, _, hA, _, _ => hA.elim
  | _ :: _, [], _, _, _, _, hA, _, _ => hA.elim
  | .litAlt _ _ :: _, .ctorAlt _ _ _ _ :: _, _, _, _, _, hA, _, _ => hA.1.elim
  | .ctorAlt _ _ _ _ :: _, .litAlt _ _ :: _, _, _, _, _, hA, _, _ => hA.1.elim

end LeanNative.Proofs.Passes.HeapRename
