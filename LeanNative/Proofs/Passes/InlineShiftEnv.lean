import LeanNative.Transform.InlineCases
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-!
# Shifted environments and pattern matching (`LeanNative.Proofs.Passes.InlineShiftEnv`)

Preliminaries for the inlining lemma (`InlineShift`). `EnvSub vOff envC env'` says every binding
of the callee environment `envC` is present, with the same value, at its name shifted by `vOff`
in `env'`. It is preserved by binding (`envSub_bind`), parameter binding (`bindParamList_sub`)
and pattern binding (`foldl_bind_sub`), and it transports variable reads (`mapM_sub`,
`scalars_sub`), guards (`evalGuard_sub`) and `matchCases` on shifted, ret-redirected
alternatives (`matchCases_sub`). `matchCases_maxJp` bounds the join points of the chosen branch.
-/

namespace LeanNative.Proofs.Passes.InlineShift

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## Shifted environments -/

/-- Every binding of the callee environment is present at its shifted name. -/
def EnvSub (vOff : Nat) (envC env' : VarEnv) : Prop :=
  ∀ x v, envC.lookup? x = some v → env'.lookup? (x + vOff) = some v

/-- Parameters renamed by `shiftCode`. -/
def shiftPs (vOff : Nat) (ps : List Param) : List Param := ps.map fun p => { p with id := p.id + vOff }

section Env
variable {vOff : Nat}

theorem envSub_bind {envC env' : VarEnv} (h : EnvSub vOff envC env') (x : VarId) (v : Val) :
    EnvSub vOff (envC.bind x v) (env'.bind (x + vOff) v) := by
  intro y w hy
  rw [lookup_bind] at hy ⊢
  by_cases hyx : y = x
  · subst hyx; simp only [↓reduceIte] at hy ⊢; exact hy
  · have : y + vOff ≠ x + vOff := fun e => hyx (Nat.add_right_cancel e)
    simp only [hyx, this, ↓reduceIte] at hy ⊢
    exact h y w hy

theorem mapM_sub {envC env' : VarEnv} (h : EnvSub vOff envC env') :
    ∀ {xs : List VarId} {vs : List Val}, xs.mapM envC.lookup? = some vs →
      (xs.map (· + vOff)).mapM env'.lookup? = some vs
  | [], vs, hm => by simpa using hm
  | x :: xs, vs, hm => by
    obtain ⟨v, vs', hv, hr, rfl⟩ := mapM_cons_some hm
    simp [List.mapM_cons, h x v hv, mapM_sub h hr]

theorem mapM_pointwise {α α' β : Type} {f : α → Option β} {g : α' → Option β} (σ : α → α')
    (hfg : ∀ a b, f a = some b → g (σ a) = some b) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → (xs.map σ).mapM g = some ys
  | [], ys, hm => by simpa using hm
  | x :: xs, ys, hm => by
    simp only [List.mapM_cons] at hm
    cases hx : f x with
    | none => simp [hx] at hm
    | some y =>
      cases hr : xs.mapM f with
      | none => simp [hx, hr] at hm
      | some ys' =>
        simp only [hx, hr, Option.bind_eq_bind, Option.bind_some] at hm
        simp [List.mapM_cons, hfg x y hx, mapM_pointwise σ hfg hr]
        simpa using hm

theorem scalars_sub {envC env' : VarEnv} (h : EnvSub vOff envC env')
    {scs : List (VarId × ScalarTy)} {ps : List (ScalarTy × BitVec 64)}
    (hm : scs.mapM (fun (x, s) => do
        match ← envC.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some ps) :
    (scs.map fun (v, s) => (v + vOff, s)).mapM (fun (x, s) => do
        match ← env'.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some ps := by
  refine mapM_pointwise (fun (v, s) => (v + vOff, s)) (fun ⟨x, s⟩ b hb => ?_) hm
  simp only at hb ⊢
  cases hx : envC.lookup? x with
  | none => simp [hx] at hb
  | some v => rw [h x v hx]; simpa [hx] using hb

theorem bindParamList_sub :
    ∀ {ps : List Param} {vs : List Val} {envC env' envC' : VarEnv}, EnvSub vOff envC env' →
      bindParamList ps vs envC = some envC' →
      ∃ env'', bindParamList (shiftPs vOff ps) vs env' = some env'' ∧ EnvSub vOff envC' env''
  | [], [], _, _, _, h, hb => by
    simp only [bindParamList, Option.some.injEq] at hb; subst hb; exact ⟨_, rfl, h⟩
  | p :: ps, v :: vs, envC, env', _, h, hb => by
    simp only [bindParamList] at hb
    obtain ⟨e, he, hs⟩ := bindParamList_sub (envSub_bind h p.id v) hb
    exact ⟨e, by simpa [shiftPs, bindParamList] using he, hs⟩
  | [], _ :: _, _, _, _, _, hb => by simp [bindParamList] at hb
  | _ :: _, [], _, _, _, _, hb => by simp [bindParamList] at hb

theorem foldl_bind_sub :
    ∀ {xs : List VarId} {vs : List Val} {envC env' : VarEnv}, EnvSub vOff envC env' →
      EnvSub vOff ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) envC)
        (((xs.map (· + vOff)).zip vs).foldl (fun e (x, v) => e.bind x v) env')
  | [], _, _, _, h => by simpa using h
  | _ :: _, [], _, _, h => by simpa using h
  | x :: xs, v :: vs, _, _, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    exact foldl_bind_sub (envSub_bind h x v)

theorem evalGuard_sub {envC env' : VarEnv} (h : EnvSub vOff envC env') {hp : Heap} :
    ∀ (cond : GuardCond) {b : Bool}, evalGuard cond envC hp = some b →
      evalGuard (cond.renameVars (· + vOff)) env' hp = some b
  | .constBool _, _, he => he
  | .varTrue v, _, he => by
    simp only [evalGuard, GuardCond.renameVars] at he ⊢
    cases hv : envC.lookup? v with
    | none => simp [hv] at he
    | some w => rw [h v w hv]; simpa [hv] using he
  | .nonZero _ v, _, he => by
    simp only [evalGuard, GuardCond.renameVars] at he ⊢
    cases hv : envC.lookup? v with
    | none => simp [hv] at he
    | some w => rw [h v w hv]; simpa [hv] using he
  | .hasTag v _, _, he => by
    simp only [evalGuard, GuardCond.renameVars] at he ⊢
    cases hv : envC.lookup? v with
    | none => simp [hv] at he
    | some w => rw [h v w hv]; simpa [hv] using he
  | .isUniqueObj v, _, he => by
    simp only [evalGuard, GuardCond.renameVars] at he ⊢
    cases hv : envC.lookup? v with
    | none => simp [hv] at he
    | some w => rw [h v w hv]; simpa [hv] using he
  | .wordEq _ a c, _, he => by
    simp only [evalGuard, GuardCond.renameVars] at he ⊢
    cases ha : envC.lookup? a with
    | none => simp [ha] at he
    | some wa =>
      cases hc : envC.lookup? c with
      | none => simp [ha, hc] at he
      | some wc => rw [h a wa ha, h c wc hc]; simpa [ha, hc] using he
  | .wordUlt _ a c, _, he => by
    simp only [evalGuard, GuardCond.renameVars] at he ⊢
    cases ha : envC.lookup? a with
    | none => simp [ha] at he
    | some wa =>
      cases hc : envC.lookup? c with
      | none => simp [ha, hc] at he
      | some wc => rw [h a wa ha, h c wc hc]; simpa [ha, hc] using he
  | .ptrDisjoint a c, _, he => by
    simp only [evalGuard, GuardCond.renameVars] at he ⊢
    cases ha : envC.lookup? a with
    | none => simp [ha] at he
    | some wa =>
      cases hc : envC.lookup? c with
      | none => simp [ha, hc] at he
      | some wc => rw [h a wa ha, h c wc hc]; simpa [ha, hc] using he
  | .conj g1 g2, _, he => by
    simp only [evalGuard, GuardCond.renameVars] at he ⊢
    cases h1 : evalGuard g1 envC hp with
    | none => simp [h1] at he
    | some b1 =>
      cases h2 : evalGuard g2 envC hp with
      | none => simp [h1, h2] at he
      | some b2 =>
        rw [evalGuard_sub h g1 h1, evalGuard_sub h g2 h2]
        simpa [h1, h2] using he

end Env

/-! ## Pattern matching -/

/-- The body of an alternative. -/
def altBodyOf : Alt Code → Code
  | .ctorAlt _ _ _ b => b
  | .litAlt _ b => b

/-- The renamed, ret-redirected code. -/
def tr (vOff jpOff retJp : Nat) (c : Code) : Code := replaceRetWithJmp retJp (shiftCode vOff jpOff c)

section Match
variable {vOff jpOff retJp : Nat}

theorem map_snd_shift (sb : List (VarId × ScalarTy)) :
    (sb.map fun (v, s) => (v + vOff, s)).map Prod.snd = sb.map Prod.snd := by
  simp [List.map_map, Function.comp_def]

theorem map_fst_shift (sb : List (VarId × ScalarTy)) :
    (sb.map fun (v, s) => (v + vOff, s)).map Prod.fst = (sb.map Prod.fst).map (· + vOff) := by
  simp [List.map_map, Function.comp_def]

theorem matchCases_sub {envC env' : VarEnv} (h : EnvSub vOff envC env') {s : Val} {hp : Heap} :
    ∀ {alts : List (Alt Code)} {d : Option Code} {envC' : VarEnv} {br : Code},
      matchCases s hp envC alts d = some (envC', br) →
      ∃ env'', matchCases s hp env' (retToJmpAltList retJp (shiftAltList vOff jpOff alts))
          (retToJmpOpt retJp (shiftOpt vOff jpOff d)) = some (env'', tr vOff jpOff retJp br) ∧
        EnvSub vOff envC' env''
  | [], d, envC', br, hm => by
    cases d with
    | none => simp [matchCases] at hm
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨env', rfl, h⟩
  | .litAlt l body :: rest, d, envC', br, hm => by
    simp only [matchCases, shiftAltList, shiftAlt, retToJmpAltList, retToJmpAlt] at hm ⊢
    by_cases hc : (evalLit l.normalized == s) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨env', ⟨rfl, rfl⟩, h⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      exact matchCases_sub h hm
  | .ctorAlt tag ob sb body :: rest, d, envC', br, hm => by
    simp only [matchCases, shiftAltList, shiftAlt, retToJmpAltList, retToJmpAlt] at hm ⊢
    have hob : (ob.map (· + vOff)).isEmpty = ob.isEmpty := by cases ob <;> rfl
    have hsb : (sb.map fun (v, s) => (v + vOff, s)).isEmpty = sb.isEmpty := by cases sb <;> rfl
    cases s with
    | imm t =>
      simp only [hob, hsb] at hm ⊢
      by_cases hc : (t == tag && ob.isEmpty && sb.isEmpty) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨env', ⟨rfl, rfl⟩, h⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        exact matchCases_sub h hm
    | ptr a =>
      simp only at hm ⊢
      cases hl : hp.lookup? a with
      | none => simp [hl] at hm
      | some o =>
        simp only [hl] at hm ⊢
        by_cases ht : o.tag = tag
        · simp only [ht, beq_self_eq_true, ↓reduceIte, hob, hsb] at hm ⊢
          by_cases he : (ob.isEmpty && sb.isEmpty) = true
          · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
            obtain ⟨rfl, rfl⟩ := hm
            exact ⟨env', ⟨rfl, rfl⟩, h⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte, List.length_map, map_snd_shift,
              map_fst_shift] at hm ⊢
            by_cases hc : (ob.length == o.objs.length && sb.map Prod.snd == o.scalars.map Prod.fst) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
              obtain ⟨rfl, rfl⟩ := hm
              exact ⟨_, ⟨rfl, rfl⟩, foldl_bind_sub (foldl_bind_sub h)⟩
            · simp [hc] at hm
        · have ht' : (o.tag == tag) = false := by simpa using ht
          simp only [ht', Bool.false_eq_true, ↓reduceIte] at hm ⊢
          exact matchCases_sub h hm
    | word _ _ => simp at hm
    | unit => simp at hm

/-- `maxJp` of an optional default branch. -/
def optMaxJp : Option Code → Nat
  | some c => c.maxJp
  | none => 0

theorem matchCases_maxJp {s : Val} {hp : Heap} {env : VarEnv} :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {br : Code},
      matchCases s hp env alts d = some (env', br) →
      br.maxJp ≤ max (Code.maxJpAltList alts) (optMaxJp d)
  | [], d, env', br, hm => by
    cases d with
    | none => simp [matchCases] at hm
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp [Code.maxJpAltList, optMaxJp]
  | a :: rest, d, env', br, hm => by
    have ih : ∀ {e b}, matchCases s hp env rest d = some (e, b) →
        b.maxJp ≤ max (Code.maxJpAltList (a :: rest)) (optMaxJp d) :=
      fun hm' => by
        have := matchCases_maxJp hm'
        simp only [Code.maxJpAltList]; omega
    have hb : ∀ {e b}, (e, b) = (env', br) → b = altBodyOf a →
        br.maxJp ≤ max (Code.maxJpAltList (a :: rest)) (optMaxJp d) :=
      fun he hb => by
        cases he; subst hb
        cases a <;> simp [Code.maxJpAltList, Code.maxJpAlt, altBodyOf] <;> omega
    cases a with
    | litAlt l body =>
      simp only [matchCases] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; exact hb hm rfl
      · exact ih hm
    | ctorAlt tag ob sb body =>
      simp only [matchCases] at hm
      split at hm
      · split at hm
        · simp only [Option.some.injEq] at hm; exact hb hm rfl
        · exact ih hm
      · split at hm
        · simp at hm
        · split at hm
          · split at hm
            · simp only [Option.some.injEq] at hm; exact hb hm rfl
            · split at hm
              · simp only [Option.some.injEq] at hm; exact hb hm rfl
              · simp at hm
          · exact ih hm
      · simp at hm

end Match

end LeanNative.Proofs.Passes.InlineShift
