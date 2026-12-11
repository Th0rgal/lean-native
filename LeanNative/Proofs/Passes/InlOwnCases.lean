import LeanNative.Proofs.Passes.InlOwnSim2

/-!
# Inlining simulation: pattern matching (`LeanNative.Proofs.Passes.InlOwnCases`)

`matchCases` only inspects patterns, so on the renamed, inlined alternatives it selects the
renamed, inlined copy of the reference branch (`match_il`), at counters between the input and the
output ones. `match_bounds` bounds the branch and the pattern binders by `maxVar`.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.InlineShift (EnvSub foldl_bind_sub map_snd_shift map_fst_shift)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-- Apply `g` to every alternative body. -/
def mapAlts (g : Code → Code) : List (Alt Code) → List (Alt Code)
  | [] => []
  | .ctorAlt t ob sb b :: r => .ctorAlt t ob sb (g b) :: mapAlts g r
  | .litAlt l b :: r => .litAlt l (g b) :: mapAlts g r

theorem retToJmpAltList_eq (j : JoinPointId) :
    ∀ l : List (Alt Code), retToJmpAltList j l = mapAlts (replaceRetWithJmp j) l
  | [] => rfl
  | .ctorAlt .. :: r => by simp only [retToJmpAltList, retToJmpAlt, mapAlts, retToJmpAltList_eq j r]
  | .litAlt .. :: r => by simp only [retToJmpAltList, retToJmpAlt, mapAlts, retToJmpAltList_eq j r]

theorem mapAlts_id : ∀ l : List (Alt Code), mapAlts id l = l
  | [] => rfl
  | .ctorAlt .. :: r => by simp only [mapAlts, id, mapAlts_id r]
  | .litAlt .. :: r => by simp only [mapAlts, id, mapAlts_id r]

/-- The body transformation of a non-splicing mode. -/
def modeG : Mode → Code → Code
  | some (.inl j) => replaceRetWithJmp j
  | _ => id

theorem modeCode_cases {M : Mode} {s : VarId} {As : List (Alt Code)} {Do : Option Code} {c' : Code}
    (h : modeCode M (.cases s As Do) = some c') :
    (∀ x, M ≠ some (.inr x)) ∧ c' = .cases s (mapAlts (modeG M) As) (Do.map (modeG M)) := by
  match M with
  | none =>
    simp only [modeCode, Option.some.injEq] at h; subst h
    refine ⟨by simp, ?_⟩; cases Do <;> simp [modeG, mapAlts_id]
  | some (.inl j) =>
    simp only [modeCode, replaceRetWithJmp, Option.some.injEq] at h; subst h
    refine ⟨by simp, ?_⟩; cases Do <;> simp [modeG, retToJmpAltList_eq, retToJmpOpt]
  | some (.inr _) => simp [modeCode, spliceSingleRet?] at h

theorem growsA (n : Nat) (decls : List Decl) : ∀ nv nj alts,
    nv ≤ (ilAlts n decls nv nj alts).2.1 ∧ nj ≤ (ilAlts n decls nv nj alts).2.2
  | _, _, [] => by simp [ilAlts]
  | nv, nj, .ctorAlt _ _ _ b :: rest | nv, nj, .litAlt _ b :: rest => by
    have h1 := grows n decls nv nj b
    have h2 := growsA n decls (inlineCode n decls nv nj b).2.1 (inlineCode n decls nv nj b).2.2 rest
    simp only [ilAlts]; omega

theorem growsO (n : Nat) (decls : List Decl) (nv nj : Nat) :
    ∀ d, nv ≤ (ilOpt n decls nv nj d).2.1 ∧ nj ≤ (ilOpt n decls nv nj d).2.2
  | none => by simp [ilOpt]
  | some c => grows n decls nv nj c

section Match
variable {n : Nat} {decls : List Decl} {vo jo : Nat}

/-- Renamed, inlined alternatives and default, from counters `(nv, nj)`. -/
def altsO (n : Nat) (decls : List Decl) (vo jo nv nj : Nat) (alts : List (Alt Code)) :=
  ilAlts n decls nv nj (shiftAltList vo jo alts)

def dfltO (n : Nat) (decls : List Decl) (vo jo nv nj : Nat) (alts : List (Alt Code)) (df : Option Code) :=
  ilOpt n decls (altsO n decls vo jo nv nj alts).2.1 (altsO n decls vo jo nv nj alts).2.2 (shiftOpt vo jo df)

theorem dfltO_grows (nv nj : Nat) (alts : List (Alt Code)) (df : Option Code) :
    nv ≤ (dfltO n decls vo jo nv nj alts df).2.1 ∧ nj ≤ (dfltO n decls vo jo nv nj alts df).2.2 := by
  have h1 := growsA n decls nv nj (shiftAltList vo jo alts)
  have h2 := growsO n decls (altsO n decls vo jo nv nj alts).2.1 (altsO n decls vo jo nv nj alts).2.2
    (shiftOpt vo jo df)
  simp only [dfltO, altsO] at *; omega

theorem match_il (g : Code → Code) {sv : Val} {hp : Heap} {env envO : VarEnv} (hE : EnvSub vo env envO)
    {df : Option Code} : ∀ {alts : List (Alt Code)} {env' : VarEnv} {br : Code} (nv nj : Nat),
    matchCases sv hp env alts df = some (env', br) →
    ∃ envO' nv' nj', nv ≤ nv' ∧ nj ≤ nj' ∧
      (ic n decls nv' nj' vo jo br).2.1 ≤ (dfltO n decls vo jo nv nj alts df).2.1 ∧
      (ic n decls nv' nj' vo jo br).2.2 ≤ (dfltO n decls vo jo nv nj alts df).2.2 ∧ EnvSub vo env' envO' ∧
      matchCases sv hp envO (mapAlts g (altsO n decls vo jo nv nj alts).1)
        ((dfltO n decls vo jo nv nj alts df).1.map g) = some (envO', g (ic n decls nv' nj' vo jo br).1)
  | [], env', br, nv, nj, hm => by
    cases df with
    | none => simp [matchCases] at hm
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨envO, nv, nj, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hE, rfl⟩
  | .litAlt l body :: rest, env', br, nv, nj, hm => by
    have hB := grows n decls nv nj (shiftCode vo jo body)
    have hD := dfltO_grows (n := n) (decls := decls) (vo := vo) (jo := jo)
      (inlineCode n decls nv nj (shiftCode vo jo body)).2.1 (inlineCode n decls nv nj (shiftCode vo jo body)).2.2
      rest df
    simp only [dfltO, altsO, shiftAltList, shiftAlt, ilAlts, mapAlts, matchCases] at hm hD ⊢
    by_cases hc : (evalLit l.normalized == sv) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨envO, nv, nj, Nat.le_refl _, Nat.le_refl _, hD.1, hD.2, hE, by first | rfl | exact ⟨rfl, rfl⟩⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      obtain ⟨e, a, b, h1, h2, h3, h4, h5, h6⟩ := match_il g hE _ _ hm
      exact ⟨e, a, b, by omega, by omega, h3, h4, h5, h6⟩
  | .ctorAlt tag ob sb body :: rest, env', br, nv, nj, hm => by
    have hB := grows n decls nv nj (shiftCode vo jo body)
    have hD := dfltO_grows (n := n) (decls := decls) (vo := vo) (jo := jo)
      (inlineCode n decls nv nj (shiftCode vo jo body)).2.1 (inlineCode n decls nv nj (shiftCode vo jo body)).2.2
      rest df
    have hob : (ob.map (· + vo)).isEmpty = ob.isEmpty := by cases ob <;> rfl
    have hsb : (sb.map fun (v, s) => (v + vo, s)).isEmpty = sb.isEmpty := by cases sb <;> rfl
    have hrec : matchCases sv hp env rest df = some (env', br) → ∃ envO' nv' nj', nv ≤ nv' ∧ nj ≤ nj' ∧
        (ic n decls nv' nj' vo jo br).2.1 ≤ (dfltO n decls vo jo (inlineCode n decls nv nj (shiftCode vo jo body)).2.1
          (inlineCode n decls nv nj (shiftCode vo jo body)).2.2 rest df).2.1 ∧
        (ic n decls nv' nj' vo jo br).2.2 ≤ (dfltO n decls vo jo (inlineCode n decls nv nj (shiftCode vo jo body)).2.1
          (inlineCode n decls nv nj (shiftCode vo jo body)).2.2 rest df).2.2 ∧ EnvSub vo env' envO' ∧
        matchCases sv hp envO (mapAlts g (altsO n decls vo jo (inlineCode n decls nv nj (shiftCode vo jo body)).2.1
          (inlineCode n decls nv nj (shiftCode vo jo body)).2.2 rest).1)
          ((dfltO n decls vo jo (inlineCode n decls nv nj (shiftCode vo jo body)).2.1
            (inlineCode n decls nv nj (shiftCode vo jo body)).2.2 rest df).1.map g) =
          some (envO', g (ic n decls nv' nj' vo jo br).1) := fun hm' => by
      obtain ⟨e, a, b, h1, h2, h3, h4, h5, h6⟩ := match_il g hE _ _ hm'
      exact ⟨e, a, b, by omega, by omega, h3, h4, h5, h6⟩
    simp only [dfltO, altsO] at hrec hD
    simp only [dfltO, altsO, shiftAltList, shiftAlt, ilAlts, mapAlts, matchCases] at hm ⊢
    cases sv with
    | imm t =>
      simp only [hob, hsb] at hm ⊢
      by_cases hc : (t == tag && ob.isEmpty && sb.isEmpty) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨envO, nv, nj, Nat.le_refl _, Nat.le_refl _, hD.1, hD.2, hE, by first | rfl | exact ⟨rfl, rfl⟩⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        exact hrec hm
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
            exact ⟨envO, nv, nj, Nat.le_refl _, Nat.le_refl _, hD.1, hD.2, hE, by first | rfl | exact ⟨rfl, rfl⟩⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte, List.length_map, map_snd_shift,
              map_fst_shift] at hm ⊢
            by_cases hc : (ob.length == o.objs.length && sb.map Prod.snd == o.scalars.map Prod.fst) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm ⊢
              obtain ⟨rfl, rfl⟩ := hm
              exact ⟨_, nv, nj, Nat.le_refl _, Nat.le_refl _, hD.1, hD.2,
                foldl_bind_sub (foldl_bind_sub hE), by first | rfl | exact ⟨rfl, rfl⟩⟩
            · simp [hc] at hm
        · have ht' : (o.tag == tag) = false := by simpa using ht
          simp only [ht', Bool.false_eq_true, ↓reduceIte] at hm ⊢
          exact hrec hm
    | word _ _ => simp at hm
    | unit => simp at hm

end Match

/-! ## Bounds on the selected branch -/

def optMaxVar : Option Code → Nat
  | some c => c.maxVar
  | none => 0

theorem foldl_bind_lookup {x : VarId} {v : Val} :
    ∀ {xs : List VarId} {vs : List Val} {env : VarEnv},
      ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) env).lookup? x = some v →
      env.lookup? x = some v ∨ x ∈ xs
  | [], _, _, h => Or.inl (by simpa using h)
  | _ :: _, [], _, h => Or.inl (by simpa using h)
  | y :: xs, w :: vs, env, h => by
    simp only [List.zip_cons_cons, List.foldl_cons] at h
    rcases foldl_bind_lookup h with h | h
    · rw [lookup_bind] at h
      split at h
      · next he => exact Or.inr (he ▸ List.mem_cons_self ..)
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem le_foldl_max' : ∀ {l : List Nat} {x : Nat} (a : Nat), x ∈ l → x ≤ l.foldl max a
  | y :: r, x, a, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a x) (ge r _)
    · exact le_foldl_max' _ h
where ge : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a
  | [], _ => Nat.le_refl _
  | _ :: r, _ => Nat.le_trans (Nat.le_max_left _ _) (ge r _)

theorem le_foldl_pair : ∀ {l : List (VarId × ScalarTy)} {x : Nat} (a : Nat), x ∈ l.map Prod.fst →
    x ≤ l.foldl (fun acc (v, _) => max acc v) a
  | (y, s) :: r, x, a, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a _) (foldl_pair_ge r _)
    · exact le_foldl_pair _ h

theorem match_bounds {sv : Val} {hp : Heap} {env : VarEnv} {df : Option Code} :
    ∀ {alts : List (Alt Code)} {env' : VarEnv} {br : Code}, matchCases sv hp env alts df = some (env', br) →
      br.maxVar ≤ max (Code.maxVarAltList alts) (optMaxVar df) ∧
      ∀ x v, env'.lookup? x = some v → env.lookup? x = some v ∨ x ≤ Code.maxVarAltList alts
  | [], env', br, hm => by
    cases df with
    | none => simp [matchCases] at hm
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨Nat.le_max_right _ _, fun x v h => Or.inl h⟩
  | a :: rest, env', br, hm => by
    have ih : matchCases sv hp env rest df = some (env', br) →
        br.maxVar ≤ max (Code.maxVarAltList (a :: rest)) (optMaxVar df) ∧
        ∀ x v, env'.lookup? x = some v → env.lookup? x = some v ∨ x ≤ Code.maxVarAltList (a :: rest) :=
      fun hm' => by
        obtain ⟨h1, h2⟩ := match_bounds hm'
        have hr : Code.maxVarAltList rest ≤ Code.maxVarAltList (a :: rest) := by
          simp only [Code.maxVarAltList]; exact Nat.le_max_right _ _
        refine ⟨by omega, fun x v hx => (h2 x v hx).imp id ?_⟩
        intro h; exact Nat.le_trans h hr
    cases a with
    | litAlt l body =>
      simp only [matchCases] at hm
      split at hm
      · simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨by simp only [Code.maxVarAltList, Code.maxVarAlt]; omega, fun x v h => Or.inl h⟩
      · exact ih hm
    | ctorAlt tag ob sb body =>
      have hb : body.maxVar ≤ Code.maxVarAltList (.ctorAlt tag ob sb body :: rest) := by
        simp only [Code.maxVarAltList, Code.maxVarAlt]; omega
      have hob : ∀ x ∈ ob, x ≤ Code.maxVarAltList (.ctorAlt tag ob sb body :: rest) := fun x hx =>
        Nat.le_trans (le_foldl_max' 0 hx) (by simp only [Code.maxVarAltList, Code.maxVarAlt]; omega)
      have hsb : ∀ x ∈ sb.map Prod.fst, x ≤ Code.maxVarAltList (.ctorAlt tag ob sb body :: rest) := fun x hx =>
        Nat.le_trans (le_foldl_pair 0 hx) (by simp only [Code.maxVarAltList, Code.maxVarAlt]; omega)
      simp only [matchCases] at hm
      split at hm
      · split at hm
        · simp only [Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact ⟨by omega, fun x v h => Or.inl h⟩
        · exact ih hm
      · split at hm
        · simp at hm
        · split at hm
          · split at hm
            · simp only [Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, rfl⟩ := hm
              exact ⟨by omega, fun x v h => Or.inl h⟩
            · split at hm
              · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, rfl⟩ := hm
                refine ⟨by omega, fun x v h => ?_⟩
                rcases foldl_bind_lookup h with h | h
                · rcases foldl_bind_lookup h with h | h
                  · exact Or.inl h
                  · exact Or.inr (hob x h)
                · exact Or.inr (hsb x h)
              · simp at hm
          · exact ih hm
      · simp at hm

/-! ## The `cases` step -/

theorem modeCode_G {M : Mode} (hM : ∀ x, M ≠ some (.inr x)) (c : Code) : modeCode M c = some (modeG M c) := by
  match M with
  | none => rfl
  | some (.inl _) => rfl
  | some (.inr x) => exact absurd rfl (hM x)

section
variable {Fr : Type} {progR progO : ProgEnv} {I : Fr → VarEnv → JPEnv → Heap → Code → Prop}
  {Po : Fr → Val → Heap → Prop}

theorem sim_cases (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {s : VarId}
    {alts : List (Alt Code)} {df : Option Code} {sv : Val} {env' : VarEnv} {br : Code} {Q : Val → Heap → Prop}
    (hl : envR.lookup? s = some sv) (hm : matchCases sv h envR alts df = some (env', br))
    (ih : IMotive progR progO I Po env' jpsR h br Q) :
    IMotive progR progO I Po envR jpsR h (.cases s alts df) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.cases s alts df) =
      (.cases (s + vo) (altsO n decls vo jo nv nj alts).1 (dfltO n decls vo jo nv nj alts df).1,
        (dfltO n decls vo jo nv nj alts df).2) := by
    simp only [ic, shiftCode, il_cases, altsO, dfltO]
  rw [heq] at hF5 hJF hc
  obtain ⟨hM, rfl⟩ := modeCode_cases hc
  obtain ⟨envO', nv', nj', h1, h2, h3, h4, h5, h6⟩ := match_il (n := n) (decls := decls) (jo := jo)
    (modeG M) hE nv nj hm
  obtain ⟨hbv, hbe⟩ := match_bounds hm
  have hbj := LeanNative.Proofs.Passes.InlineShift.matchCases_maxJp hm
  have hmv' : Code.maxVarAltList alts ≤ (Code.cases s alts df).maxVar ∧
      optMaxVar df ≤ (Code.cases s alts df).maxVar := by
    cases df <;> simp only [Code.maxVar, optMaxVar] <;> omega
  have hmj' : max (Code.maxJpAltList alts) (LeanNative.Proofs.Passes.InlineShift.optMaxJp df) =
      (Code.cases s alts df).maxJp := by
    cases df <;> simp [Code.maxJp, LeanNative.Proofs.Passes.InlineShift.optMaxJp]
  refine .cases (hE s sv hl) h6 (ih F n decls nv' nj' vo jo JB L M envO' jpsO envS jpsS Qo _
    ((hI.2.2.2.2.2.2.2.2.2.2.1) _ _ _ _ _ _ _ _ _ _ hInv hl hm) hC h5 (fun x v hx => ?_) (by omega) (by omega)
    (by omega) hL1 (by omega) (fun e he => (hF5 e he).imp (fun h => by jomega) (fun h => by jomega)) hJs
    (match M, hMA, hM with
      | none, _, _ => trivial | some (.inl _), h, _ => h | some (.inr x), _, hM => absurd rfl (hM x))
    (fun j hj => by have := hJF j hj; simp only at this; omega) hRes (modeCode_G hM _))
  rcases hbe x v hx with h | h
  · exact Nat.lt_of_lt_of_le (hD x v h) h1
  · jomega

end

end LeanNative.Proofs.Passes.InlOwn
