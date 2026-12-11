import LeanNative.Proofs.Passes.InlineFoldFacts

/-!
# `cases` folding: matching, static resolution and copies (`LeanNative.Proofs.Passes.InlineFoldCases`)

* `matchCases_fold`: `cases` that is kept picks the folded copy of the reference branch, in the same
  environment, and the facts used to fold that branch hold there.
* `resolveLit_sim`, `resolveCtor_sim`: when `foldCasesCode` resolves `cases x` statically from a valid
  fact about `x`, the code it emits behaves like the branch that `matchCases` picks. For a constructor
  fact, the emitted `copy`s rebuild exactly the environment that `matchCases` builds.
* `kvalid_alloc`, `kvalid_copy`, `kvalid_lit`: the facts recorded at `alloc`, `copy` and `letLit` hold.
-/

namespace LeanNative.Proofs.Passes.InlineFold

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem evalLit_normalized_beq (a l : Lit) :
    (evalLit a.normalized == evalLit l) = (a.normalized == l.normalized) := by
  cases a <;> cases l <;> simp only [evalLit, Lit.normalized, clamp_clamp] <;> rfl

/-- The facts used for an alternative's body. -/
def altK (kenv : KnownEnv) : Alt Code → KnownEnv
  | .ctorAlt _ ob sb _ => (ob ++ sb.map Prod.fst).foldl eraseKnown kenv
  | .litAlt _ _ => kenv

theorem foldCasesAlt_eq (kenv : KnownEnv) : ∀ a : Alt Code,
    foldCasesAlt kenv a = match a with
      | .ctorAlt t ob sb b => .ctorAlt t ob sb (foldCasesCode (altK kenv a) b)
      | .litAlt l b => .litAlt l (foldCasesCode (altK kenv a) b)
  | .ctorAlt _ _ _ _ => by simp [foldCasesAlt, altK]
  | .litAlt _ _ => by simp [foldCasesAlt, altK]

theorem bind_pairs_agree (env : VarEnv) (ob : List VarId) (vs : List Val) (sbf : List VarId)
    (ws : List Val) (y : VarId) (hy : y ∉ ob ++ sbf) :
    ((sbf.zip ws).foldl (fun e (q : VarId × Val) => e.bind q.1 q.2)
      ((ob.zip vs).foldl (fun e (q : VarId × Val) => e.bind q.1 q.2) env)).lookup? y = env.lookup? y := by
  simp only [List.mem_append, not_or] at hy
  rw [foldl_bind_agree _ _ y (fun hm => hy.2 (List.of_mem_zip (List.mem_map.mp hm).choose_spec.1 |>.1 |>
    fun h => by rw [← (List.mem_map.mp hm).choose_spec.2]; exact h)),
    foldl_bind_agree _ _ y (fun hm => hy.1 (by
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
      rw [← he]; exact (List.of_mem_zip hq).1))]

/-- A kept `cases` picks the folded copy of the reference branch. -/
theorem matchCases_fold {s : Val} {h : Heap} {env : VarEnv} {kenv : KnownEnv} (hK : KValid kenv env h) :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {b : Code},
      matchCases s h env alts d = some (env', b) → rcFreeAltList alts = true → rcFreeOpt d = true →
      ∃ K', KValid K' env' h ∧ rcFreeCode b = true ∧
        matchCases s h env (foldCasesAltList kenv alts) (foldCasesOpt kenv d) =
          some (env', foldCasesCode K' b)
  | [], d, env', b, hM, _, hd => by
    cases d with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      exact ⟨kenv, hK, hd, rfl⟩
  | .litAlt l body :: rest, d, env', b, hM, ha, hd => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [foldCasesAltList, foldCasesAlt, matchCases] at hM ⊢
    split at hM
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      exact ⟨kenv, hK, ha.1, by simp [hc]⟩
    · rename_i hc
      obtain ⟨K', h1, h2, h3⟩ := matchCases_fold hK hM ha.2 hd
      exact ⟨K', h1, h2, by simp [hc, h3]⟩
  | .ctorAlt tag ob sb body :: rest, d, env', b, hM, ha, hd => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [foldCasesAltList, foldCasesAlt, matchCases] at hM ⊢
    split at hM
    · rename_i t
      split at hM
      · rename_i hc
        simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        obtain ⟨⟨-, rfl⟩, rfl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hM
        obtain ⟨rfl, rfl⟩ := hM
        exact ⟨kenv, hK, ha.1, by simp⟩
      · rename_i hc
        obtain ⟨K', h1, h2, h3⟩ := matchCases_fold hK hM ha.2 hd
        exact ⟨K', h1, h2, by simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact h3⟩
    · rename_i a
      split at hM
      · cases hM
      · rename_i o hl
        split at hM
        · rename_i ht
          simp only [ht, ↓reduceIte]
          split at hM
          · rename_i he
            simp only [Bool.and_eq_true, List.isEmpty_iff] at he
            obtain ⟨rfl, rfl⟩ := he
            simp only [Option.some.injEq, Prod.mk.injEq] at hM
            obtain ⟨rfl, rfl⟩ := hM
            exact ⟨kenv, hK, ha.1, by simp⟩
          · rename_i he
            split at hM
            · rename_i hlen
              simp only [Option.some.injEq, Prod.mk.injEq] at hM
              obtain ⟨rfl, rfl⟩ := hM
              refine ⟨_, kvalid_foldl_erase hK (fun y hy => bind_pairs_agree env ob o.objs _ _ y hy),
                ha.1, ?_⟩
              simp only [he, Bool.false_eq_true, ↓reduceIte, hlen]
            · cases hM
        · rename_i ht
          obtain ⟨K', h1, h2, h3⟩ := matchCases_fold hK hM ha.2 hd
          exact ⟨K', h1, h2, by simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact h3⟩
    · cases hM

/-- Sequential `copy`s whose targets are not among their sources bind the source values. -/
theorem bindCopies_eval {prog : ProgEnv} {J : JPEnv} {h : Heap} {body : Code} {Q : Val → Heap → Prop} :
    ∀ (cs : List (VarId × LNIRType × VarId)) (vs : List Val) (env : VarEnv),
      (cs.map (·.2.2)).mapM env.lookup? = some vs → (∀ v ∈ vs, valWellFormed h v = true) →
      (∀ c ∈ cs, ∀ c' ∈ cs, c.1 ≠ c'.2.2) →
      OmniEval prog (((cs.map (·.1)).zip vs).foldl (fun e (q : VarId × Val) => e.bind q.1 q.2) env) J h body Q →
      OmniEval prog env J h (bindCopies cs body) Q
  | [], vs, env, hm, _, _, hE => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm; exact hE
  | c :: cs, vs, env, hm, hw, hd, hE => by
    rw [List.map_cons] at hm
    obtain ⟨v, vs', hv, hr, rfl⟩ := mapM_cons_some hm
    refine .letOp (argVals := [v]) (v := v) (by simp [List.mapM_cons, hv]) ?_ ?_
    · simp [evalPrimOp, hw v List.mem_cons_self]
    · refine bindCopies_eval cs vs' _ ?_ (fun w hw' => hw w (List.mem_cons_of_mem _ hw'))
        (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) (by simpa using hE)
      rw [mapM_congr (fun y hy => ?_)]
      · exact hr
      · rw [lookup_bind]
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hy
        have : c'.2.2 ≠ c.1 := fun e => hd c List.mem_cons_self c' (List.mem_cons_of_mem _ hc') e.symm
        simp [this]

theorem evalLit_ne_ptr (l : Lit) (a : Addr) : (evalLit l == Val.ptr a) = false := by
  cases l <;> rfl

theorem mapM_length {f : VarId → Option Val} : ∀ {l : List VarId} {vs : List Val},
    l.mapM f = some vs → l.length = vs.length
  | [], vs, h => by simp at h; subst h; rfl
  | x :: l, vs, h => by
    obtain ⟨v, vs', _, hr, rfl⟩ := mapM_cons_some h
    simp [mapM_length hr]

theorem mapM_append {f : VarId → Option Val} : ∀ {l1 l2 : List VarId} {v1 v2 : List Val},
    l1.mapM f = some v1 → l2.mapM f = some v2 → (l1 ++ l2).mapM f = some (v1 ++ v2)
  | [], _, v1, _, h1, h2 => by simp at h1; subst h1; simpa using h2
  | x :: l1, l2, v1, v2, h1, h2 => by
    obtain ⟨v, vs', hv, hr, rfl⟩ := mapM_cons_some h1
    simp [List.mapM_cons, hv, mapM_append hr h2]

theorem objCopies_eq : ∀ (ob objs : List VarId), ob.length = objs.length →
    ((ob.zip objs).map fun (dst, src) => (dst, LNIRType.obj, src)).map (·.2.2) = objs ∧
    ((ob.zip objs).map fun (dst, src) => (dst, LNIRType.obj, src)).map (·.1) = ob
  | [], [], _ => ⟨rfl, rfl⟩
  | x :: ob, y :: objs, hl => by
    obtain ⟨h1, h2⟩ := objCopies_eq ob objs (by simpa using hl)
    simp [h1, h2]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem scCopies_eq : ∀ (sb scs : List (VarId × ScalarTy)), sb.length = scs.length →
    ((sb.zip scs).map fun ((dst, sTy), (src, _)) => (dst, LNIRType.scalar sTy, src)).map (·.2.2) =
      scs.map Prod.fst ∧
    ((sb.zip scs).map fun ((dst, sTy), (src, _)) => (dst, LNIRType.scalar sTy, src)).map (·.1) =
      sb.map Prod.fst
  | [], [], _ => ⟨rfl, rfl⟩
  | x :: sb, y :: scs, hl => by
    obtain ⟨h1, h2⟩ := scCopies_eq sb scs (by simpa using hl)
    simp [h1, h2]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-- **Static resolution of `cases` on a known constructor.** -/
theorem resolveCtor_sim {prog : ProgEnv} {J : JPEnv} {h : Heap} {env : VarEnv} {kenv : KnownEnv}
    {a : Addr} {o : HeapObj} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)}
    (hK : KValid kenv env h) (hl : h.lookup? a = some o) (ht : o.tag = tag)
    (hob : objs.mapM env.lookup? = some o.objs) (hsc1 : scs.map Prod.snd = o.scalars.map Prod.fst)
    (hsc2 : (scs.map Prod.fst).mapM env.lookup? =
      some (o.scalars.map fun p => Val.word p.1 (p.1.clamp p.2)))
    (hwf : ∀ v ∈ o.objs, valWellFormed h v = true) :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {b f : Code},
      matchCases (.ptr a) h env alts d = some (env', b) → rcFreeAltList alts = true → rcFreeOpt d = true →
      resolveCtorCases tag objs scs (foldCasesAltList kenv alts) (foldCasesOpt kenv d) = some f →
      ∃ K', KValid K' env' h ∧ rcFreeCode b = true ∧
        ∀ Q, OmniEval prog env' J h (foldCasesCode K' b) Q → OmniEval prog env J h f Q
  | [], d, env', b, f, hM, _, hd, hR => by
    cases d with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      simp only [foldCasesAltList, foldCasesOpt, resolveCtorCases, Option.some.injEq] at hR
      subst hR
      exact ⟨kenv, hK, hd, fun _ hE => hE⟩
  | .litAlt l body :: rest, d, env', b, f, hM, ha, hd, hR => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [matchCases, evalLit_ne_ptr, Bool.false_eq_true, ↓reduceIte] at hM
    simp only [foldCasesAltList, foldCasesAlt, resolveCtorCases] at hR
    exact resolveCtor_sim hK hl ht hob hsc1 hsc2 hwf hM ha.2 hd hR
  | .ctorAlt aTag ob sb body :: rest, d, env', b, f, hM, ha, hd, hR => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [matchCases, hl, ht] at hM
    simp only [foldCasesAltList, foldCasesAlt, resolveCtorCases] at hR
    by_cases hT : aTag = tag
    · subst hT
      simp only [beq_self_eq_true, ↓reduceIte] at hM hR
      by_cases hE : (ob.isEmpty && sb.isEmpty) = true
      · simp only [hE, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM hR
        obtain ⟨rfl, rfl⟩ := hM
        subst hR
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact ⟨kenv, hK, ha.1, fun _ hE => by simpa using hE⟩
      · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hM hR
        have hlen := mapM_length hob
        rw [hsc1, hlen] at hR
        split at hM
        · rename_i hc
          simp only [hc, ↓reduceIte] at hR
          simp only [Option.some.injEq, Prod.mk.injEq] at hM
          obtain ⟨rfl, rfl⟩ := hM
          split at hR
          · rename_i hchk
            simp only [Option.some.injEq] at hR
            subst hR
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨hl1, hl2⟩ := hc
            have hl2' : sb.length = scs.length := by
              have := List.length_eq_of_beq hl2
              simpa [← hsc1] using this
            obtain ⟨o1, o2⟩ := objCopies_eq ob objs (hl1.trans hlen.symm)
            obtain ⟨s1, s2⟩ := scCopies_eq sb scs hl2'
            refine ⟨_, kvalid_foldl_erase hK (fun y hy => bind_pairs_agree env ob o.objs _ _ y hy),
              ha.1, fun Q hQ => ?_⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at hchk
            refine bindCopies_eval _ (o.objs ++ o.scalars.map fun p => Val.word p.1 (p.1.clamp p.2)) env
              ?_ ?_ ?_ ?_
            · rw [List.map_append, o1, s1]; exact mapM_append hob hsc2
            · intro v hv
              rcases List.mem_append.mp hv with hv | hv
              · exact hwf v hv
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl
            · intro c hc c' hc' he
              have hc1 : c.1 ∈ ob ++ sb.map Prod.fst := by
                rw [← o2, ← s2, ← List.map_append]; exact List.mem_map_of_mem hc
              have hc2 : c'.2.2 ∈ objs ++ scs.map Prod.fst := by
                rw [← o1, ← s1, ← List.map_append]; exact List.mem_map_of_mem hc'
              exact hchk.2 c.1 hc1 (he ▸ hc2)
            · rw [List.map_append, o2, s2, List.zip_append hl1, List.foldl_append]
              exact hQ
          · cases hR
        · rename_i hc
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hR
          cases hR
    · have h1 : (tag == aTag) = false := by simpa using Ne.symm hT
      have h2 : (aTag == tag) = false := by simpa using hT
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hM hR
      exact resolveCtor_sim hK hl ht hob hsc1 hsc2 hwf hM ha.2 hd hR

/-- **Static resolution of `cases` on a known literal.** -/
theorem resolveLit_sim {h : Heap} {env : VarEnv} {kenv : KnownEnv} {l : Lit} (hK : KValid kenv env h) :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {b f : Code},
      matchCases (evalLit l) h env alts d = some (env', b) → rcFreeAltList alts = true →
      rcFreeOpt d = true → resolveLitCases l (foldCasesAltList kenv alts) (foldCasesOpt kenv d) = some f →
      ∃ K', KValid K' env' h ∧ rcFreeCode b = true ∧ f = foldCasesCode K' b ∧ env' = env
  | [], d, env', b, f, hM, _, hd, hR => by
    cases d with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      simp only [foldCasesAltList, foldCasesOpt, resolveLitCases, Option.some.injEq] at hR
      exact ⟨kenv, hK, hd, hR.symm, rfl⟩
  | .litAlt al body :: rest, d, env', b, f, hM, ha, hd, hR => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [matchCases, evalLit_normalized_beq] at hM
    simp only [foldCasesAltList, foldCasesAlt, resolveLitCases] at hR
    split at hM
    · rename_i hc
      simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM hR
      obtain ⟨rfl, rfl⟩ := hM
      exact ⟨kenv, hK, ha.1, hR.symm, rfl⟩
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hR
      exact resolveLit_sim hK hM ha.2 hd hR
  | .ctorAlt tag ob sb body :: rest, d, env', b, f, hM, ha, hd, hR => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [foldCasesAltList, foldCasesAlt, resolveLitCases] at hR
    cases l with
    | imm t =>
      simp only [evalLit, matchCases] at hM hR
      split at hM
      · rename_i hc
        simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM hR
        obtain ⟨rfl, rfl⟩ := hM
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        obtain ⟨⟨-, rfl⟩, rfl⟩ := hc
        exact ⟨kenv, hK, ha.1, by simpa using hR.symm, rfl⟩
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hR
        exact resolveLit_sim (l := .imm t) hK hM ha.2 hd hR
    | word s bv => simp [evalLit, matchCases] at hM
    | unit => simp [evalLit, matchCases] at hM

theorem scalarTy_beq_self (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

theorem scalarTy_beq_ne {s s' : ScalarTy} (hs : s ≠ s') : (s == s') = false := by
  cases s <;> cases s' <;> first | rfl | exact absurd rfl hs

/-- The scalar fields recorded by `alloc`, in a normalized environment. -/
theorem alloc_scalars {env : VarEnv} (hN : EnvNorm env) : ∀ {scs : List (VarId × ScalarTy)}
    {scPairs : List (ScalarTy × BitVec 64)},
    scs.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs →
    scs.map Prod.snd = scPairs.map Prod.fst ∧
      (scs.map Prod.fst).mapM env.lookup? = some (scPairs.map fun p => Val.word p.1 (p.1.clamp p.2))
  | [], scPairs, hm => by simp at hm; subst hm; simp
  | (x, s) :: scs, scPairs, hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨p, hp, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨rest, hr, hm⟩ := Option.bind_eq_some_iff.mp hm
    simp only [Option.pure_def, Option.some.injEq] at hm
    subst hm
    obtain ⟨h1, h2⟩ := alloc_scalars hN hr
    cases hx : env.lookup? x with
    | none => simp [hx] at hp
    | some v =>
      cases v with
      | word s' bv =>
        by_cases hs : s = s'
        · subst hs
          simp [hx, scalarTy_beq_self] at hp
          subst hp
          have hn : s.clamp bv = bv := lookup_norm hN hx
          refine ⟨by simp [h1], ?_⟩
          simp [List.mapM_cons, hx, h2, hn]
        · simp [hx, scalarTy_beq_ne hs] at hp
      | imm _ => simp [hx] at hp
      | ptr _ => simp [hx] at hp
      | unit => simp [hx] at hp

end LeanNative.Proofs.Passes.InlineFold
