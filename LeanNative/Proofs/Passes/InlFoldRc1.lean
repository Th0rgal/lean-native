import LeanNative.Proofs.Passes.InlineFoldSim

/-!
# `cases` folding on reuse-free code: matching and static resolution (`InlFoldRc1`)

`InlineFoldCases` proves `matchCases_fold`, `resolveCtor_sim` and `resolveLit_sim` for `RcFree`
code (no `rcDec`, no `reuse`). The fragment predicate is only passed through to the chosen
branch, so the same proofs work for the larger **reuse-free** fragment (`rcDec` allowed).
`FJPRelR` is `FJPRel` with the reuse-free body condition.
-/

namespace LeanNative.Proofs.Passes.InlFoldRc

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.InlineFold
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

mutual
def reuseFreeAlt : Alt Code → Bool
  | .ctorAlt _ _ _ b => reuseFreeCode b
  | .litAlt _ b => reuseFreeCode b

def reuseFreeAltList : List (Alt Code) → Bool
  | [] => true
  | a :: r => reuseFreeAlt a && reuseFreeAltList r

def reuseFreeOpt : Option Code → Bool
  | none => true
  | some c => reuseFreeCode c

/-- No `reuse` anywhere in the code (`rcDec` and `rcInc` are allowed). -/
def reuseFreeCode : Code → Bool
  | .letLit _ _ _ k => reuseFreeCode k
  | .letOp _ _ _ _ k => reuseFreeCode k
  | .alloc _ _ _ _ k => reuseFreeCode k
  | .reuse .. => false
  | .rcInc _ _ k => reuseFreeCode k
  | .rcDec _ _ k => reuseFreeCode k
  | .call _ _ _ _ k => reuseFreeCode k
  | .cases _ alts d => reuseFreeAltList alts && reuseFreeOpt d
  | .jp _ _ b k => reuseFreeCode b && reuseFreeCode k
  | .jmp _ _ => true
  | .guard _ f r => reuseFreeCode f && reuseFreeCode r
  | .ret _ => true
  | .unreachable => true
end

/-- **The reuse-free fragment** (checked). -/
def ReuseFree (m : Module) : Prop := ∀ d ∈ m.decls, reuseFreeCode d.body = true

instance : DecidablePred ReuseFree := fun m =>
  inferInstanceAs (Decidable (∀ d ∈ m.decls, _ = true))

/-- A kept `cases` picks the folded copy of the reference branch. -/
theorem matchCases_foldR {s : Val} {h : Heap} {env : VarEnv} {kenv : KnownEnv} (hK : KValid kenv env h) :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {b : Code},
      matchCases s h env alts d = some (env', b) → reuseFreeAltList alts = true → reuseFreeOpt d = true →
      ∃ K', KValid K' env' h ∧ reuseFreeCode b = true ∧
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
    simp only [reuseFreeAltList, reuseFreeAlt, Bool.and_eq_true] at ha
    simp only [foldCasesAltList, foldCasesAlt, matchCases] at hM ⊢
    split at hM
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      exact ⟨kenv, hK, ha.1, by simp [hc]⟩
    · rename_i hc
      obtain ⟨K', h1, h2, h3⟩ := matchCases_foldR hK hM ha.2 hd
      exact ⟨K', h1, h2, by simp [hc, h3]⟩
  | .ctorAlt tag ob sb body :: rest, d, env', b, hM, ha, hd => by
    simp only [reuseFreeAltList, reuseFreeAlt, Bool.and_eq_true] at ha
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
        obtain ⟨K', h1, h2, h3⟩ := matchCases_foldR hK hM ha.2 hd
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
          obtain ⟨K', h1, h2, h3⟩ := matchCases_foldR hK hM ha.2 hd
          exact ⟨K', h1, h2, by simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact h3⟩
    · cases hM


/-- **Static resolution of `cases` on a known constructor.** -/
theorem resolveCtor_simR {prog : ProgEnv} {J : JPEnv} {h : Heap} {env : VarEnv} {kenv : KnownEnv}
    {a : Addr} {o : HeapObj} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)}
    (hK : KValid kenv env h) (hl : h.lookup? a = some o) (ht : o.tag = tag)
    (hob : objs.mapM env.lookup? = some o.objs) (hsc1 : scs.map Prod.snd = o.scalars.map Prod.fst)
    (hsc2 : (scs.map Prod.fst).mapM env.lookup? =
      some (o.scalars.map fun p => Val.word p.1 (p.1.clamp p.2)))
    (hwf : ∀ v ∈ o.objs, valWellFormed h v = true) :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {b f : Code},
      matchCases (.ptr a) h env alts d = some (env', b) → reuseFreeAltList alts = true → reuseFreeOpt d = true →
      resolveCtorCases tag objs scs (foldCasesAltList kenv alts) (foldCasesOpt kenv d) = some f →
      ∃ K', KValid K' env' h ∧ reuseFreeCode b = true ∧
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
    simp only [reuseFreeAltList, reuseFreeAlt, Bool.and_eq_true] at ha
    simp only [matchCases, evalLit_ne_ptr, Bool.false_eq_true, ↓reduceIte] at hM
    simp only [foldCasesAltList, foldCasesAlt, resolveCtorCases] at hR
    exact resolveCtor_simR hK hl ht hob hsc1 hsc2 hwf hM ha.2 hd hR
  | .ctorAlt aTag ob sb body :: rest, d, env', b, f, hM, ha, hd, hR => by
    simp only [reuseFreeAltList, reuseFreeAlt, Bool.and_eq_true] at ha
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
      exact resolveCtor_simR hK hl ht hob hsc1 hsc2 hwf hM ha.2 hd hR

/-- **Static resolution of `cases` on a known literal.** -/
theorem resolveLit_simR {h : Heap} {env : VarEnv} {kenv : KnownEnv} {l : Lit} (hK : KValid kenv env h) :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {b f : Code},
      matchCases (evalLit l) h env alts d = some (env', b) → reuseFreeAltList alts = true →
      reuseFreeOpt d = true → resolveLitCases l (foldCasesAltList kenv alts) (foldCasesOpt kenv d) = some f →
      ∃ K', KValid K' env' h ∧ reuseFreeCode b = true ∧ f = foldCasesCode K' b ∧ env' = env
  | [], d, env', b, f, hM, _, hd, hR => by
    cases d with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      simp only [foldCasesAltList, foldCasesOpt, resolveLitCases, Option.some.injEq] at hR
      exact ⟨kenv, hK, hd, hR.symm, rfl⟩
  | .litAlt al body :: rest, d, env', b, f, hM, ha, hd, hR => by
    simp only [reuseFreeAltList, reuseFreeAlt, Bool.and_eq_true] at ha
    simp only [matchCases, evalLit_normalized_beq] at hM
    simp only [foldCasesAltList, foldCasesAlt, resolveLitCases] at hR
    split at hM
    · rename_i hc
      simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM hR
      obtain ⟨rfl, rfl⟩ := hM
      exact ⟨kenv, hK, ha.1, hR.symm, rfl⟩
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hR
      exact resolveLit_simR hK hM ha.2 hd hR
  | .ctorAlt tag ob sb body :: rest, d, env', b, f, hM, ha, hd, hR => by
    simp only [reuseFreeAltList, reuseFreeAlt, Bool.and_eq_true] at ha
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
        exact resolveLit_simR (l := .imm t) hK hM ha.2 hd hR
    | word s bv => simp [evalLit, matchCases] at hM
    | unit => simp [evalLit, matchCases] at hM


mutual
/-- An optimized join point is the reference one with its body folded under literal facts (reuse-free body). -/
def FJPRelR : JPEntry → JPEntry → Prop
  | .mk i ps cap cj b, .mk i' ps' cap' cj' b' =>
    i' = i ∧ ps' = ps ∧ cap' = cap ∧ FJpsRelR cj cj' ∧ reuseFreeCode b = true ∧
      ∃ K, b' = foldCasesCode K b ∧ LitK K cap ps

/-- Pointwise `FJPRelR`. -/
def FJpsRelR : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => FJPRelR a b ∧ FJpsRelR r s
  | _, _ => False
end

theorem fjpRelR_id : ∀ {a b : JPEntry}, FJPRelR a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [FJPRelR] at h; simp [JPEntry.id, h.1]

theorem fjpsRelR_filter (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, FJpsRelR l1 l2 →
      FJpsRelR (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => trivial
  | a :: r, b :: s, h => by
    have hid := fjpRelR_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, fjpsRelR_filter id h.2⟩
    · exact fjpsRelR_filter id h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem fjpsRelR_find (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, FJpsRelR l1 l2 →
      l1.find? (fun e => e.id == id) = some e1 →
      ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ FJPRelR e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    have hid := fjpRelR_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact fjpsRelR_find id hR.2 h
  | _ :: _, [], _, hR, _ => hR.elim

end LeanNative.Proofs.Passes.InlFoldRc
