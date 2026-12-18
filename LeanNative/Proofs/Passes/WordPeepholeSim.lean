import LeanNative.Proofs.Passes.WordPeepholeSimJP
import LeanNative.Proofs.Passes.ValNormPost

/-!
# WordPeephole: the `OmniEval` simulation (`LeanNative.Proofs.Passes.WordPeepholeSim`)

`peepholeCode_sim`: every reference derivation `OmniEval progR envR jpsR h c Q` yields
`OmniEval progO envO jpsO h (peepholeCode w nv c).1 Q` for the **same** `Q`, whenever

* every variable of `c` is below `B ≤ nv` (fresh temporaries are allocated from `nv`),
* `envO` agrees with `envR` below `B`, the facts `w` are sound in `envO`,
* `envO` and the heap hold only normalized words (the explicit fragment restriction:
  `addZeroCases_unnormalized_not_refines` shows it cannot be dropped),
* the join-point environments are related (`JpsRel`),
* `progO` is `progR` with every declaration rewritten by `runDecl`, under an external oracle
  that returns normalized results (`ExtNorm`).

The proof is by induction on the reference derivation. Callee bodies are handled by the
induction hypothesis for the callee's own derivation plus `OmniEval.norm_post`, which makes
call results normalized.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordPeepholeRules
open LeanNative.Proofs.Passes.ValNorm

theorem find_runDecl {decls : List Decl} {fn : String} {d : Decl}
    (h : decls.find? (·.name == fn) = some d) :
    (decls.map runDecl).find? (·.name == fn) = some (runDecl d) := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := rfl
  rw [this, h]; rfl

theorem find_runDecl_none {decls : List Decl} {fn : String}
    (h : decls.find? (·.name == fn) = none) : (decls.map runDecl).find? (·.name == fn) = none := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := rfl
  rw [this, h]; rfl

theorem runDecl_body (d : Decl) : (runDecl d).body = (peepholeCode [] (d.maxVar + 1) d.body).1 := rfl

theorem runDecl_params (d : Decl) : (runDecl d).params = d.params := rfl

theorem body_lt_maxVar (d : Decl) : d.body.maxVar < d.maxVar + 1 := by
  simp only [Decl.maxVar]; omega

theorem factHolds_litClamp {env : VarEnv} {x : VarId} {s : ScalarTy} {bv : BitVec 64} :
    FactHolds (env.bind x (evalLit (.word s (s.clamp bv)))) x (.constWord s (s.clamp bv)) := by
  simp [FactHolds, lb_self, evalLit, clamp_clamp]

theorem evalLit_clamp (s : ScalarTy) (bv : BitVec 64) :
    evalLit (.word s (s.clamp bv)) = evalLit (.word s bv) := by
  simp [evalLit, clamp_clamp]

/-- Fact update after `letOp dst ty newOp newArgs` (the `.op` branch of `peepholeCode`). -/
theorem opFacts_sound {w : WordEnv} {env : VarEnv} {h : Heap} {dst : VarId} {newOp : PrimOp}
    {newArgs : List VarId} {vs : List Val} {v : Val} (hF : FactsSound w env)
    (hA : newArgs.mapM env.lookup? = some vs) (hE : evalPrimOp newOp vs h = some v) :
    FactsSound
      (match (generalizing := false) newOp, newArgs with
        | .copy, [src] =>
          if dst == src then w
          else
            match lookupFact? w src with
            | some f => bindFact w dst f
            | none => eraseFact w dst
        | .bxor s, [a, b] => bindFact w dst (.xorPair s a b)
        | .not s, [a] => bindFact w dst (.bitNot s a)
        | .neg s, [a] => bindFact w dst (.arithNeg s a)
        | _, _ => eraseFact w dst)
      (env.bind dst v) := by
  split
  · rename_i src hA hE
    obtain ⟨w0, hsrc, rfl⟩ := mapM1 hA
    have hv := copy_inv hE; subst hv
    split
    · rename_i hds; simp only [beq_iff_eq] at hds; subst hds
      exact factsSound_foldl_erase_frame (xs := []) hF (frame_bind_same hsrc)
    · split
      · rename_i f hf
        exact factsSound_bind hF fun hs => factHolds_copy hsrc (lookupFact_sound hF hf) hs
      · exact factsSound_erase _ hF
  · rename_i s a b hA hE; exact factsSound_bind hF fun hs => factHolds_bxor hA hE hs
  · rename_i s a hA hE; exact factsSound_bind hF fun hs => factHolds_not hA hE hs
  · rename_i s a hA hE; exact factsSound_bind hF fun hs => factHolds_neg hA hE hs
  · exact factsSound_erase _ hF

theorem wordOpFacts_sound {w : WordEnv} {env : VarEnv} {h : Heap} {dst : VarId} {op : PrimOp}
    {args : List VarId} {vs : List Val} {v : Val} (hF : FactsSound w env) (hN : EnvNorm env)
    (hA : args.mapM env.lookup? = some vs) (hE : evalPrimOp op vs h = some v) :
    FactsSound (wordOpFacts w dst op args) (env.bind dst v) := by
  unfold wordOpFacts
  split
  · split
    · rename_i _ _ _ _ _ _ hc
      exact factsSound_bind hF fun hs => factHolds_addConst hF hN hc hA hE hs
    · exact factsSound_erase _ hF
  · split
    · rename_i _ _ _ _ _ _ hm
      exact factsSound_bind hF fun hs => factHolds_andMask hF hN hm hA hE hs
    · exact factsSound_erase _ hF
  · exact opFacts_sound hF hA hE

theorem scalars_bound {B m : Nat} {scs : List (VarId × ScalarTy)}
    (h : scs.foldl (fun acc (v, _) => max acc v) m < B) : m < B ∧ ∀ p ∈ scs, p.1 < B :=
  ⟨Nat.lt_of_le_of_lt (foldl_maxf_ge_init Prod.fst scs m) h,
    fun _ hp => Nat.lt_of_le_of_lt (le_foldl_maxf Prod.fst m hp) h⟩

/-- **WordPeephole simulation.** See the module docstring for the hypotheses. -/
theorem peepholeCode_sim {progR progO : ProgEnv}
    (hDecls : progO.decls = progR.decls.map runDecl) (hExtEq : progO.extCall = progR.extCall)
    (hExtN : ExtNorm progO) {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {c : Code}
    {Q : Val → Heap → Prop} (hE : OmniEval progR envR jpsR h c Q) :
    ∀ (w : WordEnv) (nv B : Nat) (envO : VarEnv) (jpsO : JPEnv),
      c.maxVar < B → B ≤ nv → Agree B envR envO → FactsSound w envO → EnvNorm envO →
      HeapNorm h → JpsRel jpsR jpsO →
      OmniEval progO envO jpsO h (peepholeCode w nv c).1 Q := by
  induction hE with
  | @ret env jps h x v Q hx hwf hQ =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar] at hB
    exact .ret (by rw [hA x hB]; exact hx) hwf hQ
  | @letLit env jps h dst ty lit k Q hk ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hkB : k.maxVar < B := by omega
    cases lit
    case word s bv =>
      exact .letLit (ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA)
        (factsSound_bind hF fun _ => factHolds_lit) (bind_norm hN (evalLit_norm _)) hH hJ)
    all_goals exact .letLit (ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA) (factsSound_erase _ hF)
        (bind_norm hN (evalLit_norm _)) hH hJ)
  | @letOp env jps h dst ty op args argVals v k Q hargs hop hk ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hargsB : ∀ x ∈ args, x < B := fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.2.1
    have hargsO : args.mapM envO.lookup? = some argVals := by rw [agree_mapM hA hargsB]; exact hargs
    have hvN : ValNorm v := evalPrimOp_norm (mapM_norm hN hargsO) hH hop
    have hkB : k.maxVar < B := by omega
    have hS := rewriteOp_sound hF hN hargsO hop
    simp only [peepholeCode]
    generalize hrw : rewriteOp w op args = rs at hS
    rcases rs with ⟨(⟨s, bv⟩ | n | _)⟩ | ⟨newOp, newArgs⟩ | ⟨s, bv, newOp, src⟩ | ⟨(⟨s, bv⟩ | n | _), newOp, lhs⟩ <;>
      dsimp only
    · simp only [StepSound] at hS
      refine .letLit ?_
      rw [evalLit_clamp, hS]
      exact ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA)
        (factsSound_bind hF fun _ => by rw [← hS]; exact factHolds_lit) (bind_norm hN hvN) hH hJ
    · simp only [StepSound] at hS
      refine .letLit ?_
      rw [hS]
      exact ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA) (factsSound_erase _ hF)
        (bind_norm hN hvN) hH hJ
    · simp only [StepSound] at hS
      refine .letLit ?_
      rw [hS]
      exact ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA) (factsSound_erase _ hF)
        (bind_norm hN hvN) hH hJ
    · obtain ⟨vs, hvs, hev⟩ := hS
      exact .letOp hvs hev (ih _ nv B _ jpsO hkB hnv (agree_bind dst _ hA)
        (wordOpFacts_sound hF hN hvs hev) (bind_norm hN hvN) hH hJ)
    · obtain ⟨va, hsrc, hev⟩ := hS
      let tmp := max nv (src + 1)
      have hBtmp : B ≤ tmp := Nat.le_trans hnv (Nat.le_max_left _ _)
      have hlt : src < tmp := Nat.le_max_right _ _
      have hargs' : [src, tmp].mapM (envO.bind tmp (evalLit (.word s bv))).lookup? =
          some [va, evalLit (.word s bv)] := by
        simp [lb_ne (Nat.ne_of_lt hlt), hsrc, lb_self]
      have hF' := factsSound_bind (x := tmp) hF fun _ => factHolds_lit (s := s) (bv := bv)
      have hN' := bind_norm (x := tmp) hN (evalLit_norm (.word s bv))
      refine .letLit ?_
      rw [evalLit_clamp]
      exact .letOp hargs' hev (ih _ (tmp + 1) B _ jpsO hkB (Nat.le_succ_of_le hBtmp)
        (agree_bind dst v (agree_bind_high _ hBtmp hA))
        (wordOpFacts_sound hF' hN' hargs' hev) (bind_norm hN' hvN) hH hJ)
    · obtain ⟨va, hla, hev⟩ := hS
      have hlhs : lhs < nv := Nat.lt_of_lt_of_le (hargsB lhs (rewriteOp_litThenOp hrw).1) hnv
      refine .letLit (.letOp (argVals := [va, evalLit (.word s bv)]) ?_ hev ?_)
      · simp [lb_ne (Nat.ne_of_lt hlhs), hla, lb_self, evalLit_clamp]
      · exact ih _ (nv + 1) B _ jpsO hkB (Nat.le_succ_of_le hnv)
          (agree_bind dst v (agree_bind_high _ hnv hA))
          (factsSound_erase v (factsSound_bind hF fun _ => factHolds_litClamp))
          (bind_norm (bind_norm hN (evalLit_norm _)) hvN) hH hJ
    all_goals (obtain ⟨_, _, _, hl⟩ := rewriteOp_litThenOp hrw; cases hl)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hobjs hscs hal hk ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    obtain ⟨hm1, hsc⟩ := scalars_bound hB.1
    have hobjsO : objs.mapM envO.lookup? = some objVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) (by omega)]; exact hobjs
    obtain ⟨hvN, hH'⟩ := heapAlloc_norm hH (mapM_norm hN hobjsO) hal
    simp only [peepholeCode]
    exact .alloc hobjsO ((agree_scalars hA hsc).trans hscs) hal
      (ih _ nv B _ jpsO hB.2 hnv (agree_bind dst v hA) (factsSound_erase v hF) (bind_norm hN hvN) hH' hJ)
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hslot hobjs hscs hre hk ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    obtain ⟨hm1, hsc⟩ := scalars_bound hB.1
    have hobjsO : objs.mapM envO.lookup? = some objVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) (by omega)]; exact hobjs
    obtain ⟨hvN, hH'⟩ := heapReuse_norm hH (mapM_norm hN hobjsO) hre
    simp only [peepholeCode]
    exact .reuse (by rw [hA slot (by omega)]; exact hslot) hobjsO
      ((agree_scalars hA hsc).trans hscs) hre
      (ih _ nv B _ jpsO hB.2 hnv (agree_bind dst v hA) (factsSound_erase v (factsSound_erase_same hF))
        (bind_norm hN hvN) hH' hJ)
  | @rcInc env jps h h' src v n k Q hsrc hinc hk ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    exact .rcInc (by rw [hA src hB.1]; exact hsrc) hinc
      (ih w nv B envO jpsO hB.2 hnv hA hF hN (heapRcInc_norm hH hinc) hJ)
  | @rcDec env jps h h' src v n k Q hsrc hdec hk ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    exact .rcDec (by rw [hA src hB.1]; exact hsrc) hdec
      (ih _ nv B envO jpsO hB.2 hnv hA (factsSound_erase_same hF) hN (heapRcDec_norm hH hdec) hJ)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hargs hfind hbind hbody hk ihb ihk =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hargsO : args.mapM envO.lookup? = some argVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.2.1]; exact hargs
    have hargN := mapM_norm hN hargsO
    have hcN : EnvNorm calleeEnv := bindParamList_norm hargN (fun _ h => absurd h List.not_mem_nil) hbind
    have hbodyO := ihb [] (d.maxVar + 1) (d.maxVar + 1) calleeEnv [] (body_lt_maxVar d) (Nat.le_refl _)
      (fun _ _ => rfl) (factsSound_nil _) hcN hH (by simp [JpsRel])
    have hpost := OmniEval.norm_post hExtN hbodyO hcN (by simp [JpsNorm]) hH
    simp only [peepholeCode]
    refine .callInternal hargsO (by rw [hDecls]; exact find_runDecl hfind) (by rw [runDecl_params]; exact hbind)
      (by rw [runDecl_body]; exact hpost) ?_
    rintro v hMid ⟨hQ, hvN, hMN⟩
    exact ihk v hMid hQ _ nv B _ jpsO hB.2.2 hnv (agree_bind dst v hA) (factsSound_erase v hF)
      (bind_norm hN hvN) hMN hJ
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hargs hnone hext hk ihk =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    have hargsO : args.mapM envO.lookup? = some argVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.2.1]; exact hargs
    have hextO : progO.extCall fn argVals h Qmid := by rw [hExtEq]; exact hext
    simp only [peepholeCode]
    refine .callExtern hargsO (by rw [hDecls]; exact find_runDecl_none hnone)
      (hExtN _ _ _ _ hextO (mapM_norm hN hargsO) hH) ?_
    rintro v hMid ⟨hQ, hvN, hMN⟩
    exact ihk v hMid hQ _ nv B _ jpsO hB.2.2 hnv (agree_bind dst v hA) (factsSound_erase v hF)
      (bind_norm hN hvN) hMN hJ
  | @cases env jps h scrut scrutVal alts dflt env' branch Q hs hm hbr ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    unfold Code.maxVar at hB
    simp only [Nat.max_lt] at hB
    obtain ⟨envO', w', nv', hmO, hA', hF', hnv', hbrB⟩ :=
      matchCases_sim hA hF alts dflt nv hnv hB.2.1 (fun c hc => by subst hc; exact hB.2.2) hm
    simp only [peepholeCode]
    exact .cases (by rw [hA scrut hB.1]; exact hs) hmO
      (ih w' nv' B envO' jpsO hbrB hnv' hA' hF' (matchCases_norm hN hH hmO) hH hJ)
  | @jp env jps h id params body k Q hk ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    simp only [peepholeCode]
    refine .jp (ih w _ B envO _ hB.2.2 (Nat.le_trans hnv (peepholeCode_mono _ nv body)) hA hF hN hH ?_)
    exact ⟨⟨rfl, rfl, hJ, w, B, nv, hnv, hB.2.1, hA, hF, hN, rfl⟩, jpsRel_filter id hJ⟩
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hargs hfind hbind hbody ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar] at hB
    have hargsO : args.mapM envO.lookup? = some argVals := by
      rw [agree_mapM hA fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB]; exact hargs
    obtain ⟨e2, hfind2, hR⟩ := jpsRel_find id hJ hfind
    obtain ⟨i', ps', capO, cjO, bodyO⟩ := e2
    have hR' := hR
    simp only [JPRel] at hR'
    obtain ⟨hi, hp, hJc, w0, B0, nv0, hB0, hbB0, hAc, hFc, hNc, rfl⟩ := hR'
    subst hi hp
    obtain ⟨o, hbindO, hAo⟩ := agree_bindParamList hAc hbind
    simp only [peepholeCode]
    refine .jmp hargsO hfind2 hbindO ?_
    refine ih (jpFacts params w0) nv0 B0 o _ hbB0 hB0 hAo ?_
      (bindParamList_norm (mapM_norm hN hargsO) hNc hbindO) hH ?_
    · rw [jpFacts_eq]; exact factsSound_foldl_erase_frame hFc (frame_bindParamList hbindO)
    · simp only [JpsRel]; exact ⟨hR, jpsRel_filter id hJc⟩
  | @guardTrue env jps h cond fast rf Q hg hf ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    simp only [peepholeCode]
    exact .guardTrue
      (by rw [agree_evalGuard hA cond fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.1]; exact hg)
      (ih w nv B envO jpsO hB.2.1 hnv hA hF hN hH hJ)
  | @guardFalse env jps h cond fast rf Q hg hr ih =>
    intro w nv B envO jpsO hB hnv hA hF hN hH hJ
    simp only [Code.maxVar, Nat.max_lt] at hB
    simp only [peepholeCode]
    exact .guardFalse
      (by rw [agree_evalGuard hA cond fun x hx => Nat.lt_of_le_of_lt (le_foldl_max 0 hx) hB.1]; exact hg)
      (ih w _ B envO jpsO hB.2.2 (Nat.le_trans hnv (peepholeCode_mono _ nv fast)) hA hF hN hH hJ)

end LeanNative.Proofs.Passes.WordPeepholeSim
