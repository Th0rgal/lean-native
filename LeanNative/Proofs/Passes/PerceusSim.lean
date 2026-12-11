import LeanNative.Proofs.Passes.PerceusCancel
import LeanNative.Proofs.Passes.PerceusSimJP

/-!
# The Perceus simulation (`LeanNative.Proofs.Passes.PerceusSim`)

`perceus_sim`: on code that is `FusionFree` for the current `objVars` (`siteCode noFuseSite`),
every reference evaluation is matched by an evaluation of `perceusCode ov c` from any related
optimized state, with the postcondition transported along the address renaming (`Lift`).

The proof follows `omniEval_rename`. The `rcInc` case goes through `incOut_eval`: zero elision
is exact, merging is exact, and borrow cancellation holds up to the identity renaming, which
`lift_comp` absorbs. The `rcDec` case is exact because no site fuses
(`perceusCode_rcDec_noFuse`). The address-insensitivity hypothesis `ExtRename` is needed for
external calls and for borrow cancellation.
-/

namespace LeanNative.Proofs.Passes.PerceusSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusFrag

theorem orLift_lift {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO)
    {Q : Val → Heap → Prop} {v : Val} {h : Heap} (hq : OrLift n₀ hO.nextAddr (Lift n₀ ρ Q) v h) :
    Lift n₀ ρ Q v h := by
  rcases hq with hq | hq
  · exact hq
  · exact lift_comp (fun a b hab => idBelow_of_lt (H.bound a b hab).2) hq

/-- **The Perceus simulation** on `FusionFree` code, for an address-insensitive oracle. -/
theorem perceus_sim {n₀ : Nat} {progR progO : ProgEnv}
    (hDecls : progO.decls = progR.decls.map runDecl)
    (hFF : ∀ d ∈ progR.decls, siteCode noFuseSite (initObjs d) d.body = true)
    (hExtEq : progO.extCall = progR.extCall) (hX : ExtRename n₀ progO)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR envR jpsR hR c Q) :
    ∀ {ρ : AMap} {hO : Heap} {envO : VarEnv} {jpsO : JPEnv} {ov : List VarId},
      HeapRel n₀ ρ hR hO → EnvRel ρ [] envR envO → PJpsRel ρ jpsR jpsO →
      siteCode noFuseSite ov c = true →
      OmniEval progO envO jpsO hO (perceusCode ov c) (Lift n₀ ρ Q) := by
  have hnil : ∀ x, x ∉ ([] : List VarId) := fun _ hm => absurd hm List.not_mem_nil
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro ρ hO envO jpsO ov H hE hJ _
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE (hnil x) hl
    exact .ret hlw ((valWellFormed_rel H hv).trans hw) ⟨ρ, aext_refl ρ, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    exact .letLit (ih H (envRel_bind' dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE) hJ hS)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_rel H hvs he
    exact .letOp hm' he' (ih H (envRel_bind' dst hv hE) hJ hS)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hs' := scalars_rel hE (fun p _ => hnil p.1) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel' H hvs ha
    exact .alloc hm' hs' ha' (OmniEval.mono (ih H' (envRel_bind' dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) (pjpsRel_mono hext hJ) hS)
      (fun _ _ hq => lift_mono hext hq))
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE (hnil slot) hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hs' := scalars_rel hE (fun p _ => hnil p.1) hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_rel H hsv hvs ha
    exact .reuse hsl' hm' hs' ha' (OmniEval.mono (ih H' (envRel_bind' dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) (pjpsRel_mono hext hJ) hS)
      (fun _ _ hq => lift_mono hext hq))
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    simp only [siteCode] at hS
    rw [perceusCode_rcInc]
    by_cases hn : n = 0
    · subst hn
      obtain rfl := PerceusRC.heapRcInc_zero hi
      exact ih H hE hJ hS
    · have hn' : (n == 0) = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, hl', hv⟩ := envRel_lookup hE (hnil src) hl
      obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H hv hi
      have hb : ∀ a b, ρ a = some b → b < hO.nextAddr := fun a b e => (H.bound a b e).2
      exact OmniEval.mono (incOut_eval hX hn hl' hi' (heapRel_self H) (envRel_self H hE)
        (pjpsRel_self hb hJ) (ih H' hE hJ hS)) (fun _ _ hq => orLift_lift H hq)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    simp only [siteCode, Bool.and_eq_true] at hS
    rw [perceusCode_rcDec_noFuse hS.2]
    by_cases hn : n = 0
    · subst hn
      obtain rfl := PerceusRC.heapRcDec_zero hi
      exact ih H hE hJ hS.1
    · have hn' : (n == 0) = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, hl', hv⟩ := envRel_lookup hE (hnil src) hl
      obtain ⟨hO', hi', H'⟩ := heapRcDec_rel H hv hi
      exact .rcDec hl' hi' (ih H' hE hJ hS.1)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro ρ hO envO jpsO ov H hE hJ hS
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    have hf' : progO.decls.find? (·.name == fn) = some (runDecl d) := by
      rw [hDecls]; exact find_runDecl hf
    have hSd := hFF d (List.mem_of_find?_eq_some hf)
    refine .callInternal hm' hf' hb' (ihb H hEc trivial hSd) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    exact OmniEval.mono (ihk v hR' hq H' (envRel_bind' dst hv (envRel_mono hext (fun _ hm => hm) hE))
      (pjpsRel_mono hext hJ) hS) (fun _ _ hq => lift_mono hext hq)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro ρ hO envO jpsO ov H hE hJ hS
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    have hf' : progO.decls.find? (·.name == fn) = none := by
      rw [hDecls]; exact find_runDecl_none hf
    rw [← hExtEq] at hx
    refine .callExtern hm' hf' (hX fn argVals ws h hO ρ Qmid hx H hvs) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    exact OmniEval.mono (ihk v hR' hq H' (envRel_bind' dst hv (envRel_mono hext (fun _ hm => hm) hE))
      (pjpsRel_mono hext hJ) hS) (fun _ _ hq => lift_mono hext hq)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    simp only [siteCode, Bool.and_eq_true] at hS
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE (hnil scrut) hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_rel H hE hsv
      (fun a a' => a' = perceusAlt ov a ∧ a ∈ alts)
      (fun c c' => c' = perceusCode ov c ∧ default? = some c)
      (dO := perceusOpt ov default?) (altsRel_perceus ov alts) (fun c hc => ⟨perceusCode ov c, by rw [hc]; rfl, rfl, hc⟩) hmc
    refine .cases hl' hmc' ?_
    rcases hor with ⟨a, a', -, ⟨rfl, hmem⟩, rfl, rfl, hE'⟩ | ⟨⟨rfl, hd⟩, hE'⟩
    · rw [altBody_perceusAlt]
      exact ih H hE' hJ (siteAltList_mem hS.1 hmem)
    · subst hd
      exact ih H hE' hJ hS.2
  | @jp env jps h id params body k Q _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    simp only [siteCode, Bool.and_eq_true] at hS
    exact .jp (ih H hE ⟨⟨rfl, rfl, hJ, hE, _, rfl, hS.1⟩, pjpsRel_filter id hJ⟩ hS.2)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro ρ hO envO jpsO ov H hE hJ _
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y _ => hnil y) hm
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, hf', hrel⟩ := pjpsRel_find id hJ hf
    simp only [PJPRel] at hrel
    obtain ⟨rfl, rfl, hJc, hEc, ovb, rfl, hSb⟩ := hrel
    obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hEc hb
    exact .jmp hm' hf' hb' (ih H hE' ⟨⟨rfl, rfl, hJc, hEc, ovb, rfl, hSb⟩, pjpsRel_filter id hJc⟩ hSb)
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    simp only [siteCode, Bool.and_eq_true] at hS
    exact .guardTrue ((evalGuard_rel H hE cond (fun x _ => hnil x)).trans hg) (ih H hE hJ hS.1)
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    intro ρ hO envO jpsO ov H hE hJ hS
    simp only [siteCode, Bool.and_eq_true] at hS
    exact .guardFalse ((evalGuard_rel H hE cond (fun x _ => hnil x)).trans hg) (ih H hE hJ hS.2)

end LeanNative.Proofs.Passes.PerceusSim
