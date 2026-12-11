import LeanNative.Proofs.Ingest.IngestSimCallLocal
import LeanNative.Proofs.Ingest.IngestSoundness

/-!
# Track C (stream C2): the call-step interfaces `FapLocalSim` and `FapExtSim`

Proofs of C4's interface statements (`IngestSoundness`, not edited here), so that `ingest_sound` can be used
without them as hypotheses (`IngestSoundFinal.ingest_sound_final`).

* `fapExtSim_holds`: ingest takes the `CalleeInfo` branch (`calleeCoveredB` with no local body ⇒ tabled);
  `OracleAgree` (a) gives the `LNIR0` oracle step at `calleeCallSym` on the kept arguments, or at
  `__lnir_const_<sym>` with no arguments (constant-wrapper path); `MangleInjective` makes both symbols miss
  `progN.decls` (a non-extern callee named like a nullary local declaration calls that declaration's mangled
  name, which `ingestDecls` never lowers: `mangle_nullary_not_lowered`), so `callExtern` applies.
* `fapLocalSim_holds`: tabled route (`localTabledOK`, `tabledLocal_callSym`, keep mask = non-`lcVoid`
  parameters) and untabled route (no shim name, mangled name, `stripWorldArgs` is the identity under
  `NoUnit`). Either way `callInternal` finds `dd`'s lowering, binds its parameters, and runs the lowered
  body by `CalleeEntry` (at `bindParams`' entry context, through the world prefix by `decl_entry_world'`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

theorem bindL_length : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (vs : List Val) (ρ ρ' : LEnv),
    bindL? ps vs ρ = some ρ' → ps.length = vs.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [bindL?] at h
  | _ :: _, [], _, _, h => by simp [bindL?] at h
  | _ :: ps, _ :: vs, _, _, h => by
    simp only [bindL?] at h
    simp [bindL_length ps vs _ _ h]

theorem eraseWorld_noWorld : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (vs : List Val),
    (∀ p ∈ ps, classifyImpureType? p.type ≠ .ok .unit) → ps.length = vs.length → eraseWorld ps vs = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: ps, v :: vs, hn, hl => by
    have hw : isWorldParam p = false := by
      unfold isWorldParam
      split
      · rename_i h; exact absurd h (hn p (List.mem_cons_self ..))
      · rfl
    simp only [eraseWorld, hw, Bool.false_eq_true, ↓reduceIte]
    rw [eraseWorld_noWorld ps vs (fun q hq => hn q (List.mem_cons_of_mem _ hq)) (by simpa using hl)]

theorem VarAgree.resolvedA {ctx ctx1 : IngestCtx} {ρ : LEnv} {env env' : VarEnv}
    (hA : VarAgree ctx ρ env) (hw : CtxWF ctx) (hb : BumpOf ctx ctx1)
    (he : ∀ x, x < ctx.nextVar → env'.lookup? x = env.lookup? x) : VarAgree ctx1 ρ env' :=
  varAgreeEx_nil.1 ((varAgreeEx_nil.2 hA).resolved hw hb he)

theorem argsAvoid_nil (args : List (Lean.Compiler.LCNF.Arg .impure)) : ArgsAvoid [] args :=
  fun _ _ h => by cases h

/-- **C4's `FapExtSim` holds** (tabled callee and constant-wrapper paths). -/
theorem fapExtSim_holds {lp : LProg} {progN : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)} : FapExtSim lp progN pkgPfx callees := by
  intro hm hs hO jpsN ρ h d fn args vs k Q Qmid hv hvs hnp hfl hext hcov hdst n ctx c ctx' env hK hl hw _ hA hcal
  obtain ⟨hmp, hcase⟩ := lower_let_fap_nonprim_cases (pf := rfl) hv hnp hl
  obtain ⟨info, htab⟩ := covered_ext hcov (by rw [← findLocal_eq]; exact hfl) hmp
  have hlc : ctx.lookupCallee? fn = some info := by rw [lookupCallee_eq, hcal.1]; exact htab
  obtain ⟨e, he, he1, rfl⟩ := tabled_key htab
  have hO1 := hO.1 fn e.2 htab vs h Qmid hext
  rcases hcase with ⟨info', hc', hn, dstTy, argIds, ctx1, wrap, k', hty, hr, hk, rfl⟩ |
      ⟨info', hc', hn, dstTy, k', hty, hk, rfl⟩ | ⟨hc', -⟩
  · rw [hlc, Option.some.injEq] at hc'
    subst hc'
    rw [hn] at hO1
    simp only [Bool.false_eq_true, ↓reduceIte] at hO1
    have hmiss : progN.decls.find? (·.name == calleeCallSym e.2) = none := by
      by_cases hloc : fn ∈ lp.decls.map (·.name) ∧ e.2.isExtern = false
      · have hsym := mangleInjective_callSym_local hs he (he1 ▸ hloc.1) hloc.2
        rw [hsym, he1]
        obtain ⟨d0, hd0, hn0⟩ := List.mem_map.1 hloc.1
        have he0 : d0.params.isEmpty = true := by
          rw [findLocal_eq, findLocalIn, List.find?_eq_none] at hfl
          have := hfl d0 hd0
          simpa [hn0] using this
        apply find_none_of_not_mem
        rw [ingestDecls_names hm, ← hn0]
        exact mangle_nullary_not_lowered _ (mangleInjective_nodup hs) d0 hd0 he0
      · apply ingestDecls_find_none hm
        refine mangleInjective_callSym hs he ?_
        rw [he1]
        by_cases hx : e.2.isExtern = true
        · exact Or.inr hx
        · exact Or.inl fun hmem => hloc ⟨hmem, by simpa using hx⟩
    have hb := resolveArgs_bump _ _ hr
    refine resolveArgs_simEx (S := []) _ args.toList ctx argIds ctx1 wrap vs env hr hvs
      (varAgreeEx_nil.2 hA) (argsAvoid_nil _) hw ?_
    intro env' hlow hids
    refine .callExtern (Qmid := Qmid) (mapM_keepArgs _ _ _ hids) hmiss hO1 ?_
    intro v hMid hq
    exact hK v hMid hq n ctx1 dstTy _ _ _ hb hty hk ((hA.resolvedA hw hb hlow).bind (hb.wf hw) _ _ _)
  · rw [hlc, Option.some.injEq] at hc'
    subst hc'
    rw [hn] at hO1
    simp only [↓reduceIte] at hO1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
    have hmiss := ingestDecls_find_none hm (mangleInjective_constRead hs he hn.1 hn.2)
    refine .callExtern (argVals := []) (Qmid := Qmid) rfl hmiss hO1 ?_
    intro v hMid hq
    exact hK v hMid hq n ctx dstTy _ _ _ (BumpOf.refl ctx) hty hk (hA.bind hw _ _ _)
  · rw [hlc] at hc'; cases hc'

/-- **C4's `FapLocalSim` holds** (tabled and untabled local callees). -/
theorem fapLocalSim_holds {lp : LProg} {progN : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)} : FapLocalSim lp progN pkgPfx callees := by
  intro hm hs jpsN ρ ρ' h d fn args vs dd body k Q Qmid hv hvs hnp hfl hbody hbind hcov hns hnv hdst hCE
    n ctx c ctx' env hK hl hw hn hA hcal
  obtain ⟨hmp, hcase⟩ := lower_let_fap_nonprim_cases (pf := rfl) hv hnp hl
  have hfl' : findLocalIn lp.decls fn = some dd := by rw [← findLocal_eq]; exact hfl
  obtain ⟨hddm, hname, hpe⟩ := findLocalIn_mem hfl'
  obtain ⟨dN, hlow⟩ := ingestDecls_lower hm hddm hpe
  have hfind := ingestDecls_find hm hs hddm hpe hlow
  have hW : WorldParamsVoid dd.params.toList := fun p hp hc => absurd hc (hnv p hp)
  obtain ⟨ctxB, bodyN, ctxE, envN, -, hAB, ⟨lps, wB, hbp⟩, hlB, envP, hbP, htr⟩ :=
    decl_entry_world' hlow hbody hW hbind
  have hcallee : OmniEval progN envP [] h dN.body Qmid :=
    htr progN h Qmid (hCE lps ctxB wB 16384 bodyN ctxE envN hbp hlB hAB)
  rw [lookupCallee_eq, hcal.1] at hcase
  rcases hcase with ⟨info, hc', hn', dstTy, argIds, ctx1, wrap, k', hty, hr, hk, rfl⟩ | ⟨info, hc', hn', -⟩ |
      ⟨hc', rtArgIds, k', hrt, ⟨shimSym, shimRetTy, hsh, -⟩ | ⟨dstTy, argIds, ctx1, wrap, -, hty, hr, hk, rfl⟩⟩
  · have hok : localTabledOK dd info = true := by simpa [calleeCoveredB, hmp, hfl', hc'] using hcov
    obtain ⟨-, hfind'⟩ := tabledLocal_callSym hm hs hfl' hc' hok hlow
    simp only [localTabledOK, Bool.and_eq_true, beq_iff_eq] at hok
    have hb := resolveArgs_bump _ _ hr
    refine resolveArgs_simEx (S := []) _ args.toList ctx argIds ctx1 wrap vs env hr hvs
      (varAgreeEx_nil.2 hA) (argsAvoid_nil _) hw ?_
    intro env' hlow' hids
    have hargs : (keepArgs info.keep argIds).mapM env'.lookup? = some (eraseWorld dd.params.toList vs) := by
      have := mapM_keepArgs info.keep _ _ hids
      rw [hok.1.2, keepVals_eq_eraseWorld] at this
      rw [hok.1.2]; exact this
    refine .callInternal hargs hfind' hbP hcallee ?_
    intro v hMid hq
    exact hK v hMid hq n ctx1 dstTy _ _ _ hb hty hk ((hA.resolvedA hw hb hlow').bind (hb.wf hw) _ _ _)
  · have hok : localTabledOK dd info = true := by simpa [calleeCoveredB, hmp, hfl', hc'] using hcov
    simp only [localTabledOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hn'
    rw [hok.2] at hn'
    simp [Array.isEmpty, hn'.1] at hpe
  · rw [hns hc'] at hsh; cases hsh
  · have hb := resolveArgs_bump _ _ hr
    have hvars : ctx1.vars = ctx.vars := by rw [hb.1]
    refine resolveArgs_simEx (S := []) _ args.toList ctx argIds ctx1 wrap vs env hr hvs
      (varAgreeEx_nil.2 hA) (argsAvoid_nil _) hw ?_
    intro env' hlow' hids
    have hargs : (stripWorldArgs ctx1 argIds).mapM env'.lookup? = some (eraseWorld dd.params.toList vs) := by
      rw [stripWorldArgs_noUnit (hn.of_vars hvars),
        eraseWorld_noWorld _ _ hnv (bindL_length _ _ _ _ hbind)]
      exact hids
    refine .callInternal hargs (by rw [hcal.2, ← hname]; exact hfind) hbP hcallee ?_
    intro v hMid hq
    exact hK v hMid hq n ctx1 dstTy _ _ _ hb hty hk ((hA.resolvedA hw hb hlow').bind (hb.wf hw) _ _ _)

end LeanNative.Proofs.Ingest
