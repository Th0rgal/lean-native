import LeanNative.Proofs.Ingest.IngestSimCallLocal

/-!
# Track C (stream C2): the `fapLocal` case lemma

`sim_fapLocal` covers both ingest routes for a local callee `dd` (see `IngestSimCallLocal`): the tabled
route under C4's `localTabledOK`, and the untabled (mangled-name) route under the no-shim-name and
`CallWorldMatch` side conditions. The callee body is simulated by its `CallSim` IH (`ihB`, a `SimIHP` with `S = []`), with entry
context invariant `Pb` (any `bindParams` result context), and transported to the declaration body
through the world prefix by `decl_entry_world'`.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

theorem argWorld_of_vars {c1 c2 : IngestCtx} (hv : c1.vars = c2.vars) : argWorld c1 = argWorld c2 := by
  funext a
  cases a <;> simp [argWorld, lookupVar_of_vars hv]

theorem sim_fapLocal {lp : LProg} {progN : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)} {P Pb : IngestCtx → Prop} {jpsN : JPEnv} {S : List FVarId}
    {ρ ρ' : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {fn : Lean.Name} {args : Array (Lean.Compiler.LCNF.Arg .impure)}
    {vs : List Val} {dd : Lean.Compiler.LCNF.Decl .impure} {body k : Lean.Compiler.LCNF.Code .impure}
    {Q Qmid : Val → Heap → Prop}
    (hv : d.value = .fap fn args) (hvs : argVals ρ args = some vs) (hnp : ∀ ws, lcnfScalarFap fn ws = none)
    (hfl : findLocal lp fn = some dd) (hbody : dd.value = .code body)
    (hbind : bindL? dd.params.toList vs [] = some ρ')
    (hm : ingestDecls pkgPfx callees lp.decls = .ok progN.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    (hcov : calleeCoveredB lp.decls callees fn = true)
    (hW : WorldParamsVoid dd.params.toList)
    (hPb : ∀ lps c1 w, bindParams { pkgPfx := pkgPfx, callees := callees } dd.params.toList = .ok (lps, c1, w) →
      Pb c1)
    (ihB : SimIHP Pb progN [] [] ρ' h body Qmid)
    (hPc : PClosed P) (hdst : ∀ ty, classifyImpureType? d.type = .ok ty → ty ≠ .unit)
    (hS : ArgsAvoid S args.toList)
    (ihK : ∀ v hMid, Qmid v hMid → SimIHP P progN jpsN S (ρ.bind d.fvarId v) hMid k Q) :
    ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
      lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx') → CtxWF ctx → P ctx → VarAgreeEx ctx S ρ env →
      ctx.callees = callees → ctx.pkgPfx = pkgPfx →
      (tabled callees fn = none →
        (∀ m, matchRuntimeShimFap? fn m = none) ∧ CallWorldMatch ctx args.toList dd.params.toList) →
      OmniEval progN env jpsN h c Q := by
  intro n ctx c ctx' env hl hw hP hA hcal hpfx hun
  obtain ⟨hmp, hcase⟩ := lower_let_fap_nonprim_cases (pf := rfl) hv hnp hl
  have hfl' : findLocalIn lp.decls fn = some dd := by rw [← findLocal_eq]; exact hfl
  obtain ⟨hddm, hname, hpe⟩ := findLocalIn_mem hfl'
  obtain ⟨dN, hlow⟩ := ingestDecls_lower hm hddm hpe
  have hfind := ingestDecls_find hm hs hddm hpe hlow
  obtain ⟨ctxB, bodyN, ctxE, envN, hwB, hAB, ⟨lps, wB, hbp⟩, hlB, envP, hbP, htr⟩ :=
    decl_entry_world' hlow hbody hW hbind
  have hcallee : OmniEval progN envP [] h dN.body Qmid :=
    htr progN h Qmid (ihB _ _ _ _ _ hlB hwB (hPb _ _ _ hbp) (varAgreeEx_nil.2 hAB))
  rw [lookupCallee_eq, hcal] at hcase
  rcases hcase with ⟨info, hc', hn, dstTy, argIds, ctx1, wrap, k', hty, hr, hk, rfl⟩ | ⟨info, hc', hn, -⟩ |
      ⟨hc', rtArgIds, k', hrt, ⟨shimSym, shimRetTy, hsh, -⟩ | ⟨dstTy, argIds, ctx1, wrap, -, hty, hr, hk, rfl⟩⟩
  · have hok : localTabledOK dd info = true := by simpa [calleeCoveredB, hmp, hfl', hc'] using hcov
    obtain ⟨-, hfind'⟩ := tabledLocal_callSym hm hs hfl' hc' hok hlow
    simp only [localTabledOK, Bool.and_eq_true, beq_iff_eq] at hok
    have hb := resolveArgs_bump _ _ hr
    refine resolveArgs_simEx _ args.toList ctx argIds ctx1 wrap vs env hr hvs hA hS hw ?_
    intro env' hlow' hids
    have hargs : (keepArgs info.keep argIds).mapM env'.lookup? = some (eraseWorld dd.params.toList vs) := by
      have := mapM_keepArgs info.keep _ _ hids
      rw [hok.1.2, keepVals_eq_eraseWorld] at this
      rw [hok.1.2]; exact this
    refine .callInternal hargs hfind' hbP hcallee ?_
    intro v hMid hq
    exact ihK v hMid hq n _ _ _ _ hk (allocVar_wf (hb.wf hw) _ _)
      (hPc.alloc _ (hdst _ hty) (hPc.bump hb hP)) ((hA.resolved hw hb hlow').bindV (hb.wf hw) _ _ _)
  · have hok : localTabledOK dd info = true := by simpa [calleeCoveredB, hmp, hfl', hc'] using hcov
    simp only [localTabledOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    rw [hok.2] at hn
    simp [Array.isEmpty, hn.1] at hpe
  · rw [(hun hc').1] at hsh; cases hsh
  · obtain ⟨-, hcw⟩ := hun hc'
    have hb := resolveArgs_bump _ _ hr
    have hvars : ctx1.vars = ctx.vars := by rw [hb.1]
    refine resolveArgs_simEx _ args.toList ctx argIds ctx1 wrap vs env hr hvs hA hS hw ?_
    intro env' hlow' hids
    have hstrip := strip_resolve ctx1 (by rw [hvars]; exact hw.2.1) args.toList ctx hr hvars.symm
      (by rw [hvars]; exact hw.1)
    have hargs : (stripWorldArgs ctx1 argIds).mapM env'.lookup? = some (eraseWorld dd.params.toList vs) := by
      rw [hstrip, argWorld_of_vars hvars, hcw, eraseWorld_eq_dropFlags]
      exact mapM_dropFlags _ _ _ hids
    refine .callInternal hargs (by rw [hpfx, ← hname]; exact hfind) hbP hcallee ?_
    intro v hMid hq
    exact ihK v hMid hq n _ _ _ _ hk (allocVar_wf (hb.wf hw) _ _)
      (hPc.alloc _ (hdst _ hty) (hPc.bump hb hP)) ((hA.resolved hw hb hlow').bindV (hb.wf hw) _ _ _)

/-! ## Why the no-shim-name side condition is needed -/

/-- Ingest maps a two-argument `Nat.add` call to the runtime shim, whatever the module declares... -/
theorem shimName_natAdd : matchRuntimeShimFap? `Nat.add 2 = some ("lean_native_rt_nat_add", .obj) := by
  decide

/-- ... while `calleeCoveredB` accepts an untabled local `Nat.add` with parameters, so the untabled route
    needs `∀ m, matchRuntimeShimFap? fn m = none` on top of C4's coverage check. -/
theorem shimName_local_covered (ds : List (Lean.Compiler.LCNF.Decl .impure))
    (callees : List (Lean.Name × CalleeInfo)) (hl : (findLocalIn ds `Nat.add).isSome = true)
    (ht : tabled callees `Nat.add = none) : calleeCoveredB ds callees `Nat.add = true := by
  obtain ⟨dd, hdd⟩ := Option.isSome_iff_exists.1 hl
  have hm : matchScalarPrimOp? `Nat.add = none := rfl
  simp [calleeCoveredB, hdd, ht, hm]

end LeanNative.Proofs.Ingest
