import LeanNative.Proofs.Ingest.IngestSimPrimStep
import LeanNative.Proofs.Ingest.IngestSimPrimWorld
import LeanNative.Proofs.Ingest.IngestUnfoldIH
import LeanNative.Proofs.Ingest.IngestUnfoldHeapP

/-!
# Track C (stream C2): call cases of the simulation (`fapExt`, constant wrapper)

Case lemmas in `sim_sl`'s step shape for the LCNF call rules, against C4's shared interface
`SimIHP P progN jpsN S ρ h k Q` (`IngestUnfoldIH`) with closure facts `PClosed P`. The caller's
agreement is `VarAgreeEx ctx S ρ env` (dead reset tokens `S`); the call's arguments must avoid `S`
(`ArgsAvoid`). Nothing is circular: `fapLocal`'s callee-body premise `LCNFEval prog ρ' [] h body Qmid` is a
sub-derivation, and its IH is `SimIHP Pb progN [] [] ρ' h body Qmid`.

Module hypotheses are C4's (`IngestUnfoldHyp`, not redefined here): `ingestDecls pkgPfx callees lp.decls =
.ok progN.decls`, `MangleInjective`, and the per-name coverage `calleeCoveredB` (a conjunct of
`CalleesCovered`); C3's `OracleAgree` relates the oracles.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-- The call's `fvar` arguments are live (not dead reset tokens). -/
def ArgsAvoid (S : List FVarId) (args : List (Lean.Compiler.LCNF.Arg .impure)) : Prop :=
  ∀ fv, Lean.Compiler.LCNF.Arg.fvar fv ∈ args → fv ∉ S

/-! ## Helpers -/

theorem VarAgreeEx.below {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env env' : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx)
    (he : ∀ x, x < ctx.nextVar → env'.lookup? x = env.lookup? x) : VarAgreeEx ctx S ρ env' := by
  intro fv v hS hρ
  obtain ⟨vid, ty, hl, h1⟩ := hA fv v hS hρ
  exact ⟨vid, ty, hl, by rw [he _ (hw.1 _ (lookupVar_mem hl))]; exact h1⟩

/-- After `resolveArgs` (temporaries only), agreement moves to the post-prefix environment. -/
theorem VarAgreeEx.resolved {ctx ctx1 : IngestCtx} {S : List FVarId} {ρ : LEnv} {env env' : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx) (hb : BumpOf ctx ctx1)
    (he : ∀ x, x < ctx.nextVar → env'.lookup? x = env.lookup? x) : VarAgreeEx ctx1 S ρ env' :=
  (hA.below hw he).of_vars (by rw [hb.1])

theorem c2_mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {as : List α} {bs : List β}
    (h : (a :: as).mapM f = some bs) : ∃ b bs', f a = some b ∧ as.mapM f = some bs' ∧ bs = b :: bs' := by
  cases hf : f a with
  | none => simp [List.mapM_cons, hf] at h
  | some b =>
    cases hr : as.mapM f with
    | none => simp [List.mapM_cons, hf, hr] at h
    | some bs' =>
      simp only [List.mapM_cons, hf, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h
      exact ⟨b, bs', rfl, rfl, h.symm⟩

theorem c2_mapM_cons_of {α β : Type} {f : α → Option β} {a : α} {as : List α} {b : β} {bs : List β}
    (h1 : f a = some b) (h2 : as.mapM f = some bs) : (a :: as).mapM f = some (b :: bs) := by
  simp [List.mapM_cons, h1, h2]

/-- `c4_resolveArgs_sim` from `VarAgreeEx` when the arguments avoid the dead tokens. -/
theorem resolveArgs_simEx {progN : ProgEnv} {jpsN : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {ρ : LEnv}
    {S : List FVarId} (K : LNIR0.Code) : ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (ctx : IngestCtx)
    (ids : List VarId) (ctx' : IngestCtx) (w : LNIR0.Code → LNIR0.Code) (vs : List Val) (env : VarEnv),
    resolveArgs ctx args = .ok (ids, ctx', w) → args.mapM (argVal ρ) = some vs → VarAgreeEx ctx S ρ env →
    ArgsAvoid S args → CtxWF ctx →
    (∀ env', (∀ x, x < ctx.nextVar → env'.lookup? x = env.lookup? x) → ids.mapM env'.lookup? = some vs →
      OmniEval progN env' jpsN h K Q) →
    OmniEval progN env jpsN h (w K) Q
  | [], ctx, ids, ctx', w, vs, env, hr, hv, _, _, _, hK => by
    simp only [resolveArgs, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [List.mapM_nil] at hv
    cases hv
    exact hK env (fun _ _ => rfl) rfl
  | a :: rest, ctx, ids, ctx', w, vs, env, hr, hv, hA, hS, hw, hK => by
    have hS' : ArgsAvoid S rest := fun fv hm => hS fv (List.mem_cons_of_mem _ hm)
    obtain ⟨b, vs', hb1, hvs, rfl⟩ := c2_mapM_cons_some hv
    cases a with
    | fvar fv =>
      simp only [resolveArgs] at hr
      split at hr
      · rename_i vid ty hlk
        obtain ⟨⟨restIds, c2, wrapRest⟩, hr', hr⟩ := bind_ok.1 hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hlk)
        have hx : env.lookup? vid = some b :=
          hA.lookup (hS fv (List.mem_cons_self ..)) hb1 hlk
        refine resolveArgs_simEx K rest ctx restIds _ wrapRest vs' env hr' hvs hA hS' hw ?_
        intro env' hb hm
        exact hK env' hb (c2_mapM_cons_of (by rw [hb vid hlt]; exact hx) hm)
      · cases hr
    | erased =>
      simp only [resolveArgs] at hr
      obtain ⟨⟨restIds, c2, wrapRest⟩, hr', hr⟩ := bind_ok.1 hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      simp only [argVal, Option.some.injEq] at hb1
      subst hb1
      refine .letLit ?_
      refine resolveArgs_simEx K rest ctx.allocTemp.2 restIds _ wrapRest vs' _ hr' hvs
        ((hA.tempV hw (Nat.le_refl _) _).of_vars rfl) hS' (allocTemp_wf hw) ?_
      intro env' hb hm
      have htmp : env'.lookup? ctx.nextVar = some (.imm 0) := by
        rw [hb _ (Nat.lt_succ_self _)]; exact venv_lookup_bind_self _ _ _
      refine hK env' (fun x hx => ?_) (c2_mapM_cons_of htmp hm)
      rw [hb x (Nat.lt_succ_of_lt hx)]
      exact venv_lookup_bind_ne _ _ (Nat.ne_of_lt hx)
    | type _ hp => cases hp

/-- `keepArgs` on ids reads back `keepVals` on the values. -/
theorem mapM_keepArgs {f : VarId → Option Val} :
    ∀ (ks : List Bool) (ids : List VarId) (vs : List Val), ids.mapM f = some vs →
      (keepArgs ks ids).mapM f = some (keepVals ks vs)
  | [], ids, vs, _ => by cases ids <;> cases vs <;> rfl
  | _ :: _, [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; cases ‹Bool› <;> rfl
  | k :: ks, i :: is, vs, h => by
    obtain ⟨b, bs, h1, h2, rfl⟩ := c2_mapM_cons_some h
    cases k
    · exact mapM_keepArgs ks is bs h2
    · exact c2_mapM_cons_of h1 (mapM_keepArgs ks is bs h2)

theorem lookupCallee_eq (ctx : IngestCtx) (fn : Lean.Name) : ctx.lookupCallee? fn = tabled ctx.callees fn := rfl

theorem findLocal_eq (lp : LProg) (fn : Lean.Name) : findLocal lp fn = findLocalIn lp.decls fn := rfl

/-- A covered non-intrinsic name with no local body is tabled. -/
theorem covered_ext {decls : List (Lean.Compiler.LCNF.Decl .impure)} {callees : List (Lean.Name × CalleeInfo)}
    {fn : Lean.Name} (hc : calleeCoveredB decls callees fn = true) (hl : findLocalIn decls fn = none)
    (hm : matchScalarPrimOp? fn = none) : ∃ info, tabled callees fn = some info := by
  cases ht : tabled callees fn with
  | some info => exact ⟨info, rfl⟩
  | none => simp [calleeCoveredB, hm, hl, ht] at hc

theorem find_none_of_not_mem {mds : List LNIR0.Decl} {sym : String} (h : sym ∉ mds.map (·.name)) :
    mds.find? (·.name == sym) = none :=
  List.find?_eq_none.2 fun x hx hb => h (by rw [← beq_iff_eq.1 hb]; exact List.mem_map_of_mem hx)

/-- A nullary declaration's mangled name is no lowered declaration's name (`ingestDecls` lowers only
    declarations with parameters, and mangled names are distinct). -/
theorem mangle_nullary_not_lowered {pkgPfx : String} : ∀ (ds : List (Lean.Compiler.LCNF.Decl .impure)),
    ((ds.map (·.name)).map (mangleDeclName pkgPfx)).Nodup → ∀ d0 ∈ ds, d0.params.isEmpty = true →
    mangleDeclName pkgPfx d0.name ∉ (ds.filter (fun d => !d.params.isEmpty)).map (fun d => mangleDeclName pkgPfx d.name)
  | [], _, _, hd, _ => by cases hd
  | a :: as, hn, d0, hd, he => by
    simp only [List.map_cons, List.nodup_cons, List.map_map] at hn
    have hsub : ∀ l : List (Lean.Compiler.LCNF.Decl .impure), (l.filter (fun d => !d.params.isEmpty)).map
        (fun d => mangleDeclName pkgPfx d.name) ⊆ l.map (mangleDeclName pkgPfx ∘ (·.name)) := fun l =>
      ((List.filter_sublist).map _).subset
    rcases List.mem_cons.1 hd with rfl | hd'
    · rw [List.filter_cons]
      simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact fun hm => hn.1 (hsub as hm)
    · have ih := mangle_nullary_not_lowered as (by rw [List.map_map]; exact hn.2) d0 hd' he
      rw [List.filter_cons]
      split
      · rw [List.map_cons, List.mem_cons]
        rintro (heq | hm)
        · exact hn.1 (heq ▸ List.mem_map_of_mem (f := mangleDeclName pkgPfx ∘ (·.name)) hd')
        · exact ih hm
      · exact ih

theorem mangleInjective_nodup {pkgPfx : String} {names : List Lean.Name} {callees : List (Lean.Name × CalleeInfo)}
    (hs : MangleInjective pkgPfx names callees = true) : (names.map (mangleDeclName pkgPfx)).Nodup := by
  simp only [MangleInjective, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.1.1

theorem classify_getAppFn (e : Lean.Expr) :
    classifyImpureType? e = (match e.getAppFn with
      | .const n us => classifyImpureType? (.const n us)
      | _ => .ok .obj) := by
  cases e <;> try rfl

theorem classify_const_unit (n : Lean.Name) (us : List Lean.Level) :
    (match classifyImpureType? (.const n us) with
      | .ok .unit => true
      | _ => false) = (n == ``lcVoid) := by
  simp only [classifyImpureType?]
  split <;> rename_i h <;> revert h <;> repeat' split
  all_goals try simp_all
  all_goals (rename_i h; rcases h with rfl | rfl <;> decide)

theorem isWorldParam_eq_isVoid (p : Lean.Compiler.LCNF.Param .impure) : isWorldParam p = p.type.isVoid := by
  unfold isWorldParam Lean.Expr.isVoid Lean.Expr.isAppOf
  rw [classify_getAppFn]
  generalize p.type.getAppFn = f
  cases f with
  | const n us => exact classify_const_unit n us
  | _ => rfl

/-! ## `fapExt`: tabled callees (call symbol and constant wrapper) -/

/-- `fapExt` step. Ingest takes the `CalleeInfo` branch (coverage: no local body ⇒ tabled), and
    `OracleAgree` (a) turns the LCNF oracle step into the `LNIR0` one at `calleeCallSym` on the kept
    arguments, or at `__lnir_const_<sym>` with no arguments for a nullary constant (the constant-wrapper
    path). Both symbols miss `progN.decls` (`MangleInjective`; a non-extern callee named like a nullary
    local declaration calls that declaration's mangled name, which `ingestDecls` never lowers), so
    `callExtern` applies. -/
theorem sim_fapExt {lp : LProg} {progN : ProgEnv} {pkgPfx : String} {callees : List (Lean.Name × CalleeInfo)}
    {P : IngestCtx → Prop} {jpsN : JPEnv} {S : List FVarId} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {fn : Lean.Name} {args : Array (Lean.Compiler.LCNF.Arg .impure)}
    {vs : List Val} {k : Lean.Compiler.LCNF.Code .impure} {Q Qmid : Val → Heap → Prop}
    (hv : d.value = .fap fn args) (hvs : argVals ρ args = some vs) (hnp : ∀ ws, lcnfScalarFap fn ws = none)
    (hfl : findLocal lp fn = none) (hext : lp.extCall fn vs h Qmid)
    (hO : OracleAgree callees lp.extCall progN.extCall)
    (hm : ingestDecls pkgPfx callees lp.decls = .ok progN.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    (hcov : calleeCoveredB lp.decls callees fn = true)
    (hPc : PClosed P) (hdst : ∀ ty, classifyImpureType? d.type = .ok ty → ty ≠ .unit)
    (hS : ArgsAvoid S args.toList)
    (ihK : ∀ v hMid, Qmid v hMid → SimIHP P progN jpsN S (ρ.bind d.fvarId v) hMid k Q) :
    ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
      lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx') → CtxWF ctx → P ctx → VarAgreeEx ctx S ρ env →
      ctx.callees = callees → OmniEval progN env jpsN h c Q := by
  intro n ctx c ctx' env hl hw hP hA hcal
  obtain ⟨hmp, hcase⟩ := lower_let_fap_nonprim_cases (pf := rfl) hv hnp hl
  obtain ⟨info, htab⟩ := covered_ext hcov (by rw [← findLocal_eq]; exact hfl) hmp
  have hlc : ctx.lookupCallee? fn = some info := by rw [lookupCallee_eq, hcal]; exact htab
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
    refine resolveArgs_simEx _ args.toList ctx argIds ctx1 wrap vs env hr hvs hA hS hw ?_
    intro env' hlow hids
    refine .callExtern (Qmid := Qmid) (mapM_keepArgs _ _ _ hids) hmiss hO1 ?_
    intro v hMid hq
    exact ihK v hMid hq n _ _ _ _ hk (allocVar_wf (hb.wf hw) _ _)
      (hPc.alloc _ (hdst _ hty) (hPc.bump hb hP)) ((hA.resolved hw hb hlow).bindV (hb.wf hw) _ _ _)
  · rw [hlc, Option.some.injEq] at hc'
    subst hc'
    rw [hn] at hO1
    simp only [↓reduceIte] at hO1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
    have hmiss := ingestDecls_find_none hm (mangleInjective_constRead hs he hn.1 hn.2)
    refine .callExtern (argVals := []) (Qmid := Qmid) rfl hmiss hO1 ?_
    intro v hMid hq
    exact ihK v hMid hq n _ _ _ _ hk (allocVar_wf hw _ _) (hPc.alloc _ (hdst _ hty) hP) (hA.bindV hw _ _ _)
  · rw [hlc] at hc'; cases hc'

end LeanNative.Proofs.Ingest
