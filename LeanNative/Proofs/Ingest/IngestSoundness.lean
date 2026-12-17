import LeanNative.Proofs.Ingest.IngestSimTyped

/-!
# Track C (stream C4): the main ingest simulation and `ingest_sound`

`sim_main` transfers an `LCNFEval` derivation to `OmniEval` of ingest's lowering. Its motive `SimM` fuses C1's
conformity invariant into the simulation: from a class environment `Γ` with `typedAux`/`callsAux`, `EnvConf ρ Γ`
and `HeapConf h`, the lowering reaches the *strengthened* postcondition `Q v h' ∧ ValConf r v ∧ HeapConf h'`
(so a call's continuation sees a conforming result, as in C1's `conform_main`). Context side: `CtxWF`,
`NoUnit`, `CtxTyped ctx Γ` (Γ ↔ ingest types), `CalOK`, `VarAgree`, and the typed join-point relation `JPT`.

Call steps (`fapLocal`, `fapExt`; stream C2) enter through the interface `FapLocalSim`/`FapExtSim`: each states
the step of the simulation for one call, given the callee-body simulation (`CalleeEntry`, at ingest's entry
context of the callee) and the continuation at the post-call context (`CallCont`). The main induction supplies
both from its induction hypotheses.

Interim checked restriction `progSimFrag` (see `IngestSimTyped.simFrag`): world-token binders, `reset` windows
and `del` are not covered yet; `singleDefault` (`CexDefault`) and the untabled-shim-name check are genuine.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs
open LeanNative.Proofs.Ingest.PrimAgree

/-! ## Call-step interface (stream C2) -/

/-- The continuation of a call at every post-call context ingest may build: `resolveArgs` bumps the counter
    (`BumpOf`), then the result is bound at the classified type of `d`. -/
def CallCont (progN : ProgEnv) (jpsN : JPEnv) (ctx : IngestCtx) (d : Lean.Compiler.LCNF.LetDecl .impure)
    (ρ : LEnv) (k : Lean.Compiler.LCNF.Code .impure) (Q : Val → Heap → Prop) (v : Val) (hMid : Heap) : Prop :=
  ∀ (n : Nat) (c1 : IngestCtx) (ty : LNIRType) (kc : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
    BumpOf ctx c1 → classifyImpureType? d.type = .ok ty →
    lowerImpureCode n (c1.allocVar d.fvarId ty).2 k = .ok (kc, ctx') →
    VarAgree (c1.allocVar d.fvarId ty).2 (ρ.bind d.fvarId v) env → OmniEval progN env jpsN hMid kc Q

/-- The callee body simulated from ingest's entry context of `dd` (`bindParams` from the empty context). -/
def CalleeEntry (progN : ProgEnv) (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo))
    (dd : Lean.Compiler.LCNF.Decl .impure) (ρ' : LEnv) (h : Heap) (body : Lean.Compiler.LCNF.Code .impure)
    (Qb : Val → Heap → Prop) : Prop :=
  ∀ (lps : List LNIR0.Param) (c1 : IngestCtx) (w : LNIR0.Code → LNIR0.Code) (n : Nat) (cB : LNIR0.Code)
    (ctxE : IngestCtx) (envB : VarEnv),
    bindParams { pkgPfx := pkgPfx, callees := callees } dd.params.toList = .ok (lps, c1, w) →
    lowerImpureCode n c1 body = .ok (cB, ctxE) → VarAgree c1 ρ' envB → OmniEval progN envB [] h cB Qb

/-- **Interface (stream C2): the `fapLocal` step.** -/
def FapLocalSim (lp : LProg) (progN : ProgEnv) (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) :
    Prop :=
  ingestDecls pkgPfx callees lp.decls = .ok progN.decls →
  MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true →
  ∀ (jpsN : JPEnv) (ρ ρ' : LEnv) (h : Heap) (d : Lean.Compiler.LCNF.LetDecl .impure) (fn : Lean.Name)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (vs : List Val) (dd : Lean.Compiler.LCNF.Decl .impure)
    (body k : Lean.Compiler.LCNF.Code .impure) (Q Qmid : Val → Heap → Prop),
    d.value = .fap fn args → argVals ρ args = some vs → (∀ ws, lcnfScalarFap fn ws = none) →
    findLocal lp fn = some dd → dd.value = .code body → bindL? dd.params.toList vs [] = some ρ' →
    calleeCoveredB lp.decls callees fn = true →
    (tabled callees fn = none → ∀ m, matchRuntimeShimFap? fn m = none) →
    (∀ p ∈ dd.params.toList, classifyImpureType? p.type ≠ .ok .unit) →
    (∀ ty, classifyImpureType? d.type = .ok ty → ty ≠ .unit) →
    CalleeEntry progN pkgPfx callees dd ρ' h body Qmid →
    ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
      (∀ v hMid, Qmid v hMid → CallCont progN jpsN ctx d ρ k Q v hMid) →
      lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx') → CtxWF ctx → NoUnit ctx →
      VarAgree ctx ρ env → CalOK pkgPfx callees ctx → OmniEval progN env jpsN h c Q

/-- **Interface (stream C2): the `fapExt` step.** -/
def FapExtSim (lp : LProg) (progN : ProgEnv) (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) :
    Prop :=
  ingestDecls pkgPfx callees lp.decls = .ok progN.decls →
  MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true →
  OracleAgree callees lp.extCall progN.extCall →
  ∀ (jpsN : JPEnv) (ρ : LEnv) (h : Heap) (d : Lean.Compiler.LCNF.LetDecl .impure) (fn : Lean.Name)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (vs : List Val) (k : Lean.Compiler.LCNF.Code .impure)
    (Q Qmid : Val → Heap → Prop),
    d.value = .fap fn args → argVals ρ args = some vs → (∀ ws, lcnfScalarFap fn ws = none) →
    findLocal lp fn = none → lp.extCall fn vs h Qmid → calleeCoveredB lp.decls callees fn = true →
    (∀ ty, classifyImpureType? d.type = .ok ty → ty ≠ .unit) →
    ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
      (∀ v hMid, Qmid v hMid → CallCont progN jpsN ctx d ρ k Q v hMid) →
      lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx') → CtxWF ctx → NoUnit ctx →
      VarAgree ctx ρ env → CalOK pkgPfx callees ctx → OmniEval progN env jpsN h c Q

/-! ## The motive -/

/-- Strengthened postcondition (C1's `conform_main` shape). -/
abbrev QC (Q : Val → Heap → Prop) (r : TCls) : Val → Heap → Prop := fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h'

def SimM (lp : LProg) (progN : ProgEnv) (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) (ρ : LEnv)
    (jps : List LJPEntry) (h : Heap) (code : Lean.Compiler.LCNF.Code .impure) (Q : Val → Heap → Prop) : Prop :=
  ∀ (Γ : TEnv) (J : List (FVarId × List TCls)) (r : TCls) (nT mC fS n : Nat) (ctx : IngestCtx) (c : LNIR0.Code)
    (ctx' : IngestCtx) (env : VarEnv) (jpsN : JPEnv) (kk : Nat),
    typedAux nT Γ J r code = true → callsAux lp.decls callees mC Γ code = true →
    simFrag lp.decls callees fS code = true → EnvConf ρ Γ → HeapConf h →
    lowerImpureCode n ctx code = .ok (c, ctx') → CtxWF ctx → NoUnit ctx → CtxTyped ctx Γ →
    CalOK pkgPfx callees ctx → VarAgree ctx ρ env → JPT lp.decls callees pkgPfx r kk ctx J jps jpsN →
    OmniEval progN env jpsN h c (QC Q r)

section Steps

variable {lp : LProg} {progN : ProgEnv} {pkgPfx : String} {callees : List (Lean.Name × CalleeInfo)}

theorem CalOK.of_bump {c1 c2 : IngestCtx} (hb : BumpOf c1 c2) (h : CalOK pkgPfx callees c1) :
    CalOK pkgPfx callees c2 := by
  rw [hb.1]; exact h

theorem CalOK.alloc {c : IngestCtx} (h : CalOK pkgPfx callees c) (x : FVarId) (ty : LNIRType) :
    CalOK pkgPfx callees (c.allocVar x ty).2 := h

/-- The continuation after binding `x := v` at ingest type `ty` (class `dc`) after a counter bump. -/
theorem SimM.post {ρ : LEnv} {jps : List LJPEntry} {h' : Heap} {k : Lean.Compiler.LCNF.Code .impure}
    {Q : Val → Heap → Prop} {x : FVarId} {v : Val}
    (ih : SimM lp progN pkgPfx callees (ρ.bind x v) jps h' k Q)
    {Γ : TEnv} {J : List (FVarId × List TCls)} {r : TCls} {nT mC fS n : Nat} {ctx c1 : IngestCtx}
    {dc : TCls} {ty : LNIRType} {kc : LNIR0.Code} {ctx' : IngestCtx} {env' : VarEnv} {jpsN : JPEnv} {kk : Nat}
    (hT : typedAux nT ((x, dc) :: Γ) J r k = true) (hC : callsAux lp.decls callees mC ((x, dc) :: Γ) k = true)
    (hF : simFrag lp.decls callees fS k = true) (hE : EnvConf ρ Γ) (hv : ValConf dc v) (hH : HeapConf h')
    (hty : lnirCls ty = dc) (hne : ty ≠ .unit) (hb : BumpOf ctx c1)
    (hl : lowerImpureCode n (c1.allocVar x ty).2 k = .ok (kc, ctx')) (hw : CtxWF ctx) (hn : NoUnit ctx)
    (hTy : CtxTyped ctx Γ) (hcal : CalOK pkgPfx callees ctx)
    (hA : VarAgree (c1.allocVar x ty).2 (ρ.bind x v) env')
    (hJ : JPT lp.decls callees pkgPfx r kk ctx J jps jpsN) :
    OmniEval progN env' jpsN h' kc (QC Q r) := by
  have hv1 : c1.vars = ctx.vars := by rw [hb.1]
  have hj1 : c1.jps = ctx.jps := by rw [hb.1]
  exact ih _ J r nT mC fS n _ kc ctx' env' jpsN kk hT hC hF (hE.bind x hv) hH hl
    (allocVar_wf (hb.wf hw) _ _) ((hn.of_vars hv1).alloc hne _) (CtxTyped.alloc (hTy.of_vars hv1) x hty)
    ((hcal.of_bump hb).alloc _ _) hA (JPT_ctx _ _ _ _ (c1 := ctx) (by show (c1.allocVar x ty).2.jps = _; exact hj1) hJ)

theorem simFrag_let {decls callees} {f : Nat} {d : Lean.Compiler.LCNF.LetDecl .impure}
    {k : Lean.Compiler.LCNF.Code .impure} (h : simFrag decls callees f (.let d k) = true) :
    ∃ f', notVoidTy d.type = true ∧ simFrag decls callees f' k = true ∧
      (match d.value with
       | .reset .. | .reuse .. => false
       | .ctor c _ _ => isBoolCtor c || decide (c.ssize ≤ 1)
       | .sproj .. => scalarOfType? d.type == some .i8
       | .fap fn _ _ =>
         (matchScalarPrimOp? fn).isSome ||
           (calleeCoveredB decls callees fn &&
             ((tabled callees fn).isSome ||
               ((matchRuntimeShimFap? fn 1).isNone && (matchRuntimeShimFap? fn 2).isNone)))
       | _ => true) = true := by
  cases f with
  | zero => simp [simFrag] at h
  | succ f =>
    simp only [simFrag, Bool.and_eq_true] at h
    exact ⟨f, h.1.1, h.2, h.1.2⟩

theorem ne_unit_of_notVoid {ty : Lean.Expr} {t : LNIRType} (h : notVoidTy ty = true)
    (ht : classifyImpureType? ty = .ok t) : t ≠ .unit := fun he => notVoidTy_ne h (he ▸ ht)

end Steps

/-! ## The main simulation -/

section Main

variable {lp : LProg} {progN : ProgEnv} {pkgPfx : String} {callees : List (Lean.Name × CalleeInfo)}

theorem sim_main (hP : ProgInFragment lp callees = true) (hX : ExtResultsConform callees lp.extCall)
    (hShim : ShimAgree progN) (hPF : progSimFrag lp callees = true)
    (hm : ingestDecls pkgPfx callees lp.decls = .ok progN.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    (hO : OracleAgree callees lp.extCall progN.extCall)
    (hLoc : FapLocalSim lp progN pkgPfx callees) (hExt : FapExtSim lp progN pkgPfx callees)
    {ρ : LEnv} {jps : List LJPEntry} {h : Heap} {code : Lean.Compiler.LCNF.Code .impure}
    {Q : Val → Heap → Prop} (hev : LCNFEval lp ρ jps h code Q) :
    SimM lp progN pkgPfx callees ρ jps h code Q := by
  induction hev with
  | ret hx hwf hQ =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨vid, ty, hlk, rfl, -⟩ := lower_return_inv hl
    simp only [typedAux, beq_iff_eq] at hT
    obtain ⟨w, hw', hcw⟩ := hE _ _ hT
    rw [hx] at hw'; cases hw'
    exact .ret (hA.lookup hx hlk) hwf ⟨hQ, hcw, hH⟩
  | @lit ρ jps h d lv v k Q hv hlv _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    have hvc := lit_conf hL hlv
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨litVal', ty, k', hlo, hk, rfl⟩ := lower_let_lit_inv hv hl
    cases lv with
    | nat m =>
      simp only [litOf] at hlo
      split at hlo
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hlo
        obtain ⟨rfl, rfl⟩ := hlo
        simp only [letClsOK, beq_iff_eq] at hL
        subst hL
        simp only [litVal] at hlv
        split at hlv
        · cases hlv
          exact .letLit (ih.post hT' hC' hF' hE hvc hH rfl obj_ne_unit (BumpOf.refl _) hk hw hn hTy hcal
            (hA.bind hw _ _ _) hJ)
        · cases hlv
      · cases hlo
    | str _ => simp [letClsOK] at hL
    | _ =>
      have hlo' := hlo
      simp only [litOf, Except.ok.injEq, Prod.mk.injEq] at hlo
      obtain ⟨rfl, rfl⟩ := hlo
      have hc := litOf_word_clamp hlo'
      simp only [letClsOK, beq_iff_eq] at hL
      subst hL
      simp only [litVal, Option.some.injEq] at hlv
      subst hlv
      refine .letLit ?_
      simp only [evalLit, hc]
      exact ih.post hT' hC' hF' hE hvc hH rfl (scalar_ne_unit _) (BumpOf.refl _) hk hw hn hTy hcal
        (hA.bind hw _ _ _) hJ
  | @erased ρ jps h d k Q hv _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, beq_iff_eq] at hL
    subst hL
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨k', hk, rfl⟩ := lower_let_erased_inv hv hl
    exact .letLit (ih.post hT' hC' hF' hE rfl hH rfl obj_ne_unit (BumpOf.refl _) hk hw hn hTy hcal
      (hA.bind hw _ _ _) hJ)
  | @oproj ρ jps h d i y a o v k Q hv hy ha hi _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    have hvc : ValConf .obj v := (isObj_iff _).1 (hH.lookup ha _ (List.mem_of_getElem? hi))
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_oproj_inv hv hl
    refine .letOp (argVals := [.ptr a]) ?_ ?_ (ih.post hT' hC' hF' hE hvc hH rfl obj_ne_unit (BumpOf.refl _)
      hk hw hn hTy hcal (hA.bind hw _ _ _) hJ)
    · simp [hA.lookup hy hlk]
    · simp [evalPrimOp, ha, hi]
  | @uproj ρ jps h d i y a o v k Q hv hy ha hr _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_uproj_inv hv hl
    refine .letOp (argVals := [.ptr a]) ?_ (readScalar_projScalar ha hr)
      (ih.post hT' hC' hF' hE (readScalar_conf hr) hH rfl (scalar_ne_unit _) (BumpOf.refl _)
        hk hw hn hTy hcal (hA.bind hw _ _ _) hJ)
    simp [hA.lookup hy hlk]
  | @sproj ρ jps h d m off y a o s v k Q hv hs hy ha hr _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', hR⟩ := simFrag_let hF
    rw [hv] at hL hR
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨s', rfl⟩ := isWord_eq hL.1
    have := tclsOf_word hdc
    rw [hs] at this; cases this
    have hs8 : s = .i8 := by
      simp only [hs, beq_iff_eq, Option.some.injEq] at hR
      exact hR
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨srcId, sty, s'', k', hty, hlk, hk, rfl⟩ := lower_let_sproj_inv hv hl
    rw [classify_of_scalarOfType hs] at hty
    cases hty
    refine .letOp (argVals := [.ptr a]) ?_ (readLcnfScalar_projScalar ha (Or.inl hs8) hr)
      (ih.post hT' hC' hF' hE (readLcnfScalar_conf hr) hH rfl (scalar_ne_unit _) (BumpOf.refl _)
        hk hw hn hTy hcal (hA.bind hw _ _ _) hJ)
    simp [hA.lookup hy hlk]
  | @ctorBool ρ jps h d cinfo args k Q hv hb _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, hb, ite_true, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, hcid⟩ := hL
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    have hcont : ∀ (b : BitVec 64), evalLit (.word .i8 b) = .word .i8 (BitVec.ofNat 64 cinfo.cidx) →
        ∀ k', lowerImpureCode n (ctx.allocVar d.fvarId (.scalar .i8)).2 k = .ok (k', ctx') →
        OmniEval progN env jpsN h (.letLit ctx.nextVar (.scalar .i8) (.word .i8 b) k') (QC Q r) := by
      intro b hb' k' hk
      refine .letLit ?_
      rw [hb']
      exact ih.post hT' hC' hF' hE (boolCtor_conf hb hcid) hH rfl (scalar_ne_unit _) (BumpOf.refl _)
        hk hw hn hTy hcal (hA.bind hw _ _ _) hJ
    by_cases hf : (cinfo.name == ``Bool.false) = true
    · obtain ⟨k', hk, rfl⟩ := lower_let_ctor_false_inv hv hf hl
      have h0 : cinfo.cidx = 0 := by
        have := (Bool.and_eq_true_iff.1 hcid).1
        simp only [bne, hf, Bool.not_true, Bool.false_or, beq_iff_eq] at this
        exact this
      exact hcont _ (by rw [h0]; decide) k' hk
    · have hf' : (cinfo.name == ``Bool.false) = false := by simpa using hf
      have ht : (cinfo.name == ``Bool.true) = true := by
        simp only [isBoolCtor, hf', Bool.false_or] at hb; exact hb
      obtain ⟨k', hk, rfl⟩ := lower_let_ctor_true_inv hv hf' ht hl
      have h1 : cinfo.cidx = 1 := by
        have := (Bool.and_eq_true_iff.1 hcid).2
        simp only [bne, ht, Bool.not_true, Bool.false_or, beq_iff_eq] at this
        exact this
      exact hcont _ (by rw [h1]; decide) k' hk
  | @ctorNullary ρ jps h d cinfo args k Q hv hb hs0 hu0 hss0 _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, hb, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    simp only [isBoolCtor, Bool.or_eq_false_iff] at hb
    have hz : (cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0) = true := by simp [hs0, hu0, hss0]
    obtain ⟨k', hk, rfl⟩ := lower_let_ctor_nullary_inv hv hb.1 hb.2 hz hl
    exact .letLit (ih.post hT' hC' hF' hE rfl hH rfl obj_ne_unit (BumpOf.refl _) hk hw hn hTy hcal
      (hA.bind hw _ _ _) hJ)
  | @ctorAlloc ρ jps h h' d cinfo args vs v k Q hv hb hz hvs hlen hal _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', hR⟩ := simFrag_let hF
    rw [hv] at hL hR
    have hss : cinfo.ssize ≤ 1 := by
      simp only [hb, Bool.false_or, decide_eq_true_eq] at hR
      exact hR
    simp only [letClsOK, hb, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, hao⟩ := hL
    obtain ⟨a, rfl⟩ := heapAlloc_ptr hal
    have hH' := hH.alloc (argsObj_conf hE hao hvs) hal
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    simp only [isBoolCtor, Bool.or_eq_false_iff] at hb
    have hz' : (cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0) = false := by
      cases h1 : (cinfo.size == 0) <;> cases h2 : (cinfo.usize == 0) <;> cases h3 : (cinfo.ssize == 0) <;> simp_all
    obtain ⟨ov, sv, ctx1, wrap, k', hc, hk, rfl⟩ := lower_let_ctor_alloc_inv hv hb.1 hb.2 hz' hl
    have hb1 := ctorFields_bump hc
    have hw1 : CtxWF ctx1 := hb1.wf hw
    refine ctorFields_sim hc hw hA hvs hlen hss (fun env1 hA1 _ hm hsc => ?_)
    exact .alloc hm hsc hal (ih.post hT' hC' hF' hE rfl hH' rfl obj_ne_unit hb1 hk hw hn hTy hcal
      (hA1.bind hw1 _ _ _) hJ)
  | resetExcl hv =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF
    obtain ⟨_, _, _, hR⟩ := simFrag_let hF
    simp [hv] at hR
  | resetShared hv =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF
    obtain ⟨_, _, _, hR⟩ := simFrag_let hF
    simp [hv] at hR
  | reuseAlloc hv =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF
    obtain ⟨_, _, _, hR⟩ := simFrag_let hF
    simp [hv] at hR
  | reuseInPlace hv =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF
    obtain ⟨_, _, _, hR⟩ := simFrag_let hF
    simp [hv] at hR
  | @boxSmall ρ jps h d bty y s b k Q hv hs hbits hy _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, hs, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, hyc⟩ := hL
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨srcId, t, hlk, -⟩ := hA y _ hy
    have ht : lnirCls t = .word s := hTy.cls hyc hlk
    have ht' : t = .scalar s := by cases t <;> simp [lnirCls] at ht; rw [ht]
    subst ht'
    obtain ⟨k', hk, rfl⟩ := lower_let_box_inv hv hlk hl
    simp only [hbits, ↓reduceIte]
    refine .letOp (argVals := [.word s b]) ?_ ?_
      (ih.post hT' hC' hF' hE rfl hH rfl obj_ne_unit (BumpOf.refl _) hk hw hn hTy hcal (hA.bind hw _ _ _) hJ)
    · simp [hA.lookup hy hlk]
    · simp [evalPrimOp, hbits]
  | @boxWide ρ jps h h' d bty y s b v k Q hv hs hbits hy hal _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, hs, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, hyc⟩ := hL
    obtain ⟨a, rfl⟩ := heapAlloc_ptr hal
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨srcId, t, hlk, -⟩ := hA y _ hy
    have ht : lnirCls t = .word s := hTy.cls hyc hlk
    have ht' : t = .scalar s := by cases t <;> simp [lnirCls] at ht; rw [ht]
    subst ht'
    obtain ⟨k', hk, rfl⟩ := lower_let_box_inv hv hlk hl
    have hnb : ¬ s.bits ≤ 32 := by omega
    simp only [hnb, ↓reduceIte]
    refine .alloc (objVals := []) (scPairs := [(s, s.clamp b)]) rfl ?_ hal
      (ih.post hT' hC' hF' hE rfl (hH.alloc (by simp) hal) rfl obj_ne_unit (BumpOf.refl _) hk hw hn hTy
        hcal (hA.bind hw _ _ _) hJ)
    simp [hA.lookup hy hlk]
  | @unboxSmall ρ jps h d y s m k Q hv hs1 hbits hy _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨s', rfl⟩ := isWord_eq hL.1
    have := tclsOf_word hdc
    rw [hs1] at this; cases this
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨srcId, sty, s'', k', hty, hlk, hk, rfl⟩ := lower_let_unbox_inv hv hl
    rw [classify_of_scalarOfType hs1] at hty
    cases hty
    simp only [hbits, ↓reduceIte]
    refine .letOp (argVals := [.imm m]) ?_ ?_ (ih.post hT' hC' hF' hE (valConf_canon (clamp_idem _ _)) hH
      rfl (scalar_ne_unit _) (BumpOf.refl _) hk hw hn hTy hcal (hA.bind hw _ _ _) hJ)
    · simp [hA.lookup hy hlk]
    · simp [evalPrimOp, hbits]
  | @unboxWide ρ jps h d y s a o v k Q hv hs1 hbits hy ha hr _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨s', rfl⟩ := isWord_eq hL.1
    have := tclsOf_word hdc
    rw [hs1] at this; cases this
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨srcId, sty, s'', k', hty, hlk, hk, rfl⟩ := lower_let_unbox_inv hv hl
    rw [classify_of_scalarOfType hs1] at hty
    cases hty
    have hnb : ¬ s.bits ≤ 32 := by omega
    simp only [hnb, ↓reduceIte]
    refine .letOp (argVals := [.ptr a]) ?_ (readScalar_projScalar ha hr)
      (ih.post hT' hC' hF' hE (readScalar_conf hr) hH rfl (scalar_ne_unit _) (BumpOf.refl _)
        hk hw hn hTy hcal (hA.bind hw _ _ _) hJ)
    simp [hA.lookup hy hlk]
  | @isShared ρ jps h d y a o k Q hv hy ha _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨rfl, -⟩ := hL
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_isShared_inv hv hl
    refine .letOp (argVals := [.ptr a]) ?_ ?_ (ih.post hT' hC' hF' hE (ite01_conf _) hH rfl (scalar_ne_unit _)
      (BumpOf.refl _) hk hw hn hTy hcal (hA.bind hw _ _ _) hJ)
    · simp [hA.lookup hy hlk]
    · by_cases hr : o.rc = 1 <;> simp [evalPrimOp, ha, hr]
  | @fvarCopy ρ jps h d f v k Q hv hf hwf _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', hnv, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    simp only [letClsOK, Bool.and_eq_true, beq_iff_eq] at hL
    obtain ⟨-, hfc⟩ := hL
    obtain ⟨w, hw', hcw⟩ := hE _ _ hfc
    rw [hf] at hw'; cases hw'
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨dstTy, fId, fTy, k', hcl, hlk, hk, rfl⟩ := lower_let_fvar_copy_inv hv rfl hl
    refine .letOp (argVals := [v]) ?_ ?_ (ih.post hT' hC' hF' hE hcw hH (classify_tcls hdc hcl)
      (ne_unit_of_notVoid hnv hcl) (BumpOf.refl _) hk hw hn hTy hcal (hA.bind hw _ _ _) hJ)
    · simp [hA.lookup hf hlk]
    · simp [evalPrimOp, hwf]
  | @fapPrim ρ jps h d fn args vs v k Q hv hvs hf _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, -, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', -, hF', -⟩ := simFrag_let hF
    rw [hv] at hL
    obtain ⟨s, b, rfl, hcl, hpc⟩ := lcnfScalarFap_class hf
    simp only [letClsOK, hpc, beq_iff_eq] at hL
    subst hL
    have hvc : ValConf (.word s) (.word s b) := valConf_canon hcl
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    have hne := fap_prim_xor_call hf
    cases hm : matchScalarPrimOp? fn with
    | none => exact absurd hm hne
    | some p =>
      obtain ⟨op, opTy⟩ := p
      have hty := matchScalarPrimOp?_ty hm
      have hfv := fapPrim_args_fvars hvs hf
      have hpc' := hpc
      simp only [primCls?, hm, Option.some.injEq] at hpc'
      by_cases hb : (opTy == .scalar .i1) = true
      · obtain ⟨argIds, ctx1, wrap, k', hr, hk, rfl⟩ := lower_let_fap_prim_i1_inv (pf := rfl) hv hm hb hl
        obtain ⟨rfl, rfl, hmap⟩ := resolveArgs_fvars_agree hA args.toList vs hvs hfv _ _ _ hr
        have hty1 : opTy = .scalar .i1 := (lnirType_beq_i1 opTy).1 hb
        have hcmp := lcnfScalarFap_agree_cmp hm hty1 vs h
        rw [hf] at hcmp
        obtain ⟨cbit, hcb, hz⟩ := Option.bind_eq_some_iff.1 hcmp
        have hA1 := allocTemp_varAgree hA hw cbit
        have hw1 := allocTemp_wf hw
        rw [hb] at hpc'
        simp only [ite_true, TCls.word.injEq] at hpc'
        subst hpc'
        refine .letOp (argVals := vs) hmap hcb (.letOp (argVals := [cbit]) ?_ hz ?_)
        · simp [venv_lookup_bind_self]
        · exact ih.post hT' hC' hF' hE hvc hH rfl (scalar_ne_unit _)
            (BumpOf.allocTemp _) hk hw hn hTy hcal (hA1.bind hw1 _ _ _) hJ
      · have hb' : (opTy == .scalar .i1) = false := by simpa using hb
        obtain ⟨argIds, ctx1, wrap, k', hr, hk, rfl⟩ := lower_let_fap_prim_inv (pf := rfl) hv hm hb' hl
        obtain ⟨rfl, rfl, hmap⟩ := resolveArgs_fvars_agree hA args.toList vs hvs hfv _ _ _ hr
        have hty1 : opTy ≠ .scalar .i1 := fun he => hb ((lnirType_beq_i1 opTy).2 he)
        have hval := lcnfScalarFap_agree_val hm hty1 vs h
        rw [hf] at hval
        rw [hb'] at hpc'
        simp only [Bool.false_eq_true, ite_false] at hpc'
        exact .letOp (argVals := vs) hmap hval (ih.post hT' hC' hF' hE hvc hH hpc' hty (BumpOf.refl _) hk hw
          hn hTy hcal (hA.bind hw _ _ _) hJ)
  | @fapLocal ρ jps h d fn args vs dd body ρ' k Q Qmid hv hvs hnp hfl hbody hbind _ _ ihB ihK =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', hnv, hF', hR⟩ := simFrag_let hF
    rw [hv] at hLC hR
    simp only [letCallsOK] at hLC
    have hf : findLocalIn lp.decls fn = some dd := hfl
    obtain ⟨cs, rt, hcs, hrt, hfit, hdr⟩ := callOK_local hLC (noPrim_of_none hnp) hf
    have hdd : dd ∈ lp.decls := List.mem_of_find?_eq_some hfl
    obtain ⟨hTb, hCb⟩ := decl_body hP hdd hbody hcs hrt
    obtain ⟨hpv, hFb⟩ := progSimFrag_decl hPF hdd hbody
    have hvsC : ValsConf cs vs := argsFit_conf hE _ hfit hvs
    have hEnv' := bindL_conf dd.params.toList hcs hvsC hbind
      (show EnvConf [] [] from fun x c hc => by simp [TEnv.cls] at hc)
    simp only [noPrim_of_none hnp, Option.isSome_none, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Option.isNone_iff_eq_none] at hR
    obtain ⟨hcov, htab⟩ := hR
    have hun : tabled callees fn = none → ∀ m, matchRuntimeShimFap? fn m = none := by
      intro hn0
      rw [hn0] at htab
      simp only [Option.isSome_none, Bool.false_eq_true, false_or] at htab
      exact shim_none_of_12 htab.1 htab.2
    have hpv' : ∀ p ∈ dd.params.toList, classifyImpureType? p.type ≠ .ok .unit :=
      fun p hp => notVoidTy_ne (hpv p hp)
    have hentry : CalleeEntry progN pkgPfx callees dd ρ' h body (QC Qmid rt) := by
      intro lps c1 w n1 cB ctxE envB hbp hlB hAB
      have hbp' := hbp
      rw [bindParams_eq] at hbp'
      have hwB := (bindParams_grows hbp (empty_wf pkgPfx callees)).1
      obtain ⟨-, hnu⟩ := bpFold_jps _ _ _ hbp' hpv'
      obtain ⟨hTyB, hcalB⟩ := bpFold_typed (pfx := pkgPfx) (cal := callees) _ _ _ cs [] hbp' hcs
        (fun x c hc => by simp [TEnv.cls] at hc)
      exact ihB (bindCls dd.params.toList cs []) [] rt 16384 16384 16384 n1 c1 cB ctxE envB [] 0 hTb hCb hFb
        hEnv' hH hlB hwB (hnu (fun e he => by simp at he)) hTyB (hcalB ⟨rfl, rfl⟩) hAB (JPT_nil _ _ _ _ _ _ _)
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    refine hLoc hm hs jpsN ρ ρ' h d fn args vs dd body k (QC Q r) (QC Qmid rt) hv hvs hnp hfl hbody hbind hcov hun
      hpv' (fun ty hty => ne_unit_of_notVoid hnv hty) hentry n ctx c ctx' env ?_ hl hw hn hA hcal
    intro v hMid hq n1 c1 ty kc ctx1' env1 hb hty hlk hA1
    exact (ihK v hMid hq.1).post hT' hC' hF' hE (by rw [hdr]; exact hq.2.1) hq.2.2 (classify_tcls hdc hty)
      (ne_unit_of_notVoid hnv hty) hb hlk hw hn hTy hcal hA1 hJ
  | @fapExt ρ jps h d fn args vs k Q Qmid hv hvs hnp hfl hext _ ihK =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    obtain ⟨nT', mC', dc, hdc, hL, hLC, hT', hC'⟩ := let_inv hT hC
    obtain ⟨fS', hnv, hF', hR⟩ := simFrag_let hF
    rw [hv] at hLC hR
    simp only [letCallsOK] at hLC
    have hf : findLocalIn lp.decls fn = none := hfl
    obtain ⟨info, ht, rfl⟩ := callOK_ext hLC (noPrim_of_none hnp) hf
    simp only [noPrim_of_none hnp, Option.isSome_none, Bool.false_or, Bool.and_eq_true] at hR
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    refine hExt hm hs hO jpsN ρ h d fn args vs k (QC Q r) (QC Qmid (lnirCls info.retTy)) hv hvs hnp hfl
      (hX fn info ht _ _ _ hH hext) hR.1 (fun ty hty => ne_unit_of_notVoid hnv hty) n ctx c ctx' env ?_ hl hw hn
      hA hcal
    intro v hMid hq n1 c1 ty kc ctx1' env1 hb hty hlk hA1
    exact (ihK v hMid hq.1).post hT' hC' hF' hE hq.2.1 hq.2.2 (classify_tcls hdc hty)
      (ne_unit_of_notVoid hnv hty) hb hlk hw hn hTy hcal hA1 hJ
  | @inc ρ jps h h' y m chk v k Q hy hchk hinc _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases mC with
    | zero => simp [callsAux] at hC
    | succ mC =>
    cases fS with
    | zero => simp [simFrag] at hF
    | succ fS =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    simp only [simFrag] at hF
    obtain ⟨vid, ty, k', hlk, hk, rfl⟩ := lower_inc_inv hl
    exact .rcInc (hA.lookup hy hlk) hinc (ih Γ J r nT mC fS n ctx k' ctx' env jpsN kk hT.2 hC hF hE
      (hH.rcInc hinc) hk hw hn hTy hcal hA hJ)
  | @dec ρ jps h h' y chk v k Q hy hchk hdec _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases mC with
    | zero => simp [callsAux] at hC
    | succ mC =>
    cases fS with
    | zero => simp [simFrag] at hF
    | succ fS =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    simp only [simFrag] at hF
    obtain ⟨vid, ty, k', hlk, hk, rfl⟩ := lower_dec_inv hl
    exact .rcDec (hA.lookup hy hlk) hdec (ih Γ J r nT mC fS n ctx k' ctx' env jpsN kk hT.2 hC hF hE
      (hH.rcDec hdec) hk hw hn hTy hcal hA hJ)
  | delPtr =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF
    cases fS <;> simp [simFrag] at hF
  | delScalar =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF
    cases fS <;> simp [simFrag] at hF
  | @oset ρ jps h h' y i arg a v k Q hy hv hs _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases mC with
    | zero => simp [callsAux] at hC
    | succ mC =>
    cases fS with
    | zero => simp [simFrag] at hF
    | succ fS =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    simp only [typedAux, Bool.and_eq_true, beq_iff_eq] at hT
    simp only [callsAux] at hC
    simp only [simFrag] at hF
    have hvo : isObjVal v = true := (isObj_iff _).2 (argVal_conf hE hv hT.1.2)
    have hH' := hH.objSet hvo hs
    obtain ⟨xId, xTy, yIds, ctx1, wrap, k', hlx, hr, hk, rfl⟩ := lower_oset_inv hl
    have hAx := varAgreeEx_nil.2 hA
    have hext := hShim.ext "lean_native_rt_ctor_set" (by simp)
    cases arg with
    | type _ _ => simp [argVal] at hv
    | fvar fv =>
      simp only [resolveArgs, bind, Except.bind] at hr
      split at hr
      · rename_i vid fty hlf
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        simp only [argVal] at hv
        refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ hext
          (hShim.oset _ _ _ _ _ _ hs ⟨rfl, rfl⟩) ?_)
        · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_belowV hAx hw (List.not_mem_nil) hy hlx,
            lookup_belowV hAx hw (List.not_mem_nil) hv hlf]
        · rintro w hm ⟨rfl, rfl⟩
          exact ih Γ J r nT mC fS n _ k' ctx' _ jpsN kk hT.2 hC hF hE hH' hk (allocTemp_wf (allocTemp_wf hw))
            (hn.of_vars rfl) (hTy.of_vars rfl) hcal (varAgreeEx_nil.1 (hAx.temp2V hw _ _)) (JPT_ctx _ _ _ _ (c1 := ctx) rfl hJ)
      · simp at hr
    | erased =>
      simp only [resolveArgs, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      simp only [argVal, Option.some.injEq] at hv
      subst hv
      have hw1 : CtxWF ctx.allocTemp.2 := allocTemp_wf hw
      have hA1 : VarAgreeEx ctx.allocTemp.2 [] ρ (env.bind ctx.nextVar (.imm 0)) :=
        VarAgreeEx.of_vars rfl (hAx.tempV hw (Nat.le_refl _) _)
      refine .letLit (.letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ hext
        (hShim.oset _ _ _ _ _ _ hs ⟨rfl, rfl⟩) ?_))
      · have e1 := lookup_belowV hA1 hw1 (List.not_mem_nil) hy hlx (evalLit (.word .i32 (BitVec.ofNat 64 i)))
        simp only [IngestCtx.allocTemp, evalLit] at e1
        have e2 : ((env.bind ctx.nextVar (.imm 0)).bind (ctx.nextVar + 1)
            (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)))).lookup? ctx.nextVar = some (.imm 0) := by
          rw [venv_lookup_bind_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), venv_lookup_bind_self]
        simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, e1, e2]
      · rintro w hm ⟨rfl, rfl⟩
        exact ih Γ J r nT mC fS n _ k' ctx' _ jpsN kk hT.2 hC hF hE hH' hk (allocTemp_wf (allocTemp_wf hw1))
          (hn.of_vars rfl) (hTy.of_vars rfl) hcal (varAgreeEx_nil.1 (hA1.temp2V hw1 _ _)) (JPT_ctx _ _ _ _ (c1 := ctx) rfl hJ)
  | @uset ρ jps h h' y i z a o b j k Q hy hz ha hj hs _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases mC with
    | zero => simp [callsAux] at hC
    | succ mC =>
    cases fS with
    | zero => simp [simFrag] at hF
    | succ fS =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    simp only [simFrag] at hF
    have hAx := varAgreeEx_nil.2 hA
    obtain ⟨xId, xTy, yId, yTy, k', hlx, hly, hk, rfl⟩ := lower_uset_inv hl
    refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ (hShim.ext _ (by simp))
      (hShim.uset _ _ _ _ _ _ _ _ ha hj hs ⟨rfl, rfl⟩) ?_)
    · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_belowV hAx hw (List.not_mem_nil) hy hlx,
        lookup_belowV hAx hw (List.not_mem_nil) hz hly]
    · rintro w hm ⟨rfl, rfl⟩
      exact ih Γ J r nT mC fS n _ k' ctx' _ jpsN kk hT.2 hC hF hE (hH.scalarSet hs) hk
        (allocTemp_wf (allocTemp_wf hw)) (hn.of_vars rfl) (hTy.of_vars rfl) hcal
        (varAgreeEx_nil.1 (hAx.temp2V hw _ _)) (JPT_ctx _ _ _ _ (c1 := ctx) rfl hJ)
  | @sset ρ jps h h' y i off z ty s a o b k Q hst hy hz ha hs _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases mC with
    | zero => simp [callsAux] at hC
    | succ mC =>
    cases fS with
    | zero => simp [simFrag] at hF
    | succ fS =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    simp only [simFrag] at hF
    have hAx := varAgreeEx_nil.2 hA
    obtain ⟨xId, xTy, yId, yTy, shim, sw, k', hlx, hly, hsh, hk, rfl⟩ := lower_sset_inv hl
    refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_
      (hShim.ext _ (Or.inr (Or.inr (Or.inr ⟨ty, sw, hsh⟩))))
      (hShim.sset _ _ _ _ _ _ _ _ _ _ _ _ hsh hst ha hs ⟨rfl, rfl⟩) ?_)
    · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_belowV hAx hw (List.not_mem_nil) hy hlx,
        lookup_belowV hAx hw (List.not_mem_nil) hz hly]
    · rintro w hm ⟨rfl, rfl⟩
      exact ih Γ J r nT mC fS n _ k' ctx' _ jpsN kk hT.2 hC hF hE (hH.writeLcnfScalar hs) hk
        (allocTemp_wf (allocTemp_wf hw)) (hn.of_vars rfl) (hTy.of_vars rfl) hcal
        (varAgreeEx_nil.1 (hAx.temp2V hw _ _)) (JPT_ctx _ _ _ _ (c1 := ctx) rfl hJ)
  | @setTag ρ jps h h' y cidx a k Q hy ht _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases mC with
    | zero => simp [callsAux] at hC
    | succ mC =>
    cases fS with
    | zero => simp [simFrag] at hF
    | succ fS =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    simp only [typedAux, Bool.and_eq_true] at hT
    simp only [callsAux] at hC
    simp only [simFrag] at hF
    have hAx := varAgreeEx_nil.2 hA
    obtain ⟨xId, xTy, k', hlx, hk, rfl⟩ := lower_setTag_inv hl
    refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ (hShim.ext _ (by simp))
      (hShim.setTag _ _ _ _ _ ht ⟨rfl, rfl⟩) ?_)
    · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_belowV hAx hw (List.not_mem_nil) hy hlx]
    · rintro w hm ⟨rfl, rfl⟩
      exact ih Γ J r nT mC fS n _ k' ctx' _ jpsN kk hT.2 hC hF hE (hH.tagSet ht) hk
        (allocTemp_wf (allocTemp_wf hw)) (hn.of_vars rfl) (hTy.of_vars rfl) hcal
        (varAgreeEx_nil.1 (hAx.temp2V hw _ _)) (JPT_ctx _ _ _ _ (c1 := ctx) rfl hJ)
  | @cases ρ jps h tn rt x alts v t body Q hx ht hsel _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases mC with
    | zero => simp [callsAux] at hC
    | succ mC =>
    cases fS with
    | zero => simp [simFrag] at hF
    | succ fS =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨alt, hmem, hga⟩ := selectAlt_mem hsel
    simp only [callsAux, List.all_eq_true] at hC
    simp only [simFrag, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hF
    simp only [typedAux] at hT
    obtain ⟨xc, hxc, hTb, hfitT⟩ : ∃ xc, Γ.cls x = some xc ∧ typedAux nT Γ J r body = true ∧
        ∀ s, xc = .word s → ∀ a ∈ alts.toList, altFits s a = true := by
      rcases hcl : Γ.cls x with _ | xc
      · simp [hcl] at hT
      · cases xc with
        | obj =>
          simp only [hcl, List.all_eq_true] at hT
          refine ⟨.obj, rfl, ?_, fun s hs => by cases hs⟩
          have := hT alt hmem; rwa [hga] at this
        | word s =>
          simp only [hcl, List.all_eq_true, Bool.and_eq_true] at hT
          refine ⟨.word s, rfl, ?_, fun s' hs' a ha => ?_⟩
          · have := (hT alt hmem).2; rwa [hga] at this
          · cases hs'; exact (hT a ha).1
        | void => simp [hcl] at hT
    have hCb := hC alt hmem; rw [hga] at hCb
    have hFb := hF.2 alt hmem; rw [hga] at hFb
    let P : IngestCtx → Prop := fun c => NoUnit c ∧ CtxTyped c Γ ∧ CalOK pkgPfx callees c ∧
      JPT lp.decls callees pkgPfx r kk c J jps jpsN
    have hPj : ∀ c c', JBump c c' → P c → P c' := by
      intro c c' hb hp
      refine ⟨hp.1.of_vars hb.vars, hp.2.1.of_vars hb.vars, ?_, JPT_ctx _ _ _ _ hb.jps hp.2.2.2⟩
      rw [hb.1]; exact hp.2.2.1
    have ihP : SimIHP P progN jpsN [] ρ h body (QC Q r) := fun n' c0 cb c0' env0 hl0 hw0 hp0 hA0 =>
      ih Γ J r nT mC fS n' c0 cb c0' env0 jpsN kk hTb hCb hFb hE hH hl0 hw0 hp0.1 hp0.2.1 hp0.2.2.1
        (varAgreeEx_nil.1 hA0) hp0.2.2.2
    refine simC_cases hPj hx (List.not_mem_nil) ht hsel hF.1 ihP n ctx c ctx' env ?_ ?_ hl hw
      ⟨hn, hTy, hcal, hJ⟩ (varAgreeEx_nil.2 hA)
    · intro vid ty hlk
      exact valCls_at hTy hE hxc hx hlk
    · intro vid ty hlk s hs i kalt pf hm
      subst hs
      have hcls := hTy.cls hxc hlk
      have := hfitT s hcls.symm _ hm
      simpa [altFits] using this
  | @jp ρ jps h fid bn ps ty body k Q _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases mC with
    | zero => simp [callsAux] at hC
    | succ mC =>
    cases fS with
    | zero => simp [simFrag] at hF
    | succ fS =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    obtain ⟨lnParams, ctxBody, wrapBody, lnBody, ctx2, lnK, hbp, hlB, hlK, rfl⟩ := lower_jp_inv hl
    cases hpc : paramCls? ps.toList with
    | none => simp [typedAux, hpc] at hT
    | some cs =>
    simp only [typedAux, callsAux, hpc, Bool.and_eq_true] at hT hC
    simp only [simFrag, Bool.and_eq_true, List.all_eq_true] at hF
    obtain ⟨⟨hvf, hfB⟩, hfK⟩ := hF
    have hvf' : ∀ p ∈ ps.toList, classifyImpureType? p.type ≠ .ok .unit :=
      fun p hp => notVoidTy_ne (hvf p hp)
    have hE' : ERelT lp.decls callees pkgPfx r (JPT lp.decls callees pkgPfx r kk) (.mk fid ps.toList ρ jps body)
        (.mk ctx.nextJp lnParams env jpsN (wrapBody lnBody)) ctx.nextJp cs :=
      ⟨rfl, ctx, ctxBody, wrapBody, lnBody, ctx2, n, Γ, J, nT, mC, fS, hw, hn, rfl, hvf', hbp, hlB, rfl, hA, hpc,
        hE, hTy, hcal, hT.1, hC.1, hfB, hJ⟩
    have hJ' := JPT_jp _ _ _ _ hw hJ hE'
    have hw1 := allocJp_wf hw fid
    have g1 := bindParams_grows hbp hw1
    have g2 := lower_grows n _ _ _ _ hlB g1.1
    have hwK := (Grows.reset hw1 g1 g2).1
    exact .jp (ih Γ ((fid, cs) :: J) r nT mC fS n _ lnK ctx' env _ (kk + 1) hT.2 hC.2 hfK hE hH hlK hwK
      (hn.of_vars rfl) (hTy.of_vars rfl) hcal (hA.of_vars rfl)
      (JPT_ctx _ _ _ _ (c1 := (ctx.allocJp fid).2) rfl hJ'))
  | @jmp ρ jps h fid args vs ps capEnv capJps body ρ' Q hargs hfind hbind _ ih =>
    intro Γ J r nT mC fS n ctx c ctx' env jpsN kk hT hC hF hE hH hl hw hn hTy hcal hA hJ
    cases nT with
    | zero => simp [typedAux] at hT
    | succ nT =>
    cases n with
    | zero => exact absurd hl (lower_zero _ _ _)
    | succ n =>
    cases hfj : (J.find? (·.1 == fid)).map (·.2) with
    | none => simp [typedAux, hfj] at hT
    | some cs =>
    simp only [typedAux, hfj, beq_iff_eq] at hT
    obtain ⟨jpId, argIds, wrap, hlj, hr, rfl⟩ := lower_jmp_inv hl
    obtain ⟨jid, e, eN, hlj', hfe, hfN, hER⟩ := JPT_get _ _ _ _ hJ hfj
    rw [hlj] at hlj'; cases hlj'
    rw [hfind] at hfe; cases hfe
    rcases eN with ⟨jid', lps, capEnvN, capJpsN, bodyN⟩
    have hER0 := hER
    obtain ⟨rfl, ctxD, ctxBody, wrapB, lnB, ctx2, n', Γc, Jc, nT', mC', fS', hwD, hnD, hjid, hvf, hbp, hlB, rfl,
      hAD, hpc, hEc, hTyD, hcalD, hTB, hCB, hFB, hJD⟩ := hER
    have hbp' := hbp
    rw [bindParams_eq] at hbp'
    obtain ⟨newPs, env'', h1, h2, h3, h4, h5⟩ :=
      bpFold_agree ps [] _ id _ vs capEnv ρ' capEnvN hvf hbp' hbind (allocJp_wf hwD fid) (hAD.of_vars rfl)
    simp only [List.nil_append] at h1 h2
    subst h1 h2
    obtain ⟨hjps, hnu⟩ := bpFold_jps ps _ _ hbp' hvf
    obtain ⟨hTyB, hcalB⟩ := bpFold_typed (pfx := pkgPfx) (cal := callees) ps _ _ cs Γc hbp' hpc (hTyD.of_vars rfl)
    have hbump := resolveArgs_bump _ _ hr
    have hn' : NoUnit ctx' := hn.of_vars (by rw [hbump.1])
    have hvsC : ValsConf cs vs := argsCls_conf hE args.toList hT hargs
    have hEB := bindL_conf ps hpc hvsC hbind hEc
    refine c4_resolveArgs_sim _ args.toList ctx argIds ctx' wrap vs env hr hargs hA hw ?_
    intro env' _ hm
    subst hjid
    refine .jmp (argVals := vs) (by rw [stripWorldArgs_noUnit hn']; exact hm) hfN h3 ?_
    have hJB := JPT_jp _ _ _ _ hwD hJD hER0
    exact ih _ _ r nT' mC' fS' n' ctxBody lnB ctx2 env'' _ (kk + 1) hTB hCB hFB hEB hH hlB h5
      (hnu (hnD.of_vars rfl)) hTyB (hcalB hcalD) h4 (JPT_ctx _ _ _ _ hjps hJB)

end Main

/-! ## The final theorem -/

theorem decl_cls {d : Lean.Compiler.LCNF.Decl .impure} (hF : DeclInFragment d) :
    ∃ cs r, paramCls? d.params.toList = some cs ∧
      tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r := by
  obtain ⟨-, c, -, -, hdt, -⟩ := DeclInFragment_iff.1 hF
  unfold declTyped at hdt
  split at hdt
  · exact ⟨_, _, by assumption, by assumption⟩
  · simp at hdt

/-- **Ingest soundness (C4).** For every declaration `d` of a program in the checked fragment
    (`ProgInFragment`, which includes C1's `noReuse` and `resetDisciplined`, plus the interim checked
    restriction `progSimFrag`), with conforming inputs (`InputsConform`), conforming extern results
    (`ExtResultsConform`), oracle and shim agreement, and an injective mangling, every LCNF behaviour
    (`LCNFEval … Q`) of `d`'s body is matched by the ingested LNIR body: binding the arguments succeeds
    and the LNIR body's omniscient evaluation reaches `Q`, with the result conforming to `d`'s return
    class and the final heap conforming. The two call cases come in as the interface lemmas
    `FapLocalSim` / `FapExtSim` (C2). -/
theorem ingest_sound {lp : LProg} {progN : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    (hP : ProgInFragment lp callees = true) (hPF : progSimFrag lp callees = true)
    (hX : ExtResultsConform callees lp.extCall)
    (hO : OracleAgree callees lp.extCall progN.extCall) (hShim : ShimAgree progN)
    (hm : ingestDecls pkgPfx callees lp.decls = .ok progN.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    (hLoc : FapLocalSim lp progN pkgPfx callees) (hExt : FapExtSim lp progN pkgPfx callees)
    {d : Lean.Compiler.LCNF.Decl .impure} (hd : d ∈ lp.decls) {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEval lp ρ [] h code Q) :
    ∃ envN, bindParamList dN.params args [] = some envN ∧
      OmniEval progN envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval progN envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h') := by
  obtain ⟨hF, -, -⟩ := ProgInFragment_iff.1 hP d hd
  obtain ⟨cs, r, hc, hr⟩ := decl_cls hF
  obtain ⟨hTb, hCb⟩ := decl_body hP hd hcode hc hr
  obtain ⟨hpv, hFb⟩ := progSimFrag_decl hPF hd hcode
  have hnv : ∀ p ∈ d.params.toList, classifyImpureType? p.type ≠ .ok .unit :=
    fun p hp => notVoidTy_ne (hpv p hp)
  have hEnv := bindL_conf d.params.toList hc (argsConformB_valsConf _ hI.1 hc) hbind
    (show EnvConf [] [] from fun x c hc => by simp [TEnv.cls] at hc)
  obtain ⟨code', params, ctx1, wrapBody, retTy, body, ctxE, -, hv, hb, -, hl, rfl⟩ := lowerImpureDecl_inv hlow
  rw [hcode] at hv
  cases hv
  have hb0 := hb
  rw [bindParams_eq] at hb
  obtain ⟨newPs, env', h1, h2, h3, h4, h5⟩ :=
    bpFold_agree _ [] _ id _ args [] ρ [] hnv hb hbind (empty_wf _ _) (VarAgree.nil _ _)
  obtain ⟨-, hnu⟩ := bpFold_jps _ _ _ hb hnv
  obtain ⟨hTy, hcal⟩ := bpFold_typed (pfx := pkgPfx) (cal := callees) _ _ _ cs [] hb hc
    (fun x c hc => by simp [TEnv.cls] at hc)
  simp only [List.nil_append] at h1
  simp only at h1 h2
  subst h1 h2
  have hsim := sim_main hP hX hShim hPF hm hs hO hLoc hExt hev (bindCls d.params.toList cs []) [] r 16384 16384
    16384 _ _ _ _ env' [] 0 hTb hCb hFb hEnv (heapConformB_conf hI.2) hl h5
    (hnu (fun e he => by simp at he)) hTy (hcal ⟨rfl, rfl⟩) h4 (JPT_nil _ _ _ _ _ _ _)
  exact ⟨env', h3, hsim.mono (fun _ _ hq => hq.1), r, hr, hsim⟩

