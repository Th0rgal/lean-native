import LeanNative.Proofs.Continuity.SipRoundSlice
import LeanNative.Proofs.Lowering.ObjPipe
import LeanNative.Proofs.Lowering.ObjMemFrame
import LeanNative.Proofs.Lowering.ObjCallBridge
import LeanNative.Proofs.Lowering.ObjDecl

/-!
# Wave T4a+b: interprocedural `ObjPipe` ByteMem simulation & boxed `l_sipRoundV1___boxed` L3

1. `pipeline_lower_sim_fn_obj_calls_mem`: generalizes `ObjPipe.pipeline_lower_sim_fn_obj_mem`
   from call-free straight-line object bodies (`sCodeO (fun _ => false)`) to `sCodeO` bodies that
   may call scalar callees `cl` (each declared in a scalar sub-module `mSc ⊆ m` checked by
   `callModJOK`, whose lowered functions are memory-free, closed under `cl`, and keep caller
   memory unchanged under `RC oracle ll k`). The scalar `CallSim` for `cl` is lifted from the
   scalar sub-module's lowered module `llSc` to the full lowered module `ll` because the emitted
   declarations of `ll` agree with those of `llSc` on `scNames`.
2. `sipRoundV1Boxed_emitted_llvm_bytemem_correct`: the boxed wrapper `l_sipRoundV1___boxed` run
   through production `ExtAttrs.emitModuleLLVMExtAttr?` → `LLVMAst.parseModule` →
   `execBlockBy` over `ByteMem` (`HeapMemS`) across its internal calls
   `l_sipRoundV1___boxed → l_sipRoundV1 → l_rotl64Sip` for all `2^128` `(v0, v1 : UInt64)` pairs
   under any `ObjShims oracle`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Transform LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel
open LeanNative.Proofs.Lowering

/-! ## 1. Interprocedural object pipeline theorem -/

/-- The scalar sub-module of an optimized module: the declarations named in `scNames`, no externs. -/
def scSubMod (mOpt : Module) (scNames : List String) : Module :=
  { moduleName := mOpt.moduleName, decls := mOpt.decls.filter (fun d => scNames.contains d.name),
    externSigs := [] }

/-- The list of declaration names selected by `scSubMod`. -/
def scSubModNames (mOpt : Module) (scNames : List String) : List String :=
  (mOpt.decls.filter (fun d => scNames.contains d.name)).map Decl.name

/-- Types other than `.scalar .usize` and `.unit`: on `{.scalar .i1, .scalar .i8, .scalar .i16,
    .scalar .i32, .scalar .i64, .obj}`, `llvmTypeOfLNIR` is injective. -/
def noUsizeUnitTy : LNIRType → Bool
  | .scalar .usize | .unit => false
  | _ => true

theorem noUsizeUnitTy_eq {t t' : LNIRType} (h : noUsizeUnitTy t = true) (ht : t ≠ .obj)
    (h' : noUsizeUnitTy t' = true) (heq : llvmTypeOfLNIR t' = llvmTypeOfLNIR t) :
    t' = t ∧ t' ≠ .obj := by
  cases t with
  | scalar s =>
    cases s with
    | usize => simp [noUsizeUnitTy] at h
    | i1 | i8 | i16 | i32 | i64 =>
      cases t' with
      | scalar s' => cases s' <;> simp [noUsizeUnitTy, llvmTypeOfLNIR, intWidthOfScalar] at h' heq ⊢
      | obj => simp [llvmTypeOfLNIR, intWidthOfScalar] at heq
      | unit => simp [noUsizeUnitTy] at h'
  | obj => exact absurd rfl ht
  | unit => simp [noUsizeUnitTy] at h

/-- All `modTysJ` types of `m` satisfy `noUsizeUnitTy` and are not `.obj`. -/
def modTysNoUsize (m : Module) : Bool :=
  (modTysJ m).all (fun t => noUsizeUnitTy t && decide (t ≠ .obj))

/-- `noUsizeUnitTy` check on straight-line object code. -/
def noUsizeUnitCode : Code → Bool
  | .ret _ => true
  | .letLit _ ty _ k => noUsizeUnitTy ty && noUsizeUnitCode k
  | .letOp _ ty _ _ k => noUsizeUnitTy ty && noUsizeUnitCode k
  | .call _ ty _ _ k => noUsizeUnitTy ty && noUsizeUnitCode k
  | .rcDec _ _ k => noUsizeUnitCode k
  | .alloc _ _ _ _ k => noUsizeUnitCode k
  | _ => false

/-- `noUsizeUnitTy` check on a declaration (params, result, body). -/
def noUsizeUnitDecl (d : Decl) : Bool :=
  d.params.all (fun p => noUsizeUnitTy p.ty) && noUsizeUnitTy d.retTy && noUsizeUnitCode d.body

/-- Per-declaration check on an already-prepared module `m0` for a `sCodeO` body `fn` whose calls
    target the scalar sub-module `mSc = scSubMod m0 scNames`. -/
def lowerFnObjCallsOK (m0 : Module) (arch : TargetArch) (fn : String) (scNames : List String) : Bool :=
  let mSc := scSubMod m0 scNames
  let ok : String → Bool := fun f => decide (mSc.decls.find? (·.name == f) ≠ none)
  hasNoDupStr (m0.decls.map (·.name)) &&
    (m0.externSigs.all fun e => !ok e.1) &&
    scNames.all ok &&
    closedBJ scNames m0 && callModJOK mSc && modTysNoUsize mSc &&
    (match lowerModuleChecked m0 arch with
      | some ll => noShimNames ll &&
          (match m0.decls.find? (·.name == fn) with
            | some d => sCodeO ok d.body && noUsizeUnitDecl d
            | none => false) &&
          mSc.decls.all (fun dSc => match ll.fns.find? (·.name == dSc.name) with
            | some fng => memFreeFn ok fng
            | none => false) &&
          (match lowerModuleFrag mSc with
            | some llSc =>
                mSc.decls.all (fun dSc => ll.fns.find? (·.name == dSc.name) == llSc.fns.find? (·.name == dSc.name))
            | none => false)
      | none => false)

/-- Per-declaration check for a `sCodeO` body whose calls target the scalar sub-module `mSc`:
    `mSc` (declarations `scNames` of the optimized module) is a call-admitting tree/DAG fragment
    whose lowered functions are memory-free and closed under `scNames`, and agrees with the full
    lowered module `ll` on every name in `scNames`. -/
def pipeLowerFnObjCallsOK (extSig : Sig) (m : Module) (S : List String) (fn : String)
    (scNames : List String) (arch : TargetArch := .x86_64) : Bool :=
  let mOpt := (optimizeModule m).1
  let T := closeOver fn mOpt
  S.contains fn && T.contains fn && pipeOwnOK extSig m S && closedBJ T mOpt &&
    scNames.all T.contains && lowerFnObjCallsOK (subOf mOpt T) arch fn scNames

/-! ## 2. `CallSimONoUsize`, `EnvNoUsize`, and the restricted scalar-to-object bridge -/

/-- Object call hypothesis restricted to `noUsizeUnitTy` argument/result types. -/
def CallSimONoUsize (R : RunCall) (prog : ProgEnv) (ok : String → Bool)
    (L : List (String × List LNIRType × LNIRType)) : Prop :=
  ∀ (φ : AddrMap) σ r ty f f' pTys rTy tys vals h Qmid lvs,
    ok f = true → L.find? (·.1 == f) = some (f', pTys, rTy) →
    pTys.map llvmTypeOfLNIR = tys.map llvmTypeOfLNIR → llvmTypeOfLNIR rTy = llvmTypeOfLNIR ty →
    noUsizeUnitTy ty = true → (∀ t ∈ tys, noUsizeUnitTy t = true) →
    HeapMemS φ h σ.mem → HInv h → TysO φ tys vals lvs → CallSem prog f vals h Qmid →
    ∃ lv mem' v h' φ', R σ (some r) .ccc (llvmTypeOfLNIR ty) f lvs = .inr (bindReg { σ with mem := mem' } r lv) ∧
      Qmid v h' ∧ HeapMemS φ' h' mem' ∧ HInv h' ∧ h.nextAddr ≤ h'.nextAddr ∧
      (∀ b, b < h.nextAddr → φ' b = φ b) ∧ VRel φ' ty v lv ∧ (∀ c, v = .ptr c → c < h'.nextAddr)

/-- Every variable type in `st` satisfies `noUsizeUnitTy`. -/
def EnvNoUsize (st : LowerState) : Prop :=
  ∀ x ty op, st.lookupVar? x = some (ty, op) → noUsizeUnitTy ty = true

theorem EnvNoUsize.congr {st st' : LowerState} (h : EnvNoUsize st) (ht : st'.varTys = st.varTys)
    (ho : st'.varOps = st.varOps) : EnvNoUsize st' := by
  intro x ty op hx
  have he : st'.lookupVar? x = st.lookupVar? x := by simp [LowerState.lookupVar?, ht, ho]
  exact h x ty op (he ▸ hx)

theorem EnvNoUsize.bind {st : LowerState} {d ty o} (h : EnvNoUsize st) (ht : noUsizeUnitTy ty = true) :
    EnvNoUsize (st.bindVar d ty o) := by
  intro x t op hx
  rw [lookupVar_bindVar] at hx
  split at hx
  · cases hx; exact ht
  · exact h x t op hx

theorem EnvNoUsize.needExtern (st : LowerState) (s : String) (h : EnvNoUsize st) :
    EnvNoUsize (st.needExtern s) :=
  h.congr (by unfold LowerState.needExtern; split <;> rfl)
    (by unfold LowerState.needExtern; split <;> rfl)

theorem llvmTypeOfLNIR_ne_ptr_of_nonobj {t : LNIRType} (h : t ≠ .obj) :
    llvmTypeOfLNIR t ≠ LLVMType.ptr 0 := by
  cases t with
  | obj => exact absurd rfl h
  | scalar s => intro he; exact nomatch he
  | unit => intro he; exact nomatch he

/-- `CallSimONoUsize` from scalar `CallSim`, a memory frame, and the `noUsizeUnitTy` signature check. -/
theorem callSimONoUsize_of_callSim {R : RunCall} {prog : ProgEnv} {tp : LNIRType → Bool}
    {ok : String → Bool} {L : List (String × List LNIRType × LNIRType)}
    (HC : CallSim R prog tp ok L) (hMF : MemFrame R ok)
    (hsig : ∀ f f' pTys rTy, ok f = true → L.find? (·.1 == f) = some (f', pTys, rTy) →
      ∀ t, (t ∈ pTys ∨ t = rTy) → tp t = true ∧ noUsizeUnitTy t = true ∧ t ≠ .obj) :
    CallSimONoUsize R prog ok L := by
  intro φ σ r ty f f' pTys rTy tys vals h Qmid lvs hok hL hpt hrt hty htys H hI htl hcs
  have hT : ∀ t ∈ tys, tp t = true ∧ t ≠ .obj := by
    intro t ht
    obtain ⟨p, hp, e⟩ := mem_of_map_eq pTys tys hpt t ht
    have hpSig := hsig f f' pTys rTy hok hL p (Or.inl hp)
    have htpT : tp p = true := hpSig.1
    have hnoP : noUsizeUnitTy p = true := hpSig.2.1
    have hneP : p ≠ .obj := hpSig.2.2
    have htNo : noUsizeUnitTy t = true := htys t ht
    have hneT : t ≠ .obj := by
      intro hte
      have h1 : llvmTypeOfLNIR p ≠ LLVMType.ptr 0 := llvmTypeOfLNIR_ne_ptr_of_nonobj hneP
      rw [hte] at e; exact h1 e.symm
    obtain ⟨rfl, -⟩ := noUsizeUnitTy_eq hnoP hneP htNo e
    exact ⟨htpT, hneP⟩
  have htySig := hsig f f' pTys rTy hok hL rTy (Or.inr rfl)
  have hneTy : ty ≠ .obj := by
    intro hte
    have h1 : llvmTypeOfLNIR rTy ≠ LLVMType.ptr 0 := llvmTypeOfLNIR_ne_ptr_of_nonobj htySig.2.2
    rw [hte] at hrt; exact h1 hrt
  have htyEq : ty = rTy := (noUsizeUnitTy_eq htySig.2.1 htySig.2.2 hty hrt.symm).1
  obtain ⟨lv, mem', v, hR, hQ, hvl, hvn⟩ := HC σ r ty f f' pTys rTy tys vals h Qmid lvs hok hL hpt hrt
    (fun t ht => (hT t ht).1) (htyEq ▸ htySig.1) (tysO_tysLL tys vals lvs (fun t ht => (hT t ht).2) htl) hcs
  have hm : mem' = σ.mem := hMF σ r _ f lvs _ hok hR
  subst hm
  refine ⟨lv, σ.mem, v, h, φ, hR, hQ, H, hI, Nat.le_refl _, fun _ _ => rfl,
    vrel_of_nonobj hneTy hvl hvn, ?_⟩
  intro c hc; subst hc; cases ty <;> simp [ValLL] at hvl

theorem noUsizeUnitCode_types : ∀ {c : Code}, noUsizeUnitCode c = true →
    ∀ {dst ty f args k}, c = .call dst ty f args k → noUsizeUnitTy ty = true := by
  intro c hc dst ty f args k he; subst he; exact (by simpa [noUsizeUnitCode] using hc : noUsizeUnitTy ty = true ∧ noUsizeUnitCode k = true).1

theorem EnvNoUsize.paramFold : ∀ (ps : List Param) (b : LowerState × List LLVMParam),
    EnvNoUsize b.1 → (∀ p ∈ ps, noUsizeUnitTy p.ty = true) → EnvNoUsize (ps.foldl paramStep b).1
  | [], _, hb, _ => hb
  | p :: ps, b, hb, hp => EnvNoUsize.paramFold ps (paramStep b p)
      ((hb.congr (st' := (b.1.freshVarReg p.id).2) rfl rfl).bind (hp p (by simp)))
      (fun q hq => hp q (by simp [hq]))

/-- Types of arguments of a call, from `EnvLLO` + `EnvNoUsize`. -/
theorem argsO_types {φ : AddrMap} {st : LowerState} {env : VarEnv} {σ : ExecState}
    (hE : EnvLLO φ st env σ) (hN : EnvNoUsize st) :
    ∀ (args : List VarId) vals argPairs,
    args.mapM env.lookup? = some vals → args.mapM (argPairOf st) = some argPairs →
    ∃ tys, TysO φ tys vals (argPairs.map fun p => evalTypedOperand σ p.1 p.2) ∧
      argPairs.map (·.1) = tys.map llvmTypeOfLNIR ∧ ∀ t ∈ tys, noUsizeUnitTy t = true
  | [], vals, argPairs, h1, h2 => by
    simp at h1 h2; subst h1; subst h2; exact ⟨[], trivial, rfl, by simp⟩
  | a :: rest, vals, argPairs, h1, h2 => by
    simp only [List.mapM_cons, bind, Option.bind] at h1 h2
    cases hv : env.lookup? a with
    | none => simp [hv] at h1
    | some v =>
      cases hvs : rest.mapM env.lookup? with
      | none => simp [hv, hvs] at h1
      | some vs =>
        simp [hv, hvs] at h1; subst h1
        cases hp : argPairOf st a with
        | none => simp [hp] at h2
        | some pr =>
          cases hps : rest.mapM (argPairOf st) with
          | none => simp [hp, hps] at h2
          | some ps =>
            simp [hp, hps] at h2; subst h2
            obtain ⟨tys, ht, he, hno⟩ := argsO_types hE hN rest vs ps hvs hps
            simp only [argPairOf, bind, Option.bind] at hp
            cases hl : st.lookupVar? a with
            | none => simp [hl] at hp
            | some q =>
              obtain ⟨vTy, op⟩ := q
              simp [hl] at hp; subst hp
              obtain ⟨v', e1, e2, e4⟩ := hE a vTy op hl
              rw [hv] at e1; cases e1
              refine ⟨vTy :: tys, ⟨?_, ht⟩, by simp [he], fun t ht' => ?_⟩
              · show VRel φ vTy v (evalTypedOperand σ (llvmTypeOfLNIR vTy) op)
                rw [evalTyped_old σ _ e4]; exact e2
              · simp only [List.mem_cons] at ht'
                rcases ht' with rfl | ht'
                · exact hN a _ op hl
                · exact hno t ht'

/-- Call step for `CallSimONoUsize` (adapted from `call_env_step`). -/
theorem call_env_stepN {prog : ProgEnv} {ok : String → Bool} {L : List (String × List LNIRType × LNIRType)}
    {R : RunCall} (hC : CallSimONoUsize R prog ok L) {φ : AddrMap} {st st1 : LowerState} {env : VarEnv}
    {σ : ExecState} {dst : VarId} {ty : LNIRType} {f f' : String} {args : List VarId}
    {argPairs : List (LLVMType × Operand)} {pTys : List LNIRType} {rTy : LNIRType} {vals : List Val}
    {h : Heap} {Qmid : Val → Heap → Prop}
    (hE : EnvLLO φ st env σ) (hN : EnvNoUsize st) (hP : EnvPtrs env h.nextAddr)
    (H : HeapMemS φ h σ.mem) (hI : HInv h)
    (hok : ok f = true) (hL : L.find? (·.1 == f) = some (f', pTys, rTy))
    (hap : args.mapM (argPairOf st) = some argPairs) (hpt : pTys.map llvmTypeOfLNIR = argPairs.map (·.1))
    (hrt : llvmTypeOfLNIR rTy = llvmTypeOfLNIR ty) (hty : noUsizeUnitTy ty = true)
    (h1 : st1.nextTmp = st.nextTmp + 1) (hT : st1.varTys = st.varTys) (hO : st1.varOps = st.varOps)
    (hav : args.mapM env.lookup? = some vals) (hcs : CallSem prog f vals h Qmid) :
    ∃ σ' v h' φ', execInstrsBy R σ [.call (some (varReg dst st.nextTmp)) (llvmTypeOfLNIR ty) f argPairs] = .inr σ' ∧
      Qmid v h' ∧ HeapMemS φ' h' σ'.mem ∧ HInv h' ∧
      EnvLLO φ' (st1.bindVar dst ty (.reg (varReg dst st.nextTmp))) (env.bind dst v) σ' ∧
      EnvPtrs (env.bind dst v) h'.nextAddr ∧ σ'.globals = σ.globals ∧
      EnvNoUsize (st1.bindVar dst ty (.reg (varReg dst st.nextTmp))) := by
  obtain ⟨tys, htl, htys, hno⟩ := argsO_types hE hN args vals argPairs hav hap
  obtain ⟨lv, mem', v, h', φ', hR, hQ, H', hI', hle, hag, hvr, hvp⟩ :=
    hC φ σ (varReg dst st.nextTmp) ty f f' pTys rTy tys vals h Qmid _ hok hL (hpt.trans htys) hrt hty hno H hI htl hcs
  refine ⟨bindReg { σ with mem := mem' } (varReg dst st.nextTmp) lv, v, h', φ',
    by simp only [execInstrsBy, stepInstrBy]; rw [hR], hQ, H', hI', ?_, ?_, rfl, ?_⟩
  · have hE1 := ((hE.agree hag hP).mem mem').bindFresh (d := dst) (ty := ty) (v := v) (lv := lv) hvr
    exact hE1.congr (by simp [LowerState.bindVar, LowerState.freshVarReg, hT])
      (by simp [LowerState.bindVar, LowerState.freshVarReg, hO])
      (by simp [LowerState.bindVar, LowerState.freshVarReg, h1])
  · exact (hP.mono hle).bind hvp
  · exact (hN.congr hT hO).bind hty

/-- `bindVar` only changes `varTys`/`varOps` by consing the destination. -/
theorem emitRtCall_bindVar_vt {st st1 : LowerState} {reg : Option RegName} {r : LLVMType} {sym : String}
    {args : List (LLVMType × Operand)} {d : VarId} {dstTy : LNIRType} {o' : Operand} {x : LLVMInstr × LowerState}
    (h : emitRtCall st reg r sym args = some x) (hs : x.2.bindVar d dstTy o' = st1) :
    ∃ o, st1.varTys = (d, dstTy) :: st.varTys ∧ st1.varOps = (d, o) :: st.varOps := by
  obtain ⟨h1, h2⟩ := emitRtCall_vt h
  have e1 : st1.varTys = (d, dstTy) :: st.varTys := by rw [← hs]; simp only [LowerState.bindVar, h1]
  have e2 : st1.varOps = (d, o') :: st.varOps := by rw [← hs]; simp only [LowerState.bindVar, h2]
  exact ⟨o', e1, e2⟩

/-- `lowerPrimOp` at the 4 `sOpOK` object ops (`projObj`, `projScalar`, `box`, `unbox`) ends in
    `emitRtCall` followed by `bindVar`. -/
theorem sOpOK_lowerPrimOp_vt {st st1 : LowerState} {d : VarId} {ty : LNIRType} {op : PrimOp}
    {args : List VarId} {ins : List LLVMInstr} (hN : EnvNoUsize st)
    (hok : sOpOK op args = true) (h : lowerPrimOp st d ty op args = some (ins, st1))
    (hty : noUsizeUnitTy ty = true) :
    ∃ o, st1.varTys = (d, ty) :: st.varTys ∧ st1.varOps = (d, o) :: st.varOps ∧
      EnvNoUsize st1 := by
  have mk : ∀ (st' : LowerState) (ty' : LNIRType), noUsizeUnitTy ty' = true →
      st'.varTys = (d, ty') :: st.varTys → st'.varOps = (d, Operand.reg (varReg d st.nextTmp)) :: st.varOps →
      EnvNoUsize st' := fun st' ty' ht' h1 h2 =>
    (hN.bind ht').congr (by simp only [LowerState.bindVar] at h1 ⊢; exact h1)
      (by simp only [LowerState.bindVar] at h2 ⊢; exact h2)
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> cases op <;> simp [sOpOK] at hok
  case cons.nil.projObj =>
    obtain ⟨oa, hla, rfl, -, rfl, rfl⟩ := lowerPrimOp_projObj h
    obtain ⟨h1, h2, -, -, -, -, -⟩ := needExtern_bindVar (st.freshVarReg d).2 "lean_native_rt_ctor_get" d .obj
      (.reg (varReg d st.nextTmp))
    exact ⟨Operand.reg (varReg d st.nextTmp), by rw [h1]; rfl, by rw [h2]; rfl,
      mk _ .obj hty (by rw [h1]; simp [LowerState.bindVar, LowerState.freshVarReg])
        (by rw [h2]; simp only [LowerState.bindVar, LowerState.freshVarReg])⟩
  case cons.nil.projScalar =>
    obtain ⟨oa, sym, w, hla, rfl, -, hsh, rfl, rfl⟩ := lowerPrimOp_projScalar h
    obtain ⟨h1, h2, -, -, -, -, -⟩ := needExtern_bindVar (st.freshVarReg d).2 sym d (.scalar _)
      (.reg (varReg d st.nextTmp))
    exact ⟨Operand.reg (varReg d st.nextTmp), by rw [h1]; rfl, by rw [h2]; rfl,
      mk _ _ hty (by rw [h1]; simp only [LowerState.bindVar, LowerState.freshVarReg])
        (by rw [h2]; simp only [LowerState.bindVar, LowerState.freshVarReg])⟩
  case cons.nil.box =>
    subst hok
    obtain ⟨oa, hla, rfl, rfl, rfl⟩ := lowerPrimOp_box32 h
    obtain ⟨h1, h2, -, -, -, -, -⟩ := needExtern_bindVar (st.freshVarReg d).2 "lean_native_rt_box_uint32" d .obj
      (.reg (varReg d st.nextTmp))
    exact ⟨Operand.reg (varReg d st.nextTmp), by rw [h1]; rfl, by rw [h2]; rfl,
      mk _ .obj hty (by rw [h1]; simp [LowerState.bindVar, LowerState.freshVarReg])
        (by rw [h2]; simp only [LowerState.bindVar, LowerState.freshVarReg])⟩
  case cons.nil.unbox =>
    rcases hok with rfl | rfl
    · obtain ⟨oa, hla, rfl, rfl, rfl⟩ := lowerPrimOp_unbox32 h
      obtain ⟨h1, h2, -, -, -, -, -⟩ := needExtern_bindVar (st.freshVarReg d).2 "lean_native_rt_unbox_uint32" d
        (.scalar .i32) (.reg (varReg d st.nextTmp))
      exact ⟨Operand.reg (varReg d st.nextTmp), by rw [h1]; rfl, by rw [h2]; rfl,
        mk _ _ hty (by rw [h1]; simp only [LowerState.bindVar, LowerState.freshVarReg])
          (by rw [h2]; simp only [LowerState.bindVar, LowerState.freshVarReg])⟩
    · obtain ⟨oa, hla, rfl, rfl, rfl⟩ := lowerPrimOp_unbox8 h
      obtain ⟨h1, h2, -, -, -, -, -⟩ := needExtern_bindVar ({ st with nextTmp := st.nextTmp + 1 + 1 } : LowerState)
        "lean_native_rt_unbox" d (.scalar .i8) (.reg (varReg d st.nextTmp))
      exact ⟨Operand.reg (varReg d st.nextTmp), by rw [h1]; rfl, by rw [h2]; rfl,
        mk _ _ hty (by rw [h1]; simp only [LowerState.bindVar])
          (by rw [h2]; simp only [LowerState.bindVar])⟩

/-- `lowerPrimOp` steps preserve `EnvNoUsize` under `oOK`. -/
theorem lowerPrimOp_envNoUsize {st st1 : LowerState} {d : VarId} {ty : LNIRType} {op : PrimOp}
    {args : List VarId} {ins : List LLVMInstr} (hN : EnvNoUsize st)
    (hok : oOK op args = true)
    (h : lowerPrimOp st d ty op args = some (ins, st1)) (hty : noUsizeUnitTy ty = true) :
    EnvNoUsize st1 := by
  cases hsr : sOpOK op args with
  | false =>
    have hop : opOK op args = true := by
      simp only [oOK, hsr, Bool.false_or] at hok
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;> cases op <;> simp [opL, isBin, opOK] at hok ⊢
    obtain ⟨o, h1, h2⟩ := lowerPrimOp_vt hop h
    have hbase : EnvNoUsize (st.bindVar d ty o) := hN.bind hty
    exact hbase.congr (by show st1.varTys = _; exact h1) (by show st1.varOps = _; exact h2)
  | true =>
    obtain ⟨o, h1, h2, h3⟩ := sOpOK_lowerPrimOp_vt hN hsr h hty
    exact h3

theorem obj_simN (rt : LLVMType) {oracle : Oracle} (hS : ObjShims oracle) {mod_ : LLVMModule}
    (hM : NoShimFns mod_) (k : Nat) (prog : ProgEnv) (J : JPEnv) (ok : String → Bool)
    (L E : List (String × List LNIRType × LNIRType))
    (HC : CallSimONoUsize (RC oracle mod_ k) prog ok L ∧ CallSimONoUsize (RC oracle mod_ k) prog ok E)
    (hMF : MemFrame (RC oracle mod_ k) ok) :
    ∀ fuel lbl acc st c st' env h Q σ φ, sCodeO ok c = true → noUsizeUnitCode c = true →
      lowerCodeCFG rt fuel lbl [] acc st c = some st' → EnvLLO φ st env σ → EnvNoUsize st → EnvPtrs env h.nextAddr →
      HeapMemS φ h σ.mem → HInv h → σ.mem.nextAlloc + allocBudget c < 2 ^ 63 →
      st.localSigs = L → st.externSigs = E → OmniEval prog env J h c Q →
      ∃ more op ty v σ' h' φ', st'.blocks = st.blocks ++
          [{ label := lbl, phis := [], body := acc ++ more, term := .ret (some (rt, op)) }] ∧
        execInstrsBy (RC oracle mod_ k) σ more = .inr σ' ∧ Q v h' ∧
        VRel φ' ty v (evalTypedOperand σ' rt op) ∧ HeapMemS φ' h' σ'.mem ∧
        llvmTypeOfLNIR ty = rt ∧ st'.allJps = st.allJps := by
  intro fuel
  induction fuel with
  | zero => intro lbl acc st c st' env h Q σ φ _ _ hl; simp [lowerCodeCFG] at hl
  | succ n ih =>
    intro lbl acc st c st' env h Q σ φ hc hnc hl hE hN hP H hI hR hL hX hO
    cases c
    case ret x =>
      obtain ⟨op, ty, v, hb, hx, hQ, hv, ht, hj⟩ := ret_simO (R := RC oracle mod_ k) hl hE hO
      exact ⟨[], op, ty, v, σ, h, φ, hb, hx, hQ, hv, H, ht, hj⟩
    case letLit dst ty lit c =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [sCodeO] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLLO.bindConst (d := dst) (ty := .scalar s) (op := constWordOp s bv)
              (v := evalLit (.word s bv)) hE
              ⟨by simp [evalLit, ValLL, evalOperand, constWordOp, BitVec.ofNat_toNat],
                by simp [evalLit, ValNorm, clamp_idem]⟩ ⟨_, _, rfl⟩
            have hnc' : noUsizeUnitCode c = true := by simp only [noUsizeUnitCode, Bool.and_eq_true] at hnc; exact hnc.2
            have htyN : noUsizeUnitTy (.scalar s) = true := by
              simp only [noUsizeUnitCode, Bool.and_eq_true] at hnc; exact hnc.1
            exact ih lbl acc (st.bindVar _ _ _) c st' _ h Q σ φ hc hnc' hl hE' (hN.bind htyN)
              (hP.bind (fun c hc => by simp [evalLit] at hc)) H hI hR hL hX hk
        · simp [lowerCodeCFG, hty] at hl
      | _ => simp [sCodeO] at hc
    case letOp dst ty op args c =>
      simp only [sCodeO, Bool.and_eq_true] at hc
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨-, hb, hj, hls, hxs, hstep⟩ := oO_step hS hM k hc.1 hp
        have hN1 : EnvNoUsize st1 := lowerPrimOp_envNoUsize hN hc.1 hp (by simp only [noUsizeUnitCode, Bool.and_eq_true] at hnc; exact hnc.1)
        cases hO with
        | letOp hargs hprim hk =>
          obtain ⟨σ1, hx1, hE1, hm, -⟩ := hstep φ h env σ _ _ hE H hargs hprim
          obtain ⟨more, op', ty', v', σ', h', φ', hb', hx', hQ, hv, H', ht, hj'⟩ :=
            ih lbl (acc ++ ins) st1 c st' _ h Q σ1 φ hc.2 (by simp only [noUsizeUnitCode, Bool.and_eq_true] at hnc; exact hnc.2) hl hE1 hN1 (hP.bind (oO_ptrs hc.1 hI.1 (mapM_ptrs hP _ _ hargs) hprim))
              (by rw [hm]; exact H) hI (by rw [hm]; exact hR) (hls.trans hL) (hxs.trans hX) hk
          refine ⟨ins ++ more, op', ty', v', σ', h', φ', ?_, ?_, hQ, hv, H', ht, hj'.trans hj⟩
          · rw [hb', hb]; simp
          · rw [execInstrsBy_append, hx1]; exact hx'
    case rcDec src m c =>
      simp only [sCodeO] at hc
      cases hx : st.lookupVar? src with
      | none => simp [lowerCodeCFG, hx] at hl
      | some p =>
        obtain ⟨sty, sop⟩ := p
        cases hO with
        | rcDec hsv hd hk =>
          cases sty with
          | obj =>
            cases m with
            | zero =>
              simp [lowerCodeCFG, hx] at hl
              have := heapRcDec_noop hd (Or.inl rfl); subst this
              exact ih lbl acc st c st' env _ Q σ φ hc (by simpa [noUsizeUnitCode] using hnc) hl hE hN hP H hI hR
                hL hX hk
            | succ m =>
              cases he : emitRtCall st none .void "lean_native_rt_dec" [(.ptr 0, sop)] with
              | none => simp [lowerCodeCFG, hx, he] at hl
              | some q =>
                obtain ⟨i, st1⟩ := q
                simp [lowerCodeCFG, hx, he] at hl
                obtain ⟨σ1, hx1, H1, hI1, hE1, hP1, -, -⟩ :=
                  rcDec_env_inv hS.1 hS.2.1 hM k hE hP hx he H hI hsv hd
                obtain ⟨rfl, rfl⟩ := emitRtCall_dec he
                have hna := dec_nextAlloc hS.2.2.2.2.2.2.2.2 hM k sop .ccc _ σ σ1 hx1
                obtain ⟨more, op', ty', v', σ', h', φ', hb', hx', hQ, hv, H', ht, hj'⟩ :=
                  ih lbl _ _ c st' env _ Q σ1 φ hc (by simpa [noUsizeUnitCode] using hnc) hl hE1
                    (EnvNoUsize.needExtern st _ hN) hP1 H1 hI1
                    (by have hr : allocBudget (.rcDec src (m+1) c) = allocBudget c := rfl; rw [hr] at hR; omega)
                    (by unfold LowerState.needExtern; split <;> exact hL)
                    (by unfold LowerState.needExtern; split <;> exact hX) hk
                refine ⟨List.replicate (m + 1) (decCall sop .ccc) ++ more, op', ty', v', σ', h', φ', ?_, ?_, hQ, hv, H', ht,
                  hj'.trans (by unfold LowerState.needExtern; split <;> rfl)⟩
                · rw [hb']; simp [LowerState.needExtern]; split <;> rfl
                · rw [execInstrsBy_append, hx1]; exact hx'
          | scalar _ | unit =>
            simp [lowerCodeCFG, hx] at hl
            have : _ = h := heapRcDec_noop hd (Or.inr (fun a ha => by
              rw [ha] at hsv
              obtain ⟨v', h1, h2, -⟩ := hE src _ _ hx
              rw [hsv] at h1; cases h1; simp [VRel, ValLL] at h2))
            subst this
            exact ih lbl acc st c st' env _ Q σ φ hc (by simpa [noUsizeUnitCode] using hnc) hl hE hN hP H hI hR
              hL hX hk
    case call dst ty f args c =>
      simp only [sCodeO, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hok, hu⟩, hf⟩, hk⟩ := hc
      obtain ⟨argPairs, f', pTys, rTy, st1, hap, hsig, hpt, hrt, h1, h2, h3, h4, h5, h6, h7, -, hl'⟩ :=
        lower_call_inv hu hf hl
      have cont : ∀ vals Qmid, args.mapM env.lookup? = some vals → CallSem prog f vals h Qmid →
          (∀ v hMid, Qmid v hMid → OmniEval prog (env.bind dst v) J hMid c Q) →
          ∃ more op ty v σ' h' φ', st'.blocks = st.blocks ++
              [{ label := lbl, phis := [], body := acc ++ more, term := .ret (some (rt, op)) }] ∧
            execInstrsBy (RC oracle mod_ k) σ more = .inr σ' ∧ Q v h' ∧
            VRel φ' ty v (evalTypedOperand σ' rt op) ∧ HeapMemS φ' h' σ'.mem ∧
            llvmTypeOfLNIR ty = rt ∧ st'.allJps = st.allJps := by
        intro vals Qmid hargs hsem hk'
        have htyN : noUsizeUnitTy ty = true := by simp only [noUsizeUnitCode, Bool.and_eq_true] at hnc; exact hnc.1
        have hC' : ∃ L', CallSimONoUsize (RC oracle mod_ k) prog ok L' ∧ L'.find? (·.1 == f) = some (f', pTys, rTy) := by
          rcases hsig with hs | hs
          · rw [hL] at hs; exact ⟨L, HC.1, hs⟩
          · rw [hX] at hs; exact ⟨E, HC.2, hs⟩
        obtain ⟨L', HCx, hs⟩ := hC'
        obtain ⟨σ1, v, h', φ', hx1, hQm, H1, hI1, hE1, hP1, -, hN1⟩ :=
          call_env_stepN (dst := dst) (ty := ty) HCx hE hN hP H hI hok hs hap hpt hrt htyN h1 h6 h7 hargs hsem
        have hm := call_mem hMF hok hx1
        obtain ⟨more, op', ty', v', σ', h'', φ'', hb', hx', hQ, hv, H', ht, hj'⟩ :=
          ih lbl _ _ c st' _ h' Q σ1 φ' hk (by simp only [noUsizeUnitCode, Bool.and_eq_true] at hnc; exact hnc.2) hl' hE1 hN1 hP1 H1 hI1 (by rw [hm]; exact hR)
            (h4.trans hL) (h5.trans hX) (hk' v h' hQm)
        refine ⟨[.call (some (varReg dst st.nextTmp)) (llvmTypeOfLNIR ty) f argPairs] ++ more, op', ty', v', σ', h'', φ'', ?_, ?_, hQ, hv, H', ht, ?_⟩
        · rw [hb']; simp [LowerState.bindVar, h2]
        · rw [execInstrsBy_append, hx1]; exact hx'
        · rw [hj']; simp [LowerState.bindVar, h3]
      cases hO with
      | callInternal a b c d e => exact cont _ _ a (Or.inl ⟨_, _, b, c, d⟩) e
      | callExtern a b c e => exact cont _ _ a (Or.inr ⟨b, c⟩) e
    case alloc dst tag objs scs c =>
      simp only [sCodeO, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases he : emitCtorInitSeq { st with nextTmp := st.nextTmp + 1 } none (varReg dst st.nextTmp) tag objs scs with
      | none => simp [lowerCodeCFG, LowerState.freshVarReg, he] at hl
      | some q =>
        obtain ⟨ins, st1⟩ := q
        simp [lowerCodeCFG, LowerState.freshVarReg, he] at hl
        cases hO with
        | alloc hov hsv hal hk =>
          have hsv' : scs.mapM (scPair env) = some _ := hsv
          have hlen := (mapM_opt_spec _ _ _ hsv').1
          have hsb := scBytes_le ‹List (ScalarTy × BitVec 64)›
          simp only [allocBudget] at hR
          obtain ⟨σ1, φ', hx1, H1, -, hE1, -, -, -⟩ :=
            alloc_env_step hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 hM k hE hP he H hI.1 hov hsv'
              (by omega) (by omega) hal
          obtain ⟨more, op', ty', v', σ', hb', hx', hQ, hv, H', ht, hj'⟩ :=
            pure_sim rt hS hM k prog J _ _ _ _ c st' _ _ Q σ1 φ' hc.2 hl hE1 H1 hk
          have hsv := emitCtorInitSeq_st he
          refine ⟨ins ++ more, op', ty', v', σ', _, φ', ?_, ?_, hQ, hv, H', ht, ?_⟩
          · rw [hb']; simp [LowerState.bindVar, hsv.2.2.2.1]
          · rw [execInstrsBy_append, hx1]; exact hx'
          · rw [hj']; simp [LowerState.bindVar, hsv.2.2.2.2.1]
    all_goals simp [sCodeO] at hc



/-- **A declaration whose body is in the call-admitting straight-line object fragment with
    `noUsizeUnitTy` types.** -/
theorem obj_decl_simN {localSigs ext fuel d fn exts vals args env prog h Q} {oracle : Oracle}
    (hS : ObjShims oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_) (k : Nat) (ok : String → Bool)
    (HC : CallSimONoUsize (RC oracle mod_ k) prog ok localSigs ∧
      CallSimONoUsize (RC oracle mod_ k) prog ok ext)
    (hMF : MemFrame (RC oracle mod_ k) ok) (φ : AddrMap) (mem : ByteMem)
    (globals : List (GlobalSym × BitVec 64))
    (hsc : sCodeO ok d.body = true) (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts))
    (hnu : noUsizeUnitDecl d = true)
    (hA : TysO φ (d.params.map (·.ty)) vals args) (hV : ValsBelow vals h.nextAddr)
    (H : HeapMemS φ h mem) (hI : HInv h) (hR : mem.nextAlloc + allocBudget d.body < 2 ^ 63)
    (hb : bindParamList d.params vals [] = some env) (hO : OmniEval prog env [] h d.body Q) :
    ∃ entry σ lv mem' v ty h' φ', fn.blocks = List.cons entry [] ∧
      bindArgs { mem := mem, globals := globals } fn.params args = some σ ∧
      (∀ j, execBlockBy (RC oracle mod_ k) fn (j + 1) σ entry = .returned (some lv) mem') ∧ Q v h' ∧
      VRel φ' ty v lv ∧ HeapMemS φ' h' mem' ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  simp only [noUsizeUnitDecl, Bool.and_eq_true] at hnu
  obtain ⟨⟨hpp, hretN⟩, hcn⟩ := hnu
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at hl
  split at hl
  · simp at hl
  · have hE0 : EnvLLO φ ({ localSigs := localSigs, externSigs := ext } : LowerState) []
        { mem := mem, globals := globals } := by
      intro x ty op hx; simp [LowerState.lookupVar?] at hx
    have hP0 : EnvPtrs [] h.nextAddr := by intro x c hx; simp [VarEnv.lookup?] at hx
    obtain ⟨ps', σ, h1, h2, h3, hP, h4, h5, h6⟩ := paramLoopO_inv φ h.nextAddr d.params vals args
      ({ localSigs := localSigs, externSigs := ext } : LowerState) [] [] env _ hA hV hE0 hP0 hb
    have hN0 : EnvNoUsize ({ localSigs := localSigs, externSigs := ext } : LowerState) := by
      intro x ty op hx; simp [LowerState.lookupVar?] at hx
    have hNp : EnvNoUsize (d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, [])).1 :=
      hN0.paramFold d.params _ (List.all_eq_true.mp hpp)
    have hfold : List.foldl (fun (b : LowerState × List LLVMParam) (a : Param) =>
        ((b.fst.freshVarReg a.id).snd.bindVar a.id a.ty (Operand.reg (b.fst.freshVarReg a.id).fst),
          b.snd ++ [({ name := (b.fst.freshVarReg a.id).fst, ty := llvmTypeOfLNIR a.ty } : LLVMParam)]))
        (({ localSigs := localSigs, externSigs := ext } : LowerState), ([] : List LLVMParam)) d.params =
        d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, []) := rfl
    rw [hfold] at hl
    simp only [pure, bind, Option.bind] at hl
    split at hl
    · simp at hl
    · rename_i st1 hst1
      obtain ⟨more, op, ty, v, σ', h', φ', hbl, hx, hQ, hv, H', ht, hj⟩ :=
        obj_simN _ hS hM k prog [] ok localSigs ext HC hMF fuel "entry" [] _ d.body st1 env h Q σ φ hsc hcn
          hst1 h3 hNp hP (by rw [h6]; exact H) hI (by rw [h6]; exact hR)
          (paramFold_sigs d.params _).1 (paramFold_sigs d.params _).2 hO
      have hj0 : st1.allJps = [] := by rw [hj, h5]
      cases fuel with
      | zero => simp [lowerCodeCFG] at hst1
      | succ f =>
        dsimp only at hl
        simp only [drain_nil _ _ _ _ hj0, attach_nil _ hj0, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        rw [h4] at hbl
        refine ⟨{ label := "entry", phis := [], body := more, term := .ret (some (llvmTypeOfLNIR d.retTy, op)) },
          σ, evalTypedOperand σ' (llvmTypeOfLNIR d.retTy) op, σ'.mem, v, ty, h', φ', by simp [hbl], by simpa [h1] using h2, ?_, hQ, ?_, H', ht⟩
        · intro j; simp [execBlockBy, evalPhis, commitPhis, hx]
        · exact hv


end LeanNative.Proofs.Continuity

/-! ### 1.2 Block runner ↔ `execBlockBy` under `runCallWith` over any module with globals `[]` -/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Proofs.Lowering
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename

/-- `execBlockBy` with `runCallWith m` on a one-block function returns the block's outcome; the
    memory after a `.returned` is the block's final memory. -/
theorem runCallWith_returned_of_blocks {m : LLVMModule} {oracle : Oracle} {k : Nat}
    {fn : LLVMFn} {σ : ExecState} {dst : Option RegName} {cc : CallingConv} {rt : LLVMType}
    {sym : GlobalSym} {lvs : List LLVMVal} {entry : LLVMBlock} {σc : ExecState} {lv : LLVMVal} {mem' : ByteMem}
    (hfind : m.fns.find? (fun f => f.name == sym) = some fn) (hcc : (fn.cc == cc) = true)
    (hnotTrap : sym ≠ "llvm.trap") (hintr : intrinsicResult sym lvs = none)
    (hbl : fn.blocks = [entry]) (hbind : bindArgs { mem := σ.mem, globals := σ.globals } fn.params lvs = some σc)
    (hret : ∀ j, execBlockBy (fun s d c r g a => runCallWith m k s d c r g a oracle) fn (j + 1) σc entry =
      .returned (some lv) mem') :
    runCallWith m (k + 1) σ dst cc rt sym lvs oracle =
      (match dst with
        | none => .inr { σ with mem := mem' }
        | some d => .inr (bindReg { σ with mem := mem' } d lv)) := by
  have ht : (sym == "llvm.trap") = false := beq_false_of_ne hnotTrap
  have hcc' : (fn.cc != cc) = false := by
    cases h : (fn.cc == cc) with
    | true => simp [bne, h]
    | false => rw [h] at hcc; cases hcc
  simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hintr, hfind, hcc', hbl, hbind, hret]
  cases dst <;> rfl

theorem CallSim_mono_ok {R prog tp ok ok' L} (hok : ∀ f, ok' f = true → ok f = true)
    (h : CallSim R prog tp ok L) : CallSim R prog tp ok' L :=
  fun σ r ty f f' pTys rTy tys vals hh Qmid lvs ho =>
    h σ r ty f f' pTys rTy tys vals hh Qmid lvs (hok f ho)

theorem CallSim_of_runCall_congr {R1 R2 : RunCall} {prog tp ok L}
    (hEq : ∀ σ d c t f a, ok f = true → R1 σ d c t f a = R2 σ d c t f a)
    (h : CallSim R1 prog tp ok L) : CallSim R2 prog tp ok L := by
  intro σ r ty f f' pTys rTy tys vals hh Qmid lvs hok hfind hpt hrt hT hty htl hsem
  obtain ⟨lv, mem', v, hR, hQ, hvl, hvn⟩ :=
    h σ r ty f f' pTys rTy tys vals hh Qmid lvs hok hfind hpt hrt hT hty htl hsem
  rw [hEq σ (some r) .ccc _ f lvs hok] at hR
  exact ⟨lv, mem', v, hR, hQ, hvl, hvn⟩

theorem runCallWith_agree {m1 m2 : LLVMModule} {oracle : Oracle}
    (hfind : ∀ f, m1.fns.find? (·.name == f) = m2.fns.find? (·.name == f)) :
    ∀ (j : Nat) (σ : ExecState) (d : Option RegName) (c : CallingConv) (t : LLVMType)
      (f : GlobalSym) (a : List LLVMVal),
      runCallWith m1 j σ d c t f a oracle = runCallWith m2 j σ d c t f a oracle := by
  intro j
  induction j with
  | zero => intro σ d c t f a; simp only [runCallWith]
  | succ j ih =>
    intro σ d c t f a
    by_cases ht : (f == "llvm.trap") = true
    · simp only [runCallWith, ht, ↓reduceIte]
    · cases hi : intrinsicResult f a with
      | some v => simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi]
      | none =>
        simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi, hfind f]
        cases hfn : m2.fns.find? (·.name == f) with
        | none => rfl
        | some fn =>
          by_cases hcc : (fn.cc != c) = true
          · simp only [hcc, ↓reduceIte]
          · have hcc' : (fn.cc != c) = false := by
              cases h2 : (fn.cc != c)
              · rfl
              · exact absurd h2 hcc
            simp only [hcc', Bool.false_eq_true, ↓reduceIte]
            cases hbl : fn.blocks with
            | nil => rfl
            | cons entry rest =>
              cases hbind : bindArgs { mem := σ.mem, globals := σ.globals } fn.params a with
              | none => rfl
              | some σc =>
                have hEq := LeanNative.Proofs.Continuity.execBlockBy_congr_on (P := fun _ => true)
                  (hR := fun st dst cc rty sym avs _ => ih st dst cc rty sym avs)
                  (fn := fn) (by
                    simp only [LeanNative.Proofs.Continuity.FnCallsIn,
                      LeanNative.Proofs.Continuity.BlockCallsIn,
                      List.all_eq_true]
                    intro b _ ins _
                    cases ins <;> rfl)
                  (j + 1) σc entry (by rw [hbl]; exact List.mem_cons_self)
                simp only [hEq]

/-- `runCallWith` does not consult the oracle on `P`-closed symbols, regardless of the oracle's
    value elsewhere. -/
theorem runCallWith_congr_oracle_on {P : String → Bool} {m1 m2 : LLVMModule}
    (hAgree : ∀ sym, P sym = true →
      ∃ fn, m1.fns.find? (·.name == sym) = some fn ∧ m2.fns.find? (·.name == sym) = some fn ∧
        LeanNative.Proofs.Continuity.FnCallsIn P fn = true)
    (oracle1 oracle2 : GlobalSym → List LLVMVal → ByteMem → Option ExtResult) :
    ∀ (fuel : Nat) (st : ExecState) (dst : Option RegName) (cc : CallingConv)
      (rty : LLVMType) (sym : GlobalSym) (avs : List LLVMVal),
      P sym = true →
      runCallWith m1 fuel st dst cc rty sym avs oracle1 =
      runCallWith m2 fuel st dst cc rty sym avs oracle2
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, st, dst, cc, rty, sym, avs, hP => by
    obtain ⟨fn, hF1, hF2, hFn⟩ := hAgree sym hP
    by_cases ht : sym == "llvm.trap"
    · simp only [runCallWith, ht, ↓reduceIte]
    · cases hi : intrinsicResult sym avs with
      | some v => simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi]
      | none =>
        simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi, hF1, hF2]
        split
        · rfl
        · cases hblks : fn.blocks with
          | nil => rfl
          | cons entry rest =>
            dsimp only
            cases bindArgs { mem := st.mem, globals := st.globals } fn.params avs with
            | none => rfl
            | some calleeSt =>
              have hEntryMem : entry ∈ fn.blocks := by
                rw [hblks]
                exact List.mem_cons_self ..
              have hExec := LeanNative.Proofs.Continuity.execBlockBy_congr_on
                (P := P)
                (R1 := fun s d c r g a => runCallWith m1 k s d c r g a oracle1)
                (R2 := fun s d c r g a => runCallWith m2 k s d c r g a oracle2)
                (fun s d c r g a hg => runCallWith_congr_oracle_on hAgree oracle1 oracle2 k s d c r g a hg)
                hFn (k + 1) calleeSt entry hEntryMem
              simp only [hExec]

/-- The equality-agreement form of `runCallWith_congr_oracle_on`: when `P`-symbols resolve to the
    same function in `m1` and `m2` and that function's calls stay in `P`, execution does not
    consult the oracle on `P`-symbols and agrees under the same oracle. -/
theorem runCallWith_congr_oracle_eq {P : String → Bool} {m1 m2 : LLVMModule}
    (hAgree : ∀ sym, P sym = true →
      m1.fns.find? (·.name == sym) = m2.fns.find? (·.name == sym) ∧
      ∀ fn, m2.fns.find? (·.name == sym) = some fn → LeanNative.Proofs.Continuity.FnCallsIn P fn = true)
    (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult) :
    ∀ (fuel : Nat) (st : ExecState) (dst : Option RegName) (cc : CallingConv)
      (rty : LLVMType) (sym : GlobalSym) (avs : List LLVMVal),
      P sym = true →
      runCallWith m1 fuel st dst cc rty sym avs oracle =
      runCallWith m2 fuel st dst cc rty sym avs oracle
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, st, dst, cc, rty, sym, avs, hP => by
    obtain ⟨hF, hClosed⟩ := hAgree sym hP
    by_cases ht : sym == "llvm.trap"
    · simp only [runCallWith, ht, ↓reduceIte]
    · cases hi : intrinsicResult sym avs with
      | some v => simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi]
      | none =>
        simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi, hF]
        cases hf : m2.fns.find? (·.name == sym) with
        | none => rfl
        | some fn =>
          dsimp only
          split
          · rfl
          · cases hblks : fn.blocks with
            | nil => rfl
            | cons entry rest =>
              dsimp only
              cases bindArgs { mem := st.mem, globals := st.globals } fn.params avs with
              | none => rfl
              | some calleeSt =>
                have hEntryMem : entry ∈ fn.blocks := by
                  rw [hblks]
                  exact List.mem_cons_self ..
                have hExec := LeanNative.Proofs.Continuity.execBlockBy_congr_on
                  (P := P)
                  (R1 := fun s d c r g a => runCallWith m1 k s d c r g a oracle)
                  (R2 := fun s d c r g a => runCallWith m2 k s d c r g a oracle)
                  (fun s d c r g a hg => runCallWith_congr_oracle_eq hAgree oracle k s d c r g a hg)
                  (hClosed fn hf) (k + 1) calleeSt entry hEntryMem
                simp only [hExec]

theorem fnCallsIn_of_memFreeFn {cl : String → Bool} {fn : LLVMFn} (h : memFreeFn cl fn = true) :
    LeanNative.Proofs.Continuity.FnCallsIn cl fn = true := by
  simp only [memFreeFn, List.all_eq_true] at h
  show LeanNative.Proofs.Continuity.FnCallsIn cl fn = true
  simp only [LeanNative.Proofs.Continuity.FnCallsIn, List.all_eq_true]
  intro b hb
  show LeanNative.Proofs.Continuity.BlockCallsIn cl b = true
  simp only [LeanNative.Proofs.Continuity.BlockCallsIn, List.all_eq_true]
  intro ins hi
  have hm := h b hb ins hi
  cases ins <;> simp_all [memFreeI, LeanNative.Proofs.Continuity.InstrCallsIn]

theorem find?_filter_of {α : Type _} {p q : α → Bool} (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | x :: l => by
    by_cases hp : p x = true
    · simp only [List.find?, hp, hpq x hp, List.filter_cons, ite_true]
    · cases hq : q x <;> simp_all [List.find?, find?_filter_of hpq l]

theorem sigsOf_scSubMod_find {m : Module} {T : List String} {f : String} (hf : T.contains f = true) :
    (sigsOf (LeanNative.Proofs.Continuity.scSubMod m T)).find? (·.1 == f) = (sigsOf m).find? (·.1 == f) := by
  have hlist : sigsOf (LeanNative.Proofs.Continuity.scSubMod m T) = (sigsOf m).filter (fun x => T.contains x.1) := by
    simp only [sigsOf, LeanNative.Proofs.Continuity.scSubMod]
    rw [List.filter_map]
    rfl
  rw [hlist]
  refine find?_filter_of (p := fun x : String × List LNIRType × LNIRType => x.1 == f)
    (q := fun x => T.contains x.1) (fun x hx => ?_) (sigsOf m)
  rw [beq_iff_eq] at hx
  subst hx
  exact hf

theorem scSubMod_decls_find {m : Module} {T : List String} {f : String} (hf : T.contains f = true) :
    (LeanNative.Proofs.Continuity.scSubMod m T).decls.find? (·.name == f) = m.decls.find? (·.name == f) :=
  find?_filter_of (fun x hx => by rw [beq_iff_eq] at hx; subst hx; exact hf) m.decls

theorem callMem_restrict {ext : ExtOracle} {m : Module} {T : List String} {f : String}
    (hcl : closedBJ T m = true) (hf : T.contains f = true)
    {vals : List Val} {h : Heap} {Qmid : Val → Heap → Prop}
    (hcs : CallSem (progOf ext m) f vals h Qmid) :
    CallSem (progOf ext (LeanNative.Proofs.Continuity.scSubMod m T)) f vals h Qmid := by
  rcases hcs with ⟨d, env, hd, hb, hO⟩ | ⟨hd, hO⟩
  · left
    have hdS : (LeanNative.Proofs.Continuity.scSubMod m T).decls.find? (·.name == f) = some d := by
      rw [scSubMod_decls_find hf]; exact hd
    have hrc : rcodeJ (T.contains ·) d.body = true := by
      have hf' : f ∈ T := by simpa using hf
      have h1 := List.all_eq_true.mp hcl f hf'
      simp only [progOf] at hd
      rw [hd] at h1
      exact h1
    have hO' : OmniEval (progOf ext (LeanNative.Proofs.Continuity.scSubMod m T)) env [] h d.body Qmid := by
      have heq : progOf ext (subOf m T) = progOf ext (LeanNative.Proofs.Continuity.scSubMod m T) := by
        simp only [progOf, subOf, LeanNative.Proofs.Continuity.scSubMod]
      rw [← heq]
      exact omni_restrictJ hcl hO hrc rfl
    exact ⟨d, env, hdS, hb, hO'⟩
  · right
    refine ⟨?_, hO⟩
    simp only [progOf] at hd ⊢
    rw [scSubMod_decls_find hf]
    exact hd


/-- `FnCallsIn` is closed under pointwise agreement on the call predicate. -/
theorem FnCallsIn.congr {P Q : String → Bool} {fn : LLVMFn}
    (hfn : LeanNative.Proofs.Continuity.FnCallsIn P fn = true)
    (hPQ : ∀ g, P g = true → Q g = true) : LeanNative.Proofs.Continuity.FnCallsIn Q fn = true := by
  unfold LeanNative.Proofs.Continuity.FnCallsIn at hfn ⊢
  simp only [List.all_eq_true] at hfn ⊢
  intro b hb
  unfold LeanNative.Proofs.Continuity.BlockCallsIn at hfn ⊢
  simp only [List.all_eq_true] at hfn ⊢
  intro ins hi
  have h := hfn b hb ins hi
  cases ins <;> simp_all [LeanNative.Proofs.Continuity.InstrCallsIn]


/-! ### 1.3 Interprocedural call simulation over the full lowered module -/

/-- Every allocation-free straight-line tail `pCodeO` is `rcodeJ` as well. -/
theorem pCodeO_rcodeJ {P : String → Bool} :
    ∀ {c : Code}, pCodeO c = true → LeanNative.Proofs.Lowering.LowerSim.rcodeJ P c = true
  | .ret _, _ => rfl
  | .letLit _ _ (.word _ _) k, h => by
    simp only [pCodeO] at h
    exact pCodeO_rcodeJ (P := P) (c := k) h
  | .letOp _ _ _ _ k, h => by
    simp only [pCodeO, Bool.and_eq_true] at h
    exact pCodeO_rcodeJ (P := P) (c := k) h.2
  | .letLit _ _ (.imm _) _, h => by simp [pCodeO] at h
  | .letLit _ _ .unit _, h => by simp [pCodeO] at h
  | .rcDec .., h | .call .., h | .alloc .., h | .reuse .., h | .rcInc .., h | .cases .., h
  | .jp .., h | .jmp .., h | .guard .., h | .unreachable, h => by
    simp [pCodeO] at h

/-- Scalar code check `sCodeO` bodies are `rcodeJ` for any predicate containing their callees. -/
theorem sCodeO_rcodeJ {P : String → Bool} {ok : String → Bool} (hok : ∀ f, ok f = true → P f = true) :
    ∀ {c : Code}, sCodeO ok c = true → LeanNative.Proofs.Lowering.LowerSim.rcodeJ P c = true
  | .ret _, _ => rfl
  | .letLit _ _ (.word _ _) k, h => sCodeO_rcodeJ hok (c := k) h
  | .letOp _ _ _ _ k, h => by
    simp only [sCodeO, Bool.and_eq_true] at h
    exact sCodeO_rcodeJ hok (c := k) h.2
  | .rcDec _ _ k, h => sCodeO_rcodeJ hok (c := k) h
  | .call _ _ f _ k, h => by
    simp only [sCodeO, Bool.and_eq_true] at h
    simp only [LeanNative.Proofs.Lowering.LowerSim.rcodeJ, Bool.and_eq_true]
    exact ⟨hok f h.1.1.1, sCodeO_rcodeJ hok (c := k) h.2⟩
  | .alloc _ _ _ _ k, h => by
    simp only [sCodeO, Bool.and_eq_true] at h
    simp only [LeanNative.Proofs.Lowering.LowerSim.rcodeJ]
    exact pCodeO_rcodeJ h.2
  | .letLit _ _ (.imm _) _, h => by simp [sCodeO] at h
  | .letLit _ _ .unit _, h => by simp [sCodeO] at h
  | .reuse .., h | .rcInc .., h | .cases .., h | .jp .., h | .jmp .., h | .guard .., h | .unreachable, h => by
    simp [sCodeO] at h

end LeanNative.Proofs.Lowering.ObjRel


namespace LeanNative.Proofs.Continuity

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Transform LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel
open LeanNative.Proofs.Lowering
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ValNorm

/-! ## 3. Interprocedural object simulation with scalar callees in the scalar sub-module -/

/-- Assembling a module to LLVM exposes every declaration through `lowerDeclToFn`. -/
theorem assemble_inv_arch' {m : Module} {arch : TargetArch} {ll : LLVMModule}
    (h : assembleModule m arch = some ll) :
    ll.globals = [] ∧ hasNoDupStr (m.decls.map (·.name)) = true ∧
    (∀ fn ∈ ll.fns, ∃ d ∈ m.decls, ∃ e, lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some (fn, e)) ∧
    ∀ d ∈ m.decls, ∃ x, lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some x ∧ x.1 ∈ ll.fns := by
  simp only [assembleModule] at h
  split at h
  · simp at h
  · rename_i hnd
    simp only [bind, Option.bind] at h
    split at h
    · simp at h
    · rename_i res hres
      dsimp only at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨-, h1, h2⟩ := loop_mem _ _ m.decls _ res hres
        refine ⟨rfl, by simpa using hnd, fun fn hf => ?_, h2⟩
        rcases h1 fn hf with h3 | h3
        · simp at h3
        · exact h3

/-- The declaration-lowering relation for `lowerModuleChecked` at an arbitrary architecture. -/
theorem fn_of_declC_arch {m : Module} {ll : LLVMModule} {d : Decl} {arch : TargetArch}
    (hl : lowerModuleChecked m arch = some ll) (hd : d ∈ m.decls) :
    ∃ fn e, ll.fns.find? (·.name == d.name) = some fn ∧
      lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some (fn, e) := by
  simp only [lowerModuleChecked, Option.bind] at hl
  cases ha : assembleModule m arch with
  | none => simp [ha] at hl
  | some l0 =>
    simp only [ha] at hl
    rw [verify_eq hl]
    obtain ⟨-, hnds, hsrc, hall⟩ := assemble_inv_arch' ha
    obtain ⟨⟨fn, e⟩, hx, hmem⟩ := hall d hd
    cases hf : l0.fns.find? (·.name == d.name) with
    | none =>
      have := List.find?_eq_none.1 hf fn hmem
      simp [lowerDeclToFn_name hx] at this
    | some fn' =>
      have hm' := List.mem_of_find?_eq_some hf
      have hn' : fn'.name = d.name := by simpa using List.find?_some hf
      obtain ⟨d', hd', e', hle'⟩ := hsrc fn' hm'
      have : d' = d := eq_of_name _ hnds d' hd' d hd (by rw [← lowerDeclToFn_name hle', hn'])
      subst this
      exact ⟨fn', e', rfl, hle'⟩

/-- Every declaration in `scSubMod m0 scNames` comes from `m0` and its name is in `scNames`. -/
theorem mem_scSubMod_decls {m0 : Module} {scNames : List String} {d : Decl}
    (hd : d ∈ (scSubMod m0 scNames).decls) : d ∈ m0.decls ∧ scNames.contains d.name = true :=
  List.mem_filter.1 hd

/-- A `find?` hit in `scSubMod m0 scNames` forces `scNames.contains f = true` and a `find?` hit in
    `m0.decls`. -/
theorem scSubMod_find_props {m0 : Module} {scNames : List String} {f : String}
    (hok : (scSubMod m0 scNames).decls.find? (·.name == f) ≠ none) :
    scNames.contains f = true ∧ m0.decls.find? (·.name == f) ≠ none := by
  cases hf : (scSubMod m0 scNames).decls.find? (·.name == f) with
  | none => exact absurd hf hok
  | some d =>
    have hdn : d.name = f := by simpa using List.find?_some hf
    have hd := List.mem_of_find?_eq_some hf
    obtain ⟨hd0, hc⟩ := mem_scSubMod_decls hd
    refine ⟨hdn ▸ hc, ?_⟩
    cases hx : m0.decls.find? (·.name == f) with
    | none =>
      rw [List.find?_eq_none] at hx
      exact absurd (hx d hd0 (by simp [hdn])) (by simp)
    | some d' => simp

/-- A `find?` hit in `m.decls` gives an `m.decls` member with that name. -/
theorem find_decl_mem {m : Module} {f : String} (hf : m.decls.find? (·.name == f) ≠ none) :
    ∃ d ∈ m.decls, d.name = f := by
  cases h : m.decls.find? (·.name == f) with
  | none => exact absurd h hf
  | some d => exact ⟨d, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- `memFreeFn` is monotone in the call predicate. -/
theorem memFreeFn_mono {cl cl' : String → Bool} {fn : LLVMFn}
    (h : memFreeFn cl fn = true) (hle : ∀ f, cl f = true → cl' f = true) :
    memFreeFn cl' fn = true := by
  simp only [memFreeFn, List.all_eq_true] at h ⊢
  intro b hb ins hi
  have hm := h b hb ins hi
  cases ins <;> simp_all [memFreeI]

/-- `CallSem` is invariant under equal program environments. -/
theorem CallSem_congr {prog prog' : ProgEnv} (h : prog = prog') {f vals hh Qmid}
    (hcs : CallSem prog f vals hh Qmid) : CallSem prog' f vals hh Qmid := by
  subst h; exact hcs

/-- Every `ok` callee of `m` accepted by `callModJOK` lies within `topoJ m`. -/
theorem callModJOK_callee_idxOf {m : Module} (h : callModJOK m = true) {f : String}
    (hf : m.decls.find? (·.name == f) ≠ none) :
    (topoJ m).idxOf f < (topoJ m).length := by
  obtain ⟨d, hd, hdn⟩ := find_decl_mem hf
  have h' := h
  simp only [callModJOK, Bool.and_eq_true, List.all_eq_true] at h'
  have h1 := h'.2 d hd
  have h1a := h1.1.2
  have hidx : (topoJ m).idxOf d.name < (topoJ m).length := of_decide_eq_true h1a
  rw [hdn] at hidx
  exact hidx

/-- `CallSimONoUsize` for the scalar sub-module `mSc` under the run-call of the full lowered
    module `ll`. `ok f` means `f` is a declaration of `mSc = scSubMod m0 scNames`. -/
theorem callSimONoUsize_sub {ext : ExtOracle} {m0 : Module} {scNames : List String}
    (hcl : closedBJ scNames m0 = true) (hcall : callModJOK (scSubMod m0 scNames) = true)
    (hno : modTysNoUsize (scSubMod m0 scNames) = true)
    {ll llSc : LLVMModule} (hlFrag : lowerModuleFrag (scSubMod m0 scNames) = some llSc)
    (hfn : ∀ f, decide ((scSubMod m0 scNames).decls.find? (·.name == f) ≠ none) = true →
      ll.fns.find? (·.name == f) = llSc.fns.find? (·.name == f))
    (hMF : ∀ f, decide ((scSubMod m0 scNames).decls.find? (·.name == f) ≠ none) = true →
      ∃ fn, ll.fns.find? (·.name == f) = some fn ∧
      memFreeFn (fun g => decide ((scSubMod m0 scNames).decls.find? (·.name == g) ≠ none)) fn = true)
    {oracle : Oracle} (k : Nat)
    (hk : 4097 * (topoJ (scSubMod m0 scNames)).length ≤ k) :
    CallSimONoUsize (RC oracle ll k) (progOf ext m0)
      (fun f => decide ((scSubMod m0 scNames).decls.find? (·.name == f) ≠ none))
      (sigsOf m0) := by
  let mSc := scSubMod m0 scNames
  let ok : String → Bool := fun f => decide (mSc.decls.find? (·.name == f) ≠ none)
  have hokImp : ∀ f, ok f = true → scNames.contains f = true :=
    fun f hf => (scSubMod_find_props (scNames := scNames) (f := f) (of_decide_eq_true hf)).1
  have hokMem : ∀ f, ok f = true → ∃ d ∈ mSc.decls, d.name = f :=
    fun f hf => find_decl_mem (of_decide_eq_true hf)
  have hk' : 4097 * (topoJ mSc).length ≤ k := hk
  have hcall' : callModJOK mSc = true := hcall
  have hno' : modTysNoUsize mSc = true := hno
  have HCfrag : CallSim (runCallWith llSc (k + 1)) (progOf ext mSc)
      (fun t => decide (t ∈ modTysJ mSc))
      (fun f => decide ((topoJ mSc).idxOf f < (topoJ mSc).length))
      (sigsOf mSc) :=
    callsimJ_ind ext hcall' hlFrag (topoJ mSc).length (k + 1) (by omega)
  have hokIdx : ∀ f, ok f = true → decide ((topoJ mSc).idxOf f < (topoJ mSc).length) = true := by
    intro f hf
    obtain ⟨d, hd, hdn⟩ := hokMem f hf
    have hidx := callModJOK_callee_idxOf hcall' (f := f) (of_decide_eq_true hf)
    exact decide_eq_true hidx
  have HC1 : CallSim (runCallWith llSc (k + 1)) (progOf ext mSc)
      (fun t => decide (t ∈ modTysJ mSc)) ok (sigsOf mSc) :=
    CallSim_mono_ok hokIdx HCfrag
  have hOrAgree : ∀ (j : Nat) (σ : ExecState) (d : Option RegName)
      (c : CallingConv) (t : LLVMType) (f : GlobalSym) (a : List LLVMVal),
      ok f = true →
      runCallWith llSc j σ d c t f a oracle = runCallWith llSc j σ d c t f a extOracle := by
    intro j σ d c t f a hf
    exact runCallWith_congr_oracle_on (P := ok) (m1 := llSc) (m2 := llSc)
      (by
        intro g hg
        obtain ⟨fn2, h2, hfree⟩ := hMF g hg
        have hfind : llSc.fns.find? (·.name == g) = some fn2 := by
          rw [← hfn g hg]; exact h2
        exact ⟨fn2, hfind, hfind, fnCallsIn_of_memFreeFn hfree⟩) oracle extOracle j σ d c t f a hf
  have hModAgree : ∀ (j : Nat) (σ : ExecState) (d : Option RegName) (c : CallingConv)
      (t : LLVMType) (f : GlobalSym) (a : List LLVMVal), ok f = true →
      runCallWith llSc j σ d c t f a oracle = runCallWith ll j σ d c t f a oracle :=
    runCallWith_congr_oracle_eq (P := ok) (m1 := llSc) (m2 := ll) (oracle := oracle)
      (by
        intro g hg
        have hfg := hfn g hg
        refine ⟨hfg.symm, ?_⟩
        intro fn hf
        obtain ⟨fn2, h2, hfree⟩ := hMF g hg
        rw [h2] at hf
        cases hf
        exact fnCallsIn_of_memFreeFn hfree)
  have hAgreeFn : ∀ (j : Nat) (σ : ExecState) (d : Option RegName) (c : CallingConv)
      (t : LLVMType) (f : GlobalSym) (a : List LLVMVal), ok f = true →
      runCallWith llSc j σ d c t f a extOracle = runCallWith ll j σ d c t f a oracle := by
    intro j σ d c t f a hf
    rw [← hOrAgree j σ d c t f a hf]
    exact hModAgree j σ d c t f a hf
  have HC2 : CallSim (RC oracle ll k) (progOf ext mSc)
      (fun t => decide (t ∈ modTysJ mSc)) ok (sigsOf mSc) := by
    intro σ r ty f f' pTys rTy tys vals hh Qmid lvs ho hfind hpt hrt hT hty htl hsem
    obtain ⟨lv, mem', v, hR, hQ, hvl, hvn⟩ :=
      HC1 σ r ty f f' pTys rTy tys vals hh Qmid lvs ho hfind hpt hrt hT hty htl hsem
    refine ⟨lv, mem', v, ?_, hQ, hvl, hvn⟩
    dsimp only at hR ⊢
    rw [hAgreeFn (k + 1) σ (some r) .ccc (llvmTypeOfLNIR ty) f lvs ho] at hR
    exact hR
  have HC3 : CallSim (RC oracle ll k) (progOf ext m0)
      (fun t => decide (t ∈ modTysJ mSc)) ok (sigsOf mSc) := by
    intro σ r ty f f' pTys rTy tys vals hh Qmid lvs ho hfind hpt hrt hT hty htl hsem
    obtain ⟨lv, mem', v, hR, hQ, hvl, hvn⟩ :=
      HC2 σ r ty f f' pTys rTy tys vals hh Qmid lvs ho hfind hpt hrt hT hty htl
        (callMem_restrict (T := scNames) hcl (hokImp f ho) hsem)
    exact ⟨lv, mem', v, hR, hQ, hvl, hvn⟩
  have HC4 : CallSim (RC oracle ll k) (progOf ext m0)
      (fun t => decide (t ∈ modTysJ mSc)) ok (sigsOf m0) := by
    intro σ r ty f f' pTys rTy tys vals hh Qmid lvs ho hfind hpt hrt hT hty htl hsem
    have hfindS : (sigsOf mSc).find? (·.1 == f) = some (f', pTys, rTy) := by
      rw [sigsOf_scSubMod_find (hokImp f ho)]
      exact hfind
    exact HC3 σ r ty f f' pTys rTy tys vals hh Qmid lvs ho hfindS hpt hrt hT hty htl hsem
  have HC5 : CallSim (RC oracle ll k) (progOf ext m0)
      (fun t => decide (t ∈ modTysJ mSc)) ok (sigsOf m0) := HC4
  have hsig : ∀ (f f' : String) (pTys : List LNIRType) (rTy : LNIRType),
      ok f = true → (sigsOf m0).find? (·.1 == f) = some (f', pTys, rTy) →
      ∀ t, (t ∈ pTys ∨ t = rTy) → decide (t ∈ modTysJ mSc) = true ∧ noUsizeUnitTy t = true ∧ t ≠ .obj := by
    intro f f' pTys rTy hokf hfind t ht
    have hfindS : (sigsOf mSc).find? (·.1 == f) = some (f', pTys, rTy) := by
      rw [sigsOf_scSubMod_find (hokImp f hokf)]
      exact hfind
    have hmem : (f', pTys, rTy) ∈ sigsOf mSc := List.mem_of_find?_eq_some hfindS
    obtain ⟨d, hd, hdeq⟩ := by
      simp only [sigsOf, List.mem_map] at hmem
      exact hmem
    have hps : d.params.map (·.ty) = pTys := by
      have := congrArg (fun x : String × List LNIRType × LNIRType => x.2.1) hdeq
      exact this
    have hrt : d.retTy = rTy := by
      have := congrArg (fun x : String × List LNIRType × LNIRType => x.2.2) hdeq
      exact this
    have htT : t ∈ modTysJ mSc := by
      simp only [modTysJ, List.mem_flatMap]
      refine ⟨d, hd, ?_⟩
      rcases ht with ht1 | rfl
      · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        exact hps.symm ▸ ht1
      · rw [hrt]; exact List.mem_cons_self ..
    have hno'' := List.all_eq_true.mp hno' t htT
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hno''
    exact ⟨decide_eq_true htT, hno''.1, hno''.2⟩
  have hMFr : MemFrame (RC oracle ll k) ok := by
    refine memFrame_RC (mod_ := ll) (oracle := oracle) (cl := ok) ?_ k
    intro f hf
    obtain ⟨fn, hfind, hfree⟩ := hMF f hf
    exact ⟨fn, hfind, hfree⟩
  exact callSimONoUsize_of_callSim (tp := fun t => decide (t ∈ modTysJ mSc)) HC5 hMFr hsig


/-- **Interprocedural object declaration simulation with scalar callees.** Unpacks the Boolean
    per-declaration check `lowerFnObjCallsOK` and yields the `obj_decl_simN` conclusion under any
    `ObjShims` oracle, for `k` past the `topoJ` bound of the scalar sub-module. -/
theorem lower_sim_fn_obj_calls_mem {m0 : Module} {arch : TargetArch} {fname : String}
    {scNames : List String} (hC : lowerFnObjCallsOK m0 arch fname scNames = true)
    {ext : ExtOracle} {oracle : Oracle} (hS : ObjShims oracle) (k : Nat)
    (hk : 4097 * (topoJ (scSubMod m0 scNames)).length ≤ k)
    {d : Decl} (hfind : m0.decls.find? (·.name == fname) = some d)
    {ll : LLVMModule} (hl : lowerModuleChecked m0 arch = some ll)
    {llfn : LLVMFn} {exts : List String}
    (hlow : lowerDeclToFn (sigsOf m0) d 4096 m0.externSigs = some (llfn, exts))
    {Q : Val → Heap → Prop} {vals : List Val} {args : List LLVMVal} {env : VarEnv}
    {φ : AddrMap} {mem : ByteMem} {globals : List (GlobalSym × BitVec 64)} {h : Heap}
    (hA : TysO φ (d.params.map (·.ty)) vals args) (hV : ValsBelow vals h.nextAddr)
    (H : HeapMemS φ h mem) (hI : HInv h) (hR : mem.nextAlloc + allocBudget d.body < 2 ^ 63)
    (hb : bindParamList d.params vals [] = some env)
    (hO : OmniEval (progOf ext m0) env [] h d.body Q) :
    ∃ entry σ lv mem' v ty h' φ', llfn.blocks = [entry] ∧
      bindArgs { mem := mem, globals := globals } llfn.params args = some σ ∧
      (∀ j, execBlockBy (RC oracle ll k) llfn (j + 1) σ entry = .returned (some lv) mem') ∧
      Q v h' ∧ VRel φ' ty v lv ∧ HeapMemS φ' h' mem' ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  let mSc := scSubMod m0 scNames
  let ok : String → Bool := fun f => decide (mSc.decls.find? (·.name == f) ≠ none)
  have hokImp : ∀ f, ok f = true → scNames.contains f = true :=
    fun f hf => (scSubMod_find_props (scNames := scNames) (f := f) (of_decide_eq_true hf)).1
  have hunpack := hC
  simp only [lowerFnObjCallsOK, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hunpack
  rw [hl] at hunpack
  simp only [hfind, Bool.and_eq_true] at hunpack
  have hnd := hunpack.1.1.1.1.1.1
  have hextAll := hunpack.1.1.1.1.1.2
  have hcl := hunpack.1.1.1.2
  have hcall := hunpack.1.1.2
  have hno := hunpack.1.2
  have hrest := hunpack.2
  have hshim := hrest.1.1.1
  have hsc := hrest.1.1.2.1
  have hnu := hrest.1.1.2.2
  have hmf := hrest.1.2
  have hag := hrest.2
  -- h3 : agreement with lowerModuleFrag
  cases hfrag : lowerModuleFrag (scSubMod m0 scNames) with
  | none => rw [hfrag] at hag; simp at hag
  | some llSc =>
    rw [hfrag] at hag
    have hmfOK : ∀ f, ok f = true → ∃ fn, ll.fns.find? (·.name == f) = some fn ∧ memFreeFn ok fn = true := by
      intro f hf
      obtain ⟨dSc, hdSc, hdn⟩ := find_decl_mem (of_decide_eq_true hf)
      have hall := List.all_eq_true.mp hmf dSc hdSc
      rw [hdn] at hall
      cases hf' : ll.fns.find? (·.name == f) with
      | none => simp [hf'] at hall
      | some fng => rw [hf'] at hall; exact ⟨fng, rfl, hall⟩
    have hfnAgree : ∀ f, ok f = true → ll.fns.find? (·.name == f) = llSc.fns.find? (·.name == f) := by
      intro f hf
      obtain ⟨dSc, hdSc, hdn⟩ := find_decl_mem (of_decide_eq_true hf)
      have hall := List.all_eq_true.mp hag dSc hdSc
      rw [hdn] at hall
      exact beq_iff_eq.mp hall
    have hCS : CallSimONoUsize (RC oracle ll k) (progOf ext m0) ok (sigsOf m0) :=
      callSimONoUsize_sub hcl hcall hno hfrag hfnAgree hmfOK k hk
    have hExt : CallSimONoUsize (RC oracle ll k) (progOf ext m0) ok m0.externSigs := by
      intro φ σ r ty f f' pTys rTy tys vals hh Qmid lvs hokf hfindL hpt hrt hT hty htl hsem
      have hff : f' = f := by simpa using List.find?_some hfindL
      have hmem : (f, pTys, rTy) ∈ m0.externSigs := hff ▸ List.mem_of_find?_eq_some hfindL
      have hnot : (!ok f) = true := hextAll (f, pTys, rTy) hmem
      simp only [Bool.not_eq_true'] at hnot
      rw [hokf] at hnot
      exact absurd hnot (by decide)
    have hMFr : MemFrame (RC oracle ll k) ok := memFrame_RC hmfOK k
    have hM : NoShimFns ll := noShimFns_of hshim
    exact obj_decl_simN hS hM k ok ⟨hCS, hExt⟩ hMFr φ mem globals hsc hlow hnu hA hV H hI hR hb hO

theorem and_true_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Eq.mp (Bool.and_eq_true a b) h

/-- **End-to-end interprocedural object lowering for a boxed/scalar DAG declaration.** A source
    call of `fn ∈ S` on `m` is simulated by the lowered declaration `llfn` of
    `m0 = subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)`, run block by block
    under `RC oracle ll k`, from any memory related to the entry heap. -/
theorem pipeline_lower_sim_fn_obj_calls_mem {ext : ExtOracle} {extSig : Sig} {m : Module}
    (S : List String) (fn : String) (scNames : List String) (arch : TargetArch := .x86_64)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeLowerFnObjCallsOK extSig m S fn scNames arch = true) {oracle : Oracle}
    (hS : ObjShims oracle) :
    ∃ ll, lowerModuleChecked (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1))
        arch = some ll ∧
    ∀ d roots env h Q vals args (φ : AddrMap), m.decls.find? (·.name == fn) = some d →
      pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
      bindParamList d.params vals [] = some env → TysO φ (d.params.map (·.ty)) vals args →
      ValsBelow vals h.nextAddr → OmniEval (progOf ext m) env [] h d.body Q →
      ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        ll.fns.find? (·.name == fn) = some llfn ∧
        ∀ (k : Nat) mem globals,
          4097 * (topoJ (scSubMod (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)) scNames)).length ≤ k →
          HeapMemS φ h mem → HInv h → mem.nextAlloc + allocBudget d'.body < 2 ^ 63 →
          ∃ entry σ lv mem' v ty h' φ', llfn.blocks = [entry] ∧
            bindArgs { mem := mem, globals := globals } llfn.params args = some σ ∧
            (∀ j, execBlockBy (RC oracle ll k) llfn (j + 1) σ entry = .returned (some lv) mem') ∧
            Q v h' ∧ VRel φ' ty v lv ∧ HeapMemS φ' h' mem' ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  have hU := hC
  simp only [pipeLowerFnObjCallsOK] at hU
  obtain ⟨e1, hC0⟩ := and_true_split hU
  obtain ⟨e2, hscAll⟩ := and_true_split e1
  obtain ⟨e3, hcl⟩ := and_true_split e2
  obtain ⟨e4, hA⟩ := and_true_split e3
  obtain ⟨hSf, hT⟩ := and_true_split e4
  cases hl : lowerModuleChecked (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1))
      arch with
  | none => simp only [lowerFnObjCallsOK, hl] at hC0; simp at hC0
  | some ll =>
    refine ⟨ll, rfl, ?_⟩
    intro d roots env h Q vals args φ hd hAd hQ hb hTy hV hO
    obtain ⟨d', hd', hps, hR⟩ := optimizeModule_modRefinesOn_own S hX hN hE hD hA fn d hd (by simpa using hSf)
    have hO' := hR roots env h Q hAd hQ hO
    have hname : d'.name = fn := by simpa using List.find?_some hd'
    subst hname
    have hr : rcodeJ ((closeOver d'.name (optimizeModule m).1).contains ·) d'.body = true := by
      have := List.all_eq_true.mp hcl d'.name (by simpa using hT)
      rw [hd'] at this; exact this
    have hO2 := omni_restrictJ hcl hO' hr (by rfl)
    have hds : (subOf (optimizeModule m).1 (closeOver d'.name (optimizeModule m).1)).decls.find? (·.name == d'.name) = some d' := by
      rw [find_sub hT]; exact hd'
    obtain ⟨llfn, e, hll, hlow⟩ := fn_of_declC_arch hl (List.mem_of_find?_eq_some hds)
    refine ⟨d', llfn, hd', hps, hll, ?_⟩
    intro k mem globals hk H hI hRm
    exact lower_sim_fn_obj_calls_mem hC0 hS k hk hds hl hlow (hps ▸ hTy) hV H hI hRm (hps ▸ hb) hO2

/-! ## 4. Emitted boxed `l_sipRoundV1___boxed` correctness -/

/-- The raw SipRound module with its (self-referential) extern signatures cleared, so the
    scalar-callee check `lowerFnObjCallsOK` can accept its internal scalar calls. -/
def m0' : Module := { sipRoundRawModule with externSigs := [] }
def mSc' := scSubMod m0' ["l_sipRoundV1", "l_rotl64Sip"]
abbrev sipLL : LLVMModule := (assembleModule sipRoundRawModule .x86_64).getD default
abbrev sipLLSc : LLVMModule := (assembleModule mSc' .x86_64).getD default
abbrev ok2f : String → Bool := fun f => decide (mSc'.decls.find? (·.name == f) ≠ none)

theorem lowerModuleChecked_of_assemble {m : Module} {arch : TargetArch} {l0 : LLVMModule}
    (ha : assembleModule m arch = some l0) (hwf : checkWellFormed l0 = true) :
    lowerModuleChecked m arch = some l0 := by
  simp only [lowerModuleChecked, ha, Option.bind, verifyModuleRoundtrip_of_checkWellFormed hwf]

theorem lowerModuleFrag_of_check {m : Module} {l0 : LLVMModule}
    (hlf : lfModule m = true) (ha : assembleModule m .x86_64 = some l0)
    (hwf : checkWellFormed l0 = true) : lowerModuleFrag m = some l0 := by
  simp only [lowerModuleFrag, hlf, ↓reduceIte]
  exact lowerModuleChecked_of_assemble ha hwf

theorem emit_and_parse_of_assemble {m : Module} {ll : LLVMModule}
    (ha : assembleModule m .x86_64 = some ll) (hwf : checkWellFormed ll = true)
    (hwfAnn : checkWellFormed (annotateExtAttrs .x86_64 ll) = true) :
    emitModuleLLVMExtAttr? m .x86_64 = some (PP.ppModule (annotateExtAttrs .x86_64 ll)) ∧
    parseModule (PP.ppModule (annotateExtAttrs .x86_64 ll)) = some (annotateExtAttrs .x86_64 ll) := by
  have hl : lowerModuleChecked m .x86_64 = some ll := lowerModuleChecked_of_assemble ha hwf
  have hvAnn : verifyModuleRoundtrip (annotateExtAttrs .x86_64 ll) = some (annotateExtAttrs .x86_64 ll) :=
    verifyModuleRoundtrip_of_checkWellFormed hwfAnn
  exact ⟨by simp [emitModuleLLVMExtAttr?, hl, verifyAnnotatedExtAttrs?, hvAnn],
    ppModule_roundtrip (annotateExtAttrs .x86_64 ll) (wellFormed_of_check hwfAnn)⟩

theorem sip_cert :
    assembleModule sipRoundRawModule .x86_64 = some sipLL ∧
    assembleModule mSc' .x86_64 = some sipLLSc ∧
    checkWellFormed sipLL = true ∧ checkWellFormed (annotateExtAttrs .x86_64 sipLL) = true ∧
    checkWellFormed sipLLSc = true ∧ lfModule mSc' = true ∧
    hasNoDupStr (m0'.decls.map (·.name)) = true ∧
    m0'.externSigs.all (fun e => !ok2f e.1) = true ∧
    ["l_sipRoundV1", "l_rotl64Sip"].all ok2f = true ∧
    closedBJ ["l_sipRoundV1", "l_rotl64Sip"] m0' = true ∧
    callModJOK mSc' = true ∧ modTysNoUsize mSc' = true ∧ noShimNames sipLL = true ∧
    (match m0'.decls.find? (·.name == "l_sipRoundV1___boxed") with
     | some d => sCodeO ok2f d.body && noUsizeUnitDecl d
     | none => false) = true ∧
    mSc'.decls.all (fun dSc => match sipLL.fns.find? (·.name == dSc.name) with
      | some fng => memFreeFn ok2f fng
      | none => false) = true ∧
    mSc'.decls.all (fun dSc =>
      sipLL.fns.find? (·.name == dSc.name) == sipLLSc.fns.find? (·.name == dSc.name)) = true ∧
    assembleModule m0' .x86_64 = some sipLL ∧
    lowerDeclToFn (sigsOf m0') sipRoundV1BoxedDecl 4096 m0'.externSigs =
      (lowerDeclToFn (sigsOf sipRoundRawModule) sipRoundV1BoxedDecl 4096 sipRoundRawModule.externSigs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem small_facts :
    (m0'.decls.find? (·.name == "l_sipRoundV1___boxed") == some sipRoundV1BoxedDecl) = true ∧
    (bindParamList sipRoundV1BoxedDecl.params [.ptr 0, .ptr 1] [] == some twoBoxedDistinctEnv) = true ∧
    allocBudget sipRoundV1BoxedDecl.body ≤ 4096 ∧
    (topoJ mSc').length = 2 ∧
    sipRoundV1BoxedDecl.params = boxedTwoObjParams ∧
    sipRoundV1BoxedDecl.retTy = .obj := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> decide +kernel

theorem fn_of_declC' {m : Module} {ll : LLVMModule} {d : Decl} {arch : TargetArch}
    (hl : lowerModuleChecked m arch = some ll) (hd : d ∈ m.decls) :
    ∃ fn e, ll.fns.find? (·.name == d.name) = some fn ∧
      lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some (fn, e) := fn_of_declC_arch hl hd

theorem boxed_lowered :
    ∃ llfn exts, sipLL.fns.find? (·.name == "l_sipRoundV1___boxed") = some llfn ∧
      lowerDeclToFn (sigsOf m0') sipRoundV1BoxedDecl 4096 m0'.externSigs = some (llfn, exts) := by
  obtain ⟨hA, -, hwf, -, -, -, -, -, -, -, -, -, -, -, -, -, hAm0, -⟩ := sip_cert
  have hl : lowerModuleChecked m0' .x86_64 = some sipLL := lowerModuleChecked_of_assemble hAm0 hwf
  exact fn_of_declC' hl (by show sipRoundV1BoxedDecl ∈ sipRoundRawModule.decls; simp [sipRoundRawModule])

theorem lowerFnOK' :
    lowerFnObjCallsOK m0' .x86_64 "l_sipRoundV1___boxed" ["l_sipRoundV1", "l_rotl64Sip"] = true := by
  obtain ⟨hA, hSc, hwf, hwfAnn, hwfSc, hlf, hd, he, hl2, hcl, hcall, hmt, hns, hboxed, hfree, hagree, hAm0, -⟩ := sip_cert
  have hl : lowerModuleChecked m0' .x86_64 = some sipLL := lowerModuleChecked_of_assemble hAm0 hwf
  have hf : lowerModuleFrag mSc' = some sipLLSc := lowerModuleFrag_of_check hlf hSc hwfSc
  have hf' : lowerModuleFrag (scSubMod m0' ["l_sipRoundV1", "l_rotl64Sip"]) = some sipLLSc := hf
  simp only [lowerFnObjCallsOK]
  rw [hl, hf']
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hd, he⟩, hl2⟩, hcl⟩, hcall⟩, hmt⟩, ⟨⟨hns, hboxed⟩, hfree⟩, hagree⟩

theorem step_congr_of_RC {oracle : Oracle} {k : Nat} {m1 m2 : LLVMModule}
    (hrc : ∀ (σ : ExecState) (d : Option RegName) (c : CallingConv) (t : LLVMType)
      (f : GlobalSym) (a : List LLVMVal), RC oracle m1 k σ d c t f a = RC oracle m2 k σ d c t f a)
    (σ : ExecState) (i : LLVMInstr) :
    stepInstrBy (RC oracle m1 k) σ i = stepInstrBy (RC oracle m2 k) σ i := by
  cases i with
  | call dst retTy callee args cc _ _ =>
    show RC oracle m1 k σ dst cc retTy callee _ = RC oracle m2 k σ dst cc retTy callee _
    exact hrc _ _ _ _ _ _
  | _ => rfl

theorem instrs_congr_of_RC {oracle : Oracle} {k : Nat} {m1 m2 : LLVMModule}
    (hrc : ∀ (σ : ExecState) (d : Option RegName) (c : CallingConv) (t : LLVMType)
      (f : GlobalSym) (a : List LLVMVal), RC oracle m1 k σ d c t f a = RC oracle m2 k σ d c t f a)
    (σ : ExecState) (ins : List LLVMInstr) :
    execInstrsBy (RC oracle m1 k) σ ins = execInstrsBy (RC oracle m2 k) σ ins := by
  induction ins generalizing σ with
  | nil => rfl
  | cons i rest ih =>
    have h1 : execInstrsBy (RC oracle m1 k) σ (i :: rest) =
        match stepInstrBy (RC oracle m1 k) σ i with
        | .inl out => .inl out
        | .inr st' => execInstrsBy (RC oracle m1 k) st' rest := rfl
    have h2 : execInstrsBy (RC oracle m2 k) σ (i :: rest) =
        match stepInstrBy (RC oracle m2 k) σ i with
        | .inl out => .inl out
        | .inr st' => execInstrsBy (RC oracle m2 k) st' rest := rfl
    rw [h1, h2, step_congr_of_RC hrc σ i]
    cases h3 : stepInstrBy (RC oracle m2 k) σ i with
    | inl out => rfl
    | inr st' => exact ih (σ := st')

theorem block_congr_of_RC {oracle : Oracle} {k : Nat} {m1 m2 : LLVMModule}
    (hrc : ∀ (σ : ExecState) (d : Option RegName) (c : CallingConv) (t : LLVMType)
      (f : GlobalSym) (a : List LLVMVal), RC oracle m1 k σ d c t f a = RC oracle m2 k σ d c t f a)
    {fn1 fn2 : LLVMFn} (hblocks : fn1.blocks = fn2.blocks)
    (fuel : Nat) (σ : ExecState) (b : LLVMBlock) :
    execBlockBy (RC oracle m1 k) fn1 fuel σ b = execBlockBy (RC oracle m2 k) fn2 fuel σ b := by
  have hfind : ∀ lbl, findBlock fn1 lbl = findBlock fn2 lbl := fun lbl => by
    simp only [findBlock, hblocks]
  induction fuel generalizing σ b with
  | zero => rfl
  | succ n ih =>
    have hst : execInstrsBy (RC oracle m1 k) (commitPhis σ (evalPhis σ σ.prevBlock b.phis)) b.body =
        execInstrsBy (RC oracle m2 k) (commitPhis σ (evalPhis σ σ.prevBlock b.phis)) b.body :=
      instrs_congr_of_RC hrc _ _
    cases hE2 : execInstrsBy (RC oracle m2 k) (commitPhis σ (evalPhis σ σ.prevBlock b.phis)) b.body with
    | inl out =>
      have hE1 : execInstrsBy (RC oracle m1 k) (commitPhis σ (evalPhis σ σ.prevBlock b.phis)) b.body = .inl out := hst.trans hE2
      cases out <;> simp only [execBlockBy, hE1, hE2]
    | inr st' =>
      have hE1 : execInstrsBy (RC oracle m1 k) (commitPhis σ (evalPhis σ σ.prevBlock b.phis)) b.body = .inr st' := hst.trans hE2
      cases hT : b.term with
      | br lbl =>
        simp only [execBlockBy, hE1, hE2, hT, hfind lbl]
        cases hb : findBlock fn2 lbl with
        | none => rfl
        | some next => show execBlockBy (RC oracle m1 k) fn1 n _ next = execBlockBy (RC oracle m2 k) fn2 n _ next; exact ih _ _
      | condBr condOp tLbl eLbl =>
        cases hV : evalOperand st' condOp with
        | poison => simp only [execBlockBy, hE1, hE2, hT, hV]
        | bits w c =>
          cases w with
          | i1 =>
            simp only [execBlockBy, hE1, hE2, hT, hV, hfind (if c == 1#1 then tLbl else eLbl)]
            cases hb : findBlock fn2 (if c == 1#1 then tLbl else eLbl) with
            | none => rfl
            | some next => show execBlockBy (RC oracle m1 k) fn1 n _ next = execBlockBy (RC oracle m2 k) fn2 n _ next; exact ih _ _
          | i8 | i16 | i32 | i64 | i128 | i256 | i512 => simp only [execBlockBy, hE1, hE2, hT, hV]
        | _ => simp only [execBlockBy, hE1, hE2, hT, hV]
      | switch w scrutOp defLbl cases =>
        cases hV : evalOperand st' scrutOp with
        | poison => simp only [execBlockBy, hE1, hE2, hT, hV]
        | bits ws sv =>
          by_cases hw : ws = w
          · simp only [execBlockBy, hE1, hE2, hT, hV, hw, ↓reduceDIte,
              hfind ((cases.find? (fun pair => pair.fst == (hw ▸ sv))).map (·.snd) |>.getD defLbl)]
            cases hb : findBlock fn2 ((cases.find? (fun pair => pair.fst == (hw ▸ sv))).map (·.snd) |>.getD defLbl) with
            | none => rfl
            | some next => show execBlockBy (RC oracle m1 k) fn1 n _ next = execBlockBy (RC oracle m2 k) fn2 n _ next; exact ih _ _
          · simp only [execBlockBy, hE1, hE2, hT, hV, hw, ↓reduceDIte]
        | _ => simp only [execBlockBy, hE1, hE2, hT, hV]
      | ret ro =>
        cases ro with
        | none => simp only [execBlockBy, hE1, hE2, hT]
        | some p => simp only [execBlockBy, hE1, hE2, hT]
      | unreachable => simp only [execBlockBy, hE1, hE2, hT]

theorem emitted_exec_congr {oracle : Oracle} (k : Nat) (fnRaw fnAnn : LLVMFn)
    (hAnn : fnAnn = annotated .x86_64 fnRaw) (fuel : Nat) (σ : ExecState) (b : LLVMBlock) :
    execBlockBy (RC oracle (annotateExtAttrs .x86_64 sipLL) k) fnAnn fuel σ (annotBlockOf .x86_64 b) =
    execBlockBy (RC oracle sipLL k) fnRaw fuel σ b := by
  rw [hAnn, blocks_exec_eq .x86_64 (RC oracle (annotateExtAttrs .x86_64 sipLL) k) fnRaw fuel σ b]
  apply block_congr_of_RC (m1 := annotateExtAttrs .x86_64 sipLL) (m2 := sipLL)
  · intro σ d c t f a
    exact calls_exec_eq .x86_64 sipLL (k+1) oracle σ d c t f a
  · rfl

theorem sipRoundV1Boxed_emitted_llvm_bytemem_correct :
    ∃ llText llEmit fnBoxed,
      emitModuleLLVMExtAttr? sipRoundRawModule .x86_64 = some llText ∧
      parseModule llText = some llEmit ∧
      llEmit.fns.find? (·.name == "l_sipRoundV1___boxed") = some fnBoxed ∧
      ∀ {oracle : Oracle}, ObjShims oracle →
        ∀ (v0 v1 : UInt64) (φ : AddrMap) (mem : ByteMem)
          (globals : List (GlobalSym × BitVec 64)) (p0 p1 : LLVMVal),
          let h0 := twoBoxedHeap v0.toBitVec v1.toBitVec
          VRel φ .obj (.ptr 0) p0 →
          VRel φ .obj (.ptr 1) p1 →
          HeapMemS φ h0 mem →
          HInv h0 →
          mem.nextAlloc + 4096 < 2 ^ 63 →
          ∀ (k : Nat), 16384 ≤ k →
            ∃ entry σ lv mem' v' h' φ',
              fnBoxed.blocks = [entry] ∧
              bindArgs { mem := mem, globals := globals } fnBoxed.params [p0, p1] = some σ ∧
              (∀ j, execBlockBy (RC oracle llEmit k) fnBoxed (j + 1) σ entry =
                .returned (some lv) mem') ∧
              denote h' v' = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)]) ∧
              VRel φ' .obj v' lv ∧
              HeapMemS φ' h' mem' := by
  obtain ⟨hA, hSc, hwf, hwfAnn, hwfSc, hlf, -, -, -, -, -, -, -, -, -, -, hAm0, hsigEq⟩ := sip_cert
  obtain ⟨hemit, hparse⟩ := emit_and_parse_of_assemble hA hwf hwfAnn
  obtain ⟨llfn, exts, hfindRaw, hlowRaw⟩ := boxed_lowered
  have hl : lowerModuleChecked m0' .x86_64 = some sipLL := lowerModuleChecked_of_assemble hAm0 hwf
  have hOK : lowerFnObjCallsOK m0' .x86_64 "l_sipRoundV1___boxed" ["l_sipRoundV1", "l_rotl64Sip"] = true := lowerFnOK'
  have hfind' : m0'.decls.find? (·.name == "l_sipRoundV1___boxed") = some sipRoundV1BoxedDecl := rfl
  have hlow : lowerDeclToFn (sigsOf m0') sipRoundV1BoxedDecl 4096 m0'.externSigs = some (llfn, exts) := hlowRaw
  have hfindAnn : (annotateExtAttrs .x86_64 sipLL).fns.find? (·.name == "l_sipRoundV1___boxed") =
      some (annotated .x86_64 llfn) := by
    rw [lookup_annot, hfindRaw]; rfl
  refine ⟨PP.ppModule (annotateExtAttrs .x86_64 sipLL), annotateExtAttrs .x86_64 sipLL,
    annotated .x86_64 llfn, hemit, hparse, hfindAnn, ?_⟩
  intro oracle hS v0 v1 φ mem globals p0 p1 _h0 hV0 hV1 hHM hInv hBud k hk
  have hTopo : 4097 * (topoJ mSc').length ≤ k := by
    have hlen : (topoJ mSc').length = 2 := small_facts.2.2.2.1
    omega
  have hA' : TysO φ (sipRoundV1BoxedDecl.params.map (·.ty)) [.ptr 0, .ptr 1] [p0, p1] := by
    have hmap : sipRoundV1BoxedDecl.params.map (·.ty) = [.obj, .obj] := rfl
    rw [hmap]; exact ⟨hV0, hV1, trivial⟩
  have hV' : ValsBelow [.ptr 0, .ptr 1] (twoBoxedHeap v0.toBitVec v1.toBitVec).nextAddr := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, Val.ptr.injEq] at hc
    show c < 2
    rcases hc with rfl | rfl <;> decide
  have hR' : mem.nextAlloc + allocBudget sipRoundV1BoxedDecl.body < 2 ^ 63 := by
    have hb : allocBudget sipRoundV1BoxedDecl.body ≤ 4096 := small_facts.2.2.1
    omega
  have hb' : bindParamList sipRoundV1BoxedDecl.params [.ptr 0, .ptr 1] [] = some twoBoxedDistinctEnv := rfl
  have hO : OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) m0')
      twoBoxedDistinctEnv [] (twoBoxedHeap v0.toBitVec v1.toBitVec) sipRoundV1BoxedDecl.body
      (fun v h => denote h v = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)])) := by
    have h := (sipRoundV1Boxed_omni_distinct (fun _ _ _ _ => False) v0 v1).2
    exact OmniEval.mono h (fun v h' hh => hh.2.2)
  obtain ⟨entry, σ, lv, mem', v', ty, h', φ', hblocks, hbind, hexec, hQ, hVRel, hHM', hTy⟩ :=
    lower_sim_fn_obj_calls_mem hOK hS k hTopo hfind' hl hlow hA' hV' hHM hInv hR' hb' hO
  have hTyObj : ty = .obj := by
    have hr : sipRoundV1BoxedDecl.retTy = .obj := small_facts.2.2.2.2.2
    rw [hr] at hTy
    cases ty with
    | obj => rfl
    | scalar s => cases s <;> simp [llvmTypeOfLNIR, intWidthOfScalar] at hTy
    | unit => simp [llvmTypeOfLNIR] at hTy
  subst hTyObj
  refine ⟨annotBlockOf .x86_64 entry, σ, lv, mem', v', h', φ', ?_, ?_, ?_, hQ, hVRel, hHM'⟩
  · have hb2 : (annotated .x86_64 llfn).blocks = llfn.blocks.map (annotBlockOf .x86_64) :=
      annotated_blocks .x86_64 llfn
    rw [hb2, hblocks]; rfl
  · have hb2 : bindArgs { mem := mem, globals := globals } (annotated .x86_64 llfn).params [p0, p1] =
        bindArgs { mem := mem, globals := globals } llfn.params [p0, p1] :=
      binding_eq .x86_64 llfn [p0, p1] { mem := mem, globals := globals }
    rw [hb2]; exact hbind
  · intro j
    have e := emitted_exec_congr (oracle := oracle) k llfn (annotated .x86_64 llfn) rfl (j+1) σ entry
    rw [e]; exact hexec j

/-! ## 5. Non-vacuous concrete instantiation of `pipeline_lower_sim_fn_obj_calls_mem` on `m0'` -/

/-- The 3-declaration `SipRound` slice (`l_rotl64Sip`, `l_sipRoundV1___boxed`, `l_sipRoundV1`)
    with `l_sipRoundV1` marked `recursive := true` (a non-inlining hint for `InlineCases`,
    preserving `OmniEval` semantics identically), so `optimizeModule` inlines `l_rotl64Sip` into
    `l_sipRoundV1` while preserving the interprocedural boxed-to-scalar call edge
    `l_sipRoundV1___boxed → l_sipRoundV1` into the lowered LLVM module and exercising
    `pipeline_lower_sim_fn_obj_calls_mem` non-vacuously. -/
def m0Pipe' : Module :=
  { moduleName := m0'.moduleName
    decls := (m0'.decls.filter fun d =>
        d.name == "l_sipRoundV1___boxed" || d.name == "l_sipRoundV1" || d.name == "l_rotl64Sip").map fun d =>
      if d.name == "l_sipRoundV1" then { d with recursive := true } else d
    externSigs := [] }

def sipBoxedOptCore : Module :=
  optimizeModuleCore m0Pipe'

def sipBoxedOptMod : Module :=
  (optimizeModule m0Pipe').1

def sipBoxedT : List String :=
  closeOver "l_sipRoundV1___boxed" sipBoxedOptMod

def sipBoxedSubMod : Module :=
  subOf sipBoxedOptMod sipBoxedT

def sipBoxedScMod : Module :=
  scSubMod sipBoxedSubMod ["l_sipRoundV1"]

private theorem sipBoxedOptCore_eq : sipBoxedOptCore = sipBoxedOptMod :=
  optimizeModuleCore_eq m0Pipe'

private theorem sipBoxedScCore_names :
    (scSubMod (subOf sipBoxedOptCore (closeOver "l_sipRoundV1___boxed" sipBoxedOptCore))
      ["l_sipRoundV1"]).decls.map (·.name) = ["l_sipRoundV1"] := by
  decide +kernel

private theorem sipBoxedScMod_okSc_eq (f : String) :
    decide (sipBoxedScMod.decls.find? (·.name == f) ≠ none) = ("l_sipRoundV1" == f) := by
  have h : sipBoxedScMod.decls.map (·.name) = ["l_sipRoundV1"] := by
    unfold sipBoxedScMod sipBoxedSubMod sipBoxedT
    rw [← sipBoxedOptCore_eq]
    exact sipBoxedScCore_names
  cases hDs : sipBoxedScMod.decls with
  | nil => rw [hDs] at h; simp at h
  | cons d rest =>
    cases rest with
    | cons _ _ => rw [hDs] at h; simp at h
    | nil =>
      rw [hDs] at h
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      simp only [List.find?_cons, List.find?_nil, h]
      cases ("l_sipRoundV1" == f) <;> rfl

def checkSipBoxedPipeAux (m mOpt sub sc : Module) (T : List String) : Bool :=
  let okSc : String → Bool := fun f => "l_sipRoundV1" == f
  ["l_sipRoundV1___boxed", "l_sipRoundV1", "l_rotl64Sip"].contains "l_sipRoundV1___boxed" &&
  T.contains "l_sipRoundV1___boxed" &&
  pipeOwnOK emptyExtSig m ["l_sipRoundV1___boxed", "l_sipRoundV1", "l_rotl64Sip"] &&
  closedBJ T mOpt &&
  ["l_sipRoundV1"].all T.contains &&
  hasNoDupStr (sub.decls.map (·.name)) &&
  sub.externSigs.all (fun e => !okSc e.1) &&
  ["l_sipRoundV1"].all okSc &&
  closedBJ ["l_sipRoundV1"] sub &&
  callModJOK sc && modTysNoUsize sc && lfModule sc &&
  ((topoJ sc).length == 1) &&
  (match mOpt.decls.find? (·.name == "l_sipRoundV1___boxed") with
   | some d => allocBudget d.body ≤ 4096 && (d.retTy == .obj)
   | none => false) &&
  (match assembleModule sub .x86_64, assembleModule sc .x86_64 with
   | some ll, some llSc =>
     checkWellFormed ll && checkWellFormed llSc && noShimNames ll &&
     (match sub.decls.find? (·.name == "l_sipRoundV1___boxed") with
      | some d => sCodeO okSc d.body && noUsizeUnitDecl d
      | none => false) &&
     sc.decls.all (fun dSc => match ll.fns.find? (·.name == dSc.name) with
       | some fng => memFreeFn okSc fng
       | none => false) &&
     sc.decls.all (fun dSc => ll.fns.find? (·.name == dSc.name) == llSc.fns.find? (·.name == dSc.name))
   | _, _ => false)

private theorem extra_of_aux {m mOpt sub sc : Module} {T : List String}
    (hmOpt : (optimizeModule m).1 = mOpt)
    (hTeq : closeOver "l_sipRoundV1___boxed" mOpt = T)
    (hSub : subOf mOpt T = sub)
    (hSc : scSubMod sub ["l_sipRoundV1"] = sc)
    (h : checkSipBoxedPipeAux m mOpt sub sc T = true) :
    (topoJ (scSubMod (subOf (optimizeModule m).1
      (closeOver "l_sipRoundV1___boxed" (optimizeModule m).1)) ["l_sipRoundV1"])).length = 1 ∧
    (match (optimizeModule m).1.decls.find? (·.name == "l_sipRoundV1___boxed") with
     | some d => allocBudget d.body ≤ 4096 && (d.retTy == .obj)
     | none => false) = true := by
  rw [hmOpt, hTeq, hSub, hSc]
  unfold checkSipBoxedPipeAux at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

private theorem pipeLowerFnObjCallsOK_of_aux {m mOpt sub sc : Module} {T : List String}
    (hmOpt : (optimizeModule m).1 = mOpt)
    (hTeq : closeOver "l_sipRoundV1___boxed" mOpt = T)
    (hSub : subOf mOpt T = sub)
    (hSc : scSubMod sub ["l_sipRoundV1"] = sc)
    (hOk : ∀ f, decide (sc.decls.find? (·.name == f) ≠ none) = ("l_sipRoundV1" == f))
    (h : checkSipBoxedPipeAux m mOpt sub sc T = true) :
    pipeLowerFnObjCallsOK emptyExtSig m
      ["l_sipRoundV1___boxed", "l_sipRoundV1", "l_rotl64Sip"]
      "l_sipRoundV1___boxed" ["l_sipRoundV1"] .x86_64 = true := by
  unfold checkSipBoxedPipeAux at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hT⟩, hOwn⟩, hClT⟩, hScT⟩, hNd⟩, hExt⟩, hAllSc⟩, hClSc⟩, hCall⟩, hMt⟩, hLfSc⟩, _⟩, _⟩, hAsm⟩ := h
  cases hAs : assembleModule sub .x86_64 with
  | none => rw [hAs] at hAsm; cases hAsm
  | some ll =>
    cases hAsSc : assembleModule sc .x86_64 with
    | none => rw [hAs, hAsSc] at hAsm; cases hAsm
    | some llSc =>
      rw [hAs, hAsSc] at hAsm
      simp only [Bool.and_eq_true] at hAsm
      obtain ⟨⟨⟨⟨⟨hWf, hWfSc⟩, hNs⟩, hBody⟩, hFree⟩, hAgree⟩ := hAsm
      have hL : lowerModuleChecked sub .x86_64 = some ll :=
        lowerModuleChecked_of_assemble hAs hWf
      have hF : lowerModuleFrag sc = some llSc :=
        lowerModuleFrag_of_check hLfSc hAsSc hWfSc
      have hLow : lowerFnObjCallsOK sub .x86_64 "l_sipRoundV1___boxed" ["l_sipRoundV1"] = true := by
        unfold lowerFnObjCallsOK
        dsimp only
        simp only [hSc, hOk, hL, hF, Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨hNd, hExt⟩, hAllSc⟩, hClSc⟩, hCall⟩, hMt⟩, ⟨⟨⟨hNs, hBody⟩, hFree⟩, hAgree⟩⟩
      unfold pipeLowerFnObjCallsOK
      dsimp only
      rw [hmOpt, hTeq, hSub]
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨hS, hT⟩, hOwn⟩, hClT⟩, hScT⟩, hLow⟩

def checkSipBoxedPipeCore : Bool :=
  let mOpt := sipBoxedOptCore
  let T := closeOver "l_sipRoundV1___boxed" mOpt
  let sub := subOf mOpt T
  let sc := scSubMod sub ["l_sipRoundV1"]
  checkSipBoxedPipeAux m0Pipe' mOpt sub sc T

private theorem sipBoxed_pipe_core : checkSipBoxedPipeCore = true := by
  decide +kernel

private theorem sipBoxed_pipe_once :
    checkSipBoxedPipeAux m0Pipe' sipBoxedOptMod sipBoxedSubMod sipBoxedScMod sipBoxedT = true := by
  have h : checkSipBoxedPipeAux m0Pipe' sipBoxedOptCore
      (subOf sipBoxedOptCore (closeOver "l_sipRoundV1___boxed" sipBoxedOptCore))
      (scSubMod (subOf sipBoxedOptCore (closeOver "l_sipRoundV1___boxed" sipBoxedOptCore))
        ["l_sipRoundV1"])
      (closeOver "l_sipRoundV1___boxed" sipBoxedOptCore) = true := sipBoxed_pipe_core
  unfold sipBoxedSubMod sipBoxedScMod sipBoxedT
  rw [← sipBoxedOptCore_eq]
  exact h

private theorem sipBoxed_pipe_extra :
    (topoJ (scSubMod (subOf (optimizeModule m0Pipe').1
      (closeOver "l_sipRoundV1___boxed" (optimizeModule m0Pipe').1)) ["l_sipRoundV1"])).length = 1 ∧
    (match (optimizeModule m0Pipe').1.decls.find? (·.name == "l_sipRoundV1___boxed") with
     | some d => allocBudget d.body ≤ 4096 && (d.retTy == .obj)
     | none => false) = true :=
  extra_of_aux rfl rfl rfl rfl sipBoxed_pipe_once

theorem sipRoundV1Boxed_pipeLowerFnObjCallsOK :
    pipeLowerFnObjCallsOK emptyExtSig m0Pipe'
      ["l_sipRoundV1___boxed", "l_sipRoundV1", "l_rotl64Sip"]
      "l_sipRoundV1___boxed" ["l_sipRoundV1"] .x86_64 = true :=
  pipeLowerFnObjCallsOK_of_aux rfl rfl rfl rfl sipBoxedScMod_okSc_eq sipBoxed_pipe_once

private theorem obsClosed_denote_node (t : Nat) (scs : List (ScalarTy × BitVec 64)) :
    ObsClosed [] (fun v h => denote h v = some (.node t [] scs)) := by
  intro v1 h1 v2 h2 hE hQ
  simp only [ObsEquiv, observe, List.map_nil, Prod.mk.injEq, and_true] at hE
  rw [← hE]
  exact hQ

private theorem m0Pipe_boxed_omni (v0 v1 : UInt64) :
    OmniEval (progOf (fun _ _ _ _ => False) m0Pipe') twoBoxedDistinctEnv []
      (twoBoxedHeap v0.toBitVec v1.toBitVec) sipRoundV1BoxedDecl.body
      (fun v h => denote h v = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)])) := by
  have h1 : OmniEval (progOf (fun _ _ _ _ => False) m0Pipe')
      (twoWordEnv 0 1 v0.toBitVec v1.toBitVec) [] { cells := [], nextAddr := 2 }
      sipRoundV1Decl.body
      (fun v h => v = .word .i64 (sipRoundV1Spec v0 v1).toBitVec ∧ h = { cells := [], nextAddr := 2 }) :=
    sipRoundV1_omni (prog := progOf (fun _ _ _ _ => False) m0Pipe')
      (by rfl) { cells := [], nextAddr := 2 } v0 v1
  have h2 := boxedTwoI64Body_omni_distinct v0.toBitVec v1.toBitVec (sipRoundV1Spec v0 v1).toBitVec
    (prog := progOf (fun _ _ _ _ => False) m0Pipe')
    (callee := "l_sipRoundV1")
    (d := { sipRoundV1Decl with recursive := true })
    rfl (Or.inl rfl) h1
  exact OmniEval.mono h2 (fun _ _ hh => hh.2.2)

/-- Non-vacuous concrete instantiation of `pipeline_lower_sim_fn_obj_calls_mem` on `m0Pipe'` at
    `.x86_64`: runs `optimizeModule m0Pipe'` → `closeOver "l_sipRoundV1___boxed"` →
    `lowerModuleChecked _ .x86_64` and proves universal `ByteMem` (`HeapMemS`) correctness for all
    `2^128` `(v0, v1 : UInt64)` pairs under any `ObjShims oracle`. -/
theorem sipRoundV1Boxed_pipeline_bytemem_correct :
    ∀ {oracle : Oracle}, ObjShims oracle →
      ∃ ll fnBoxed,
        lowerModuleChecked (subOf (optimizeModule m0Pipe').1
          (closeOver "l_sipRoundV1___boxed" (optimizeModule m0Pipe').1)) .x86_64 = some ll ∧
        ll.fns.find? (·.name == "l_sipRoundV1___boxed") = some fnBoxed ∧
        ∀ (v0 v1 : UInt64) (φ : AddrMap) (mem : ByteMem)
          (globals : List (GlobalSym × BitVec 64)) (p0 p1 : LLVMVal),
          let h0 := twoBoxedHeap v0.toBitVec v1.toBitVec
          VRel φ .obj (.ptr 0) p0 →
          VRel φ .obj (.ptr 1) p1 →
          HeapMemS φ h0 mem →
          HInv h0 →
          mem.nextAlloc + 4096 < 2 ^ 63 →
          ∀ (k : Nat), 16384 ≤ k →
            ∃ entry σ lv mem' v' h' φ',
              fnBoxed.blocks = [entry] ∧
              bindArgs { mem := mem, globals := globals } fnBoxed.params [p0, p1] = some σ ∧
              (∀ j, execBlockBy (RC oracle ll k) fnBoxed (j + 1) σ entry =
                .returned (some lv) mem') ∧
              denote h' v' = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)]) ∧
              VRel φ' .obj v' lv ∧
              HeapMemS φ' h' mem' := by
  intro oracle hS
  obtain ⟨ll, hl, hSim⟩ :=
    pipeline_lower_sim_fn_obj_calls_mem
      (ext := fun _ _ _ _ => False) (extSig := emptyExtSig) (m := m0Pipe')
      ["l_sipRoundV1___boxed", "l_sipRoundV1", "l_rotl64Sip"]
      "l_sipRoundV1___boxed" ["l_sipRoundV1"] .x86_64
      LeanNative.Proofs.Passes.UnboxSim.extRename_false
      LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
      (fun _ _ _ _ _ hF _ => hF.elim)
      (fun _ _ _ _ _ _ hF _ => hF.elim)
      sipRoundV1Boxed_pipeLowerFnObjCallsOK hS
  have hfind0 : m0Pipe'.decls.find? (·.name == "l_sipRoundV1___boxed") = some sipRoundV1BoxedDecl := rfl
  have hAdm0 := twoBoxedWordAdmission "l_sipRoundV1___boxed" (0 : UInt64).toBitVec (0 : UInt64).toBitVec
  have hV0' : ValsBelow [.ptr 0, .ptr 1] (twoBoxedHeap (0 : UInt64).toBitVec (0 : UInt64).toBitVec).nextAddr := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, Val.ptr.injEq] at hc
    show c < 2
    rcases hc with rfl | rfl <;> decide
  obtain ⟨d0', fnBoxed, hd0', -, hllFn, -⟩ :=
    hSim sipRoundV1BoxedDecl [] twoBoxedDistinctEnv (twoBoxedHeap (0 : UInt64).toBitVec (0 : UInt64).toBitVec)
      (fun v h => denote h v = some (.node 0 [] [(.i64, (sipRoundV1Spec 0 0).toBitVec)]))
      [.ptr 0, .ptr 1] [.ptr 0#64, .ptr 0#64] (fun _ => 0)
      hfind0 hAdm0 (obsClosed_denote_node 0 [(.i64, (sipRoundV1Spec 0 0).toBitVec)])
      rfl ⟨⟨0#64, rfl, rfl⟩, ⟨0#64, rfl, rfl⟩, trivial⟩ hV0' (m0Pipe_boxed_omni 0 0)
  refine ⟨ll, fnBoxed, hl, hllFn, ?_⟩
  intro v0 v1 φ mem globals p0 p1 _h0 hV0 hV1 hHM hInv hBud k hk
  have hAdm := twoBoxedWordAdmission "l_sipRoundV1___boxed" v0.toBitVec v1.toBitVec
  have hTys : TysO φ (sipRoundV1BoxedDecl.params.map (·.ty)) [.ptr 0, .ptr 1] [p0, p1] := by
    have hmap : sipRoundV1BoxedDecl.params.map (·.ty) = [.obj, .obj] := rfl
    rw [hmap]; exact ⟨hV0, hV1, trivial⟩
  have hVb : ValsBelow [.ptr 0, .ptr 1] (twoBoxedHeap v0.toBitVec v1.toBitVec).nextAddr := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, Val.ptr.injEq] at hc
    show c < 2
    rcases hc with rfl | rfl <;> decide
  obtain ⟨d', llfn', hd', -, hll', hRun⟩ :=
    hSim sipRoundV1BoxedDecl [] twoBoxedDistinctEnv (twoBoxedHeap v0.toBitVec v1.toBitVec)
      (fun v h => denote h v = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)]))
      [.ptr 0, .ptr 1] [p0, p1] φ
      hfind0 hAdm (obsClosed_denote_node 0 [(.i64, (sipRoundV1Spec v0 v1).toBitVec)])
      rfl hTys hVb (m0Pipe_boxed_omni v0 v1)
  rw [hllFn] at hll'
  injection hll' with hfnEq
  subst hfnEq
  have hEx := sipBoxed_pipe_extra
  have hTopo : 4097 * (topoJ (scSubMod (subOf (optimizeModule m0Pipe').1
      (closeOver "l_sipRoundV1___boxed" (optimizeModule m0Pipe').1)) ["l_sipRoundV1"])).length ≤ k := by
    rw [hEx.1]
    exact Nat.le_trans (by decide : 4097 * 1 ≤ 16384) hk
  have hBudRet : allocBudget d'.body ≤ 4096 ∧ d'.retTy = .obj := by
    have h2 := hEx.2
    rw [hd'] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    exact h2
  have hBud' : mem.nextAlloc + allocBudget d'.body < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hBudRet.1 mem.nextAlloc) hBud
  obtain ⟨entry, σ, lv, mem', v', ty, h', φ', hbl, hbind, hexec, hQ, hVRel, hHM', hTy⟩ :=
    hRun k mem globals hTopo hHM hInv hBud'
  have hTyObj : ty = .obj := by
    rw [hBudRet.2] at hTy
    cases ty with
    | obj => rfl
    | scalar s => cases s <;> simp [llvmTypeOfLNIR, intWidthOfScalar] at hTy
    | unit => simp [llvmTypeOfLNIR] at hTy
  subst hTyObj
  exact ⟨entry, σ, lv, mem', v', h', φ', hbl, hbind, hexec, hQ, hVRel, hHM'⟩

end LeanNative.Proofs.Continuity
