import LeanNative.Proofs.Ingest.IngestSoundFinal
import LeanNative.Proofs.Ingest.IngestSoundWitness
import LeanNative.Proofs.IngestAndLoweringProofs
import LeanNative.Proofs.Continuity.EmitContinuity
import LeanNative.Proofs.Continuity.TwoWordAdmission

/-!
# `.impure` LCNF -> emitted & parsed LLVM IR continuity (`IngestEmitContinuity`)

Composes Track C's `IngestSoundFinal.ingest_sound_final` (`.impure` `LCNFEval` -> `LNIR0`
`OmniEval` on the ingested module) directly with `EmitContinuity.pipeline_emit_llvm_sim_fn`
(`optimizeModule` -> `BuildExe.closeNativeCone` `selected` ->
`ExtAttrs.emitModuleLLVMExtAttr?` -> `LLVMAst.parseModule` -> `LLVMAst.execFn`).

1. `lcnf_pipeline_emit_llvm_sim_fn`: universal composition for any `.impure` program in the
   Track C fragment and any declaration lowered to the raw module emitted by `pipeEmitFnOK`.
2. `inc64_lcnf_emitted_end_to_end`: non-vacuous universal `2^64` instance on
   `sampleImpureAddOneLCNF` (`"l_inc64"`): `LCNFEval` on `x` -> parsed `.ll` `execFn`
   returns `x + 1`.
3. `del_lcnf_rejected_both`: shallow deletion (`Code.del`) is rejected by
   `LCNFIngest.lowerImpureCode` for every fuel and context (and, in `LCNFEvalWit`, is outside
   `DeclInFragment`), reconciling `#259`.
-/

namespace LeanNative.Proofs.Continuity

open Lean (FVarId)
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs
open LeanNative.Semantics.LCNFImpure
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.ExtAttrs
open LeanNative.Transform
open LeanNative.Proofs.Ingest
open LeanNative.Proofs.Ingest.LCNFEvalWit
open LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlOwn

/-! ## 1. Universal composition -/

/-- **Universal `.impure` LCNF -> parsed emitted LLVM IR continuity.**
    For any `.impure` program in the Track C fragment and any declaration lowered to the raw
    module `raw` that passes `pipeEmitFnOK`, an `LCNFEval` run on conforming inputs and a
    conforming bind yields a parsed `llEmit` whose `execFn` returns a conforming value with the
    declared return class. -/
theorem lcnf_pipeline_emit_llvm_sim_fn
    {lp : LProg} {ext : ExtOracle} {extSig : Sig}
    (pkgPfx filePath : String) (raw : Module)
    (callees : List (Lean.Name × CalleeInfo))
    (fb : List (String × String)) (S : List String) (fn : String) (arch : TargetArch)
    (hP : ProgInFragment lp callees = true)
    (hPF : progSimFrag lp callees = true)
    (hX : ExtResultsConform callees lp.extCall)
    (hO : OracleAgree callees lp.extCall (progOf ext raw).extCall)
    (hShim : ShimAgree (progOf ext raw))
    (hm : ingestDecls pkgPfx callees lp.decls = .ok raw.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    (hRen : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hNorm : ∀ m, ExtNorm (progOf ext m))
    (hOwn : ExtOwnSig extSig ext)
    (hDet : ∀ m, ExternDet (progOf ext m))
    (hOK : pipeEmitFnOK extSig filePath raw fb S fn arch = true) :
    arch ≠ .hostUnknown ∧
    ∃ llText llSel llEmit,
      emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧
      lowerModuleChecked (selected filePath raw fb arch) arch = some llSel ∧
      parseModule llText = some llEmit ∧
      llEmit = annotateExtAttrs arch llSel ∧
      ∀ (dL : Lean.Compiler.LCNF.Decl .impure) (d : LNIR0.Decl)
        (code : Lean.Compiler.LCNF.Code .impure)
        (roots : List VarId) (ρ : LEnv) (h : Heap) (Q : Val → Heap → Prop)
        (vals : List Val) (args : List LLVMVal),
        dL ∈ lp.decls →
        lowerImpureDecl dL pkgPfx 16384 callees = .ok d →
        raw.decls.find? (·.name == fn) = some d →
        dL.value = .code code →
        InputsConform dL vals h →
        bindL? dL.params.toList vals [] = some ρ →
        (∀ env, bindParamList d.params vals [] = some env → pipeOwnAdm fn d.params roots env h) →
        ObsClosed roots Q →
        ArgsLL d.params vals args →
        ArgsNorm vals →
        LCNFEval lp ρ [] h code Q →
        ∃ d' fnEmit,
          (selected filePath raw fb arch).findDecl? fn = some d' ∧
          (optimizeModule raw).1.findDecl? fn = some d' ∧
          d'.params = d.params ∧
          llEmit.fns.find? (·.name == fn) = some fnEmit ∧
          ∀ k, 4097 * (topoJ (subOf (optimizeModule raw).1
              (closeOver fn (optimizeModule raw).1))).length + 4096 ≤ k →
            ∃ lv v ty,
              execFn llEmit fnEmit args (k + 1) = .returned (some lv) ∧
              Q v h ∧ ValLL ty v lv ∧
              llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  obtain ⟨hArch, llText, llSel, llEmit, hEmit, hlSel, hParse, hEq, H⟩ :=
    pipeline_emit_llvm_sim_fn (ext := ext) filePath raw fb S fn arch hRen hNorm hOwn hDet hOK
  refine ⟨hArch, llText, llSel, llEmit, hEmit, hlSel, hParse, hEq, ?_⟩
  intro dL d code roots ρ h Q vals args hd hlow hdRaw hcode hI hbind hAdm hObs hArgsLL hArgsN hEv
  obtain ⟨envN, hbindN, hOmni, _⟩ :=
    ingest_sound_final hP hPF hX hO hShim hm hs hd hlow hcode hI hbind hEv
  exact H d roots envN h Q vals args hdRaw (hAdm envN hbindN) hObs hbindN hArgsLL hArgsN hOmni

/-! ## 2. The single-declaration `inc64` instance -/

/-- The witness declaration `sampleImpureAddOneLCNF` lowered **at its concrete mangled name**
    `"l_inc64"`. The Track C witness lowers `inc64` under the empty prefix to this exact
    declaration (`IngestSoundWitness.mangle_inc64`). Keeping the literal name here makes every
    `find?`/`decide`/kernel check close without unfolding `Name.mangle`. -/
private def inc64Decl : LNIR0.Decl :=
  { name := "l_inc64"
    params := [{ id := 0, name := (`x).toString, ty := .scalar .i64, borrow := false }]
    retTy := .scalar .i64
    body :=
      .letLit 1 (.scalar .i64) (.word .i64 1#64)
        (.letOp 2 (.scalar .i64) (.add .i64) [0, 1] (.ret 2))
    recursive := false }

private theorem inc64Decl_params :
    inc64Decl.params = [{ id := 0, name := (`x).toString, ty := .scalar .i64, borrow := false }] := rfl

/-- The raw `LNIR0.Module` holding the producer's mangled `"l_inc64"`. -/
private def inc64Module : Module :=
  { moduleName := "inc64_wit"
    decls := [inc64Decl]
    externSigs := []
    constReads := [] }

private theorem inc64Decl_eq_lowered : loweredInc64Expected = inc64Decl := by
  have hm : mangleDeclName "" `inc64 = "l_inc64" := IngestSoundWitness.mangle_inc64
  unfold loweredInc64Expected inc64Decl
  rw [hm]

private theorem inc64_lower_eq :
    lowerImpureDecl sampleImpureAddOneLCNF "" 16384 IngestSoundWitness.callees = .ok inc64Decl := by
  have h := sampleImpureAddOneLCNF_lowers_1to1
  unfold lowerImpureDecl at h ⊢
  rw [inc64Decl_eq_lowered] at h
  exact h

private theorem inc64_ingest_eq :
    ingestDecls "" IngestSoundWitness.callees [sampleImpureAddOneLCNF] = .ok [inc64Decl] := by
  unfold ingestDecls
  have hp : (sampleImpureAddOneLCNF.params.isEmpty) = false := rfl
  simp only [List.filter_cons, List.filter_nil, hp, Bool.not_false,
    ↓reduceIte, List.mapM_cons, List.mapM_nil, inc64_lower_eq]
  rfl

/-- The Track C witness program `{ inc64 }` (the producer's `lp` restricted to `inc64`). -/
private def inc64Lp : LProg :=
  { decls := [sampleImpureAddOneLCNF], extCall := fun _ _ _ _ => False }

set_option maxHeartbeats 2000000 in
private theorem inc64_fastOK :
    fastPipeEmitFnOK (fun _ _ => ([], false)) inc64Module [] ["l_inc64"] "l_inc64" .x86_64 = true := by
  decide +kernel

private theorem inc64_pipeOK :
    pipeEmitFnOK (fun _ _ => ([], false)) "inc64_wit" inc64Module [] ["l_inc64"] "l_inc64"
        .x86_64 = true :=
  pipeEmitFnOK_of_fast (extSig := fun _ _ => ([], false)) "inc64_wit" inc64_fastOK

private def inc64Ext : ExtOracle := fun _ _ _ _ => False

private theorem inc64_body_calls :
    collectCalleeNames 16384 (LCNFEvalWit.inc64BodyWith ``UInt64.add) = [``UInt64.add] := rfl

/-- The `UInt64.add` intrinsic is a scalar primitive (`matchScalarPrimOp?` is `some`). -/
private theorem inc64_add_is_prim :
    (matchScalarPrimOp? ``UInt64.add).isSome = true := rfl

/-- The structural shape of `sampleImpureAddOneLCNF`'s body (same as `LCNFEvalWit.inc64BodyWith`,
    written with literal names so nothing private must be referenced). -/
private def inc64Body : Lean.Compiler.LCNF.Code .impure :=
  .let { fvarId := { name := `c1 }, binderName := `one, type := Lean.mkConst `UInt64,
         value := .lit (.uint64 1) }
    (.let { fvarId := { name := `r2 }, binderName := `res, type := Lean.mkConst `UInt64,
            value := .fap ``UInt64.add #[.fvar { name := `x0 }, .fvar { name := `c1 }] }
      (.return { name := `r2 }))

private theorem inc64Body_eq : inc64Body = LCNFEvalWit.inc64BodyWith ``UInt64.add := rfl

private theorem inc64_value_body :
    sampleImpureAddOneLCNF.value = .code inc64Body := by
  rw [inc64Body_eq]
  exact LCNFEvalWit.inc64_value.symm

/-- `callsAux` on the `inc64` body succeeds for every declaration list / callee table. -/
private theorem callsAux_inc64 (decls : List (Lean.Compiler.LCNF.Decl .impure))
    (callees : List (Lean.Name × CalleeInfo)) :
    callsAux decls callees 16384
      (bindCls sampleImpureAddOneLCNF.params.toList [.word .i64] [])
      inc64Body = true := by
  rw [inc64Body_eq]
  unfold LCNFEvalWit.inc64BodyWith
  simp only [callsAux, letCallsOK, callOK, inc64_add_is_prim, ↓reduceIte]
  rfl

/-- `inc64Lp` is in the Track C fragment (`ProgInFragment`): `sampleImpureAddOneLCNF` is in
    `DeclInFragment` (`LCNFEvalWit.inc64_inFragment`), its only call target `UInt64.add` is a
    scalar intrinsic, and its class check is independent of the declaration list. -/
private theorem inc64_progInFrag :
    ProgInFragment inc64Lp IngestSoundWitness.callees = true := by
  classical
  rw [ProgInFragment_iff]
  intro d hd
  have hdv : d = sampleImpureAddOneLCNF := by
    simp only [inc64Lp, List.mem_singleton] at hd
    exact hd
  subst hdv
  refine ⟨LCNFEvalWit.inc64_inFragment, ?_, ?_⟩
  · unfold CalleesCovered
    rw [LCNFEvalWit.inc64_value]
    unfold LCNFEvalWit.inc64BodyWith
    simp only [collectCalleeNames]
    have hcb : calleeCoveredB inc64Lp.decls IngestSoundWitness.callees ``UInt64.add = true := by
      unfold calleeCoveredB
      rw [inc64_add_is_prim]
      rfl
    exact hcb
  · unfold declCallsOK
    rw [LCNFEvalWit.inc64_value]
    have hcls : paramCls? sampleImpureAddOneLCNF.params.toList = some [.word .i64] := rfl
    rw [hcls]
    exact callsAux_inc64 inc64Lp.decls IngestSoundWitness.callees

/-- The witness `sampleImpureAddOneLCNF` with the Track C callee table is in the simulation
    fragment predicate (`progSimFrag`). -/
private theorem inc64_progSimFrag :
    progSimFrag inc64Lp IngestSoundWitness.callees = true := by
  unfold progSimFrag
  simp only [inc64Lp, List.all_cons, List.all_nil, Bool.and_true]
  have hnp : sampleImpureAddOneLCNF.params.toList.all (fun p => notVoidTy p.type) = true := rfl
  rw [hnp]
  rw [LCNFEvalWit.inc64_value]
  unfold LCNFEvalWit.inc64BodyWith
  have hU : notVoidTy (Lean.mkConst `UInt64) = true := rfl
  simp only [simFrag, Bool.true_and, inc64_add_is_prim, Bool.and_true]
  rfl

/-- The witness `sampleImpureAddOneLCNF` with the Track C callee table is in both fragment
    predicates (`ProgInFragment` and `progSimFrag`). -/
private theorem inc64_frag_bundle :
    ProgInFragment inc64Lp IngestSoundWitness.callees = true ∧
    progSimFrag inc64Lp IngestSoundWitness.callees = true :=
  ⟨inc64_progInFrag, inc64_progSimFrag⟩

/-- `MangleInjective "" [inc64] callees` for the Track C callee table. -/
private theorem inc64_mangle :
    MangleInjective "" (inc64Lp.decls.map (·.name)) IngestSoundWitness.callees = true := by
  have hnames :
      (inc64Lp.decls.map (·.name)).map (mangleDeclName "") = ["l_inc64"] := by
    show ([sampleImpureAddOneLCNF].map (·.name)).map (mangleDeclName "") = ["l_inc64"]
    simp [sampleImpureAddOneLCNF, IngestSoundWitness.mangle_inc64]
  unfold MangleInjective
  simp only [hnames, IngestSoundWitness.callees, List.all_cons, List.all_nil,
    List.contains_cons, List.contains_nil, Bool.and_true]
  simp only [IngestSoundWitness.extInfo]
  decide

/-! ## 3. `inc64` admission, run, and output extraction -/

/-- Entry admission for `inc64` on `{}` with the `x : BitVec 64` argument. -/
private theorem inc64_adm (x : BitVec 64) :
    bindParamList inc64Decl.params [.word .i64 x] [] =
      some (VarEnv.bind [] 0 (.word .i64 x)) ∧
    pipeOwnAdm "l_inc64" inc64Decl.params [] (VarEnv.bind [] 0 (.word .i64 x)) {} ∧
    ArgsLL inc64Decl.params [.word .i64 x] [.bits .i64 x] ∧
    ArgsNorm [.word .i64 x] := by
  classical
  let env : VarEnv := VarEnv.bind [] 0 (.word .i64 x)
  have hlook : env.lookup? 0 = some (.word .i64 x) := by
    simp [env, VarEnv.bind, VarEnv.lookup?]
  have hlook_ne (i : VarId) (hi : i ≠ 0) : env.lookup? i = none := by
    have hb : (0 == i) = false := beq_false_of_ne (Ne.symm hi)
    simp [env, VarEnv.bind, VarEnv.lookup?, List.find?, hb]
  have hnoPtr : ∀ i a, env.lookup? i ≠ some (.ptr a) := by
    intro i a h
    by_cases hi : i = 0
    · subst hi; rw [hlook] at h; simp only [Option.some.injEq] at h; cases h
    · rw [hlook_ne i hi] at h; simp at h
  have hwf : HeapWF ({} : Heap) := callAdm_empty.1.1
  have hbounded : ∀ i a, env.lookup? i = some (.ptr a) → a < ({} : Heap).nextAddr :=
    fun i a h => (hnoPtr i a h).elim
  have hnorm : EnvNorm env := by
    apply LeanNative.Proofs.Passes.ValNorm.bind_norm
    · simp [EnvNorm]
    · exact LeanNative.Proofs.Passes.AiPccJoinProofs.i64_clamp x
  have hown : ownAdm "l_inc64" inc64Decl.params [] env {} := by
    refine ⟨hwf, hbounded, by simp, [], ?_, by simp, ?_, ?_, ?_⟩
    · refine ⟨hwf.1, hwf.2.1, fun a => ?_⟩
      simp [ownedVals, inc64Decl, pc, refs, refsL, rcOf, Heap.lookup?]
    · intro p hp hty
      simp only [inc64Decl, List.mem_singleton] at hp
      subst hp
      simp at hty
    · intro p hp hty a hv
      simp only [inc64Decl, List.mem_singleton] at hp
      subst hp
      rw [hlook] at hv
      simp only [Option.some.injEq] at hv; cases hv
    · intro p hp hty
      simp only [inc64Decl, List.mem_singleton] at hp
      subst hp
      simp at hty
  have hshaped : HeapShaped ({} : Heap) := callAdm_empty.2.1
  have hcall : callAdm "l_inc64" inc64Decl.params [] env {} := by
    refine ⟨hown, hshaped, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ 0 := by
        intro e; subst e; exact hi (by simp [inc64Decl])
      exact hlook_ne i hne
    · intro p hp
      simp only [inc64Decl, List.mem_singleton] at hp
      subst hp
      rw [hlook]
      exact (fun h => by cases h)
  have hunbox : LeanNative.Proofs.Passes.UnboxSim.unboxAdm "l_inc64" inc64Decl.params [] env {} := by
    refine ⟨hwf, hbounded, by simp, hnorm, by simp [HeapNorm]⟩
  refine ⟨rfl, ⟨hcall, hunbox⟩, ?_, ?_⟩
  · refine ⟨?_, trivial⟩
    unfold ValLL
    refine ⟨rfl, ?_⟩
    simp only [intWidthOfScalar, IntWidth.bits, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact LeanNative.Proofs.Passes.AiPccJoinProofs.i64_clamp x

set_option maxHeartbeats 2000000 in
private theorem inc64_omni (x : BitVec 64) :
    OmniEval (progOf inc64Ext inc64Module) (VarEnv.bind [] 0 (.word .i64 x)) [] ({} : Heap)
      inc64Decl.body (fun v _ => v = .word .i64 (x + 1#64)) := by
  refine OmniEval.letLit ?_
  refine OmniEval.letOp (v := .word .i64 (x + 1#64))
    (argVals := [.word .i64 x, .word .i64 1#64]) ?_ ?_ ?_
  · rfl
  · simp [evalPrimOp, LeanNative.Proofs.Passes.AiPccJoinProofs.i64_clamp]
  · refine OmniEval.ret ?_ rfl rfl
    simp [VarEnv.bind, VarEnv.lookup?]


set_option maxHeartbeats 4000000 in
private theorem inc64_topoJ_le (k : Nat) (hk : 8193 ≤ k) :
    4097 * (topoJ (subOf (optimizeModule inc64Module).1
      (closeOver "l_inc64" (optimizeModule inc64Module).1))).length + 4096 ≤ k := by
  have hBound : 4097 * (topoJ (subOf (optimizeModule inc64Module).1
      (closeOver "l_inc64" (optimizeModule inc64Module).1))).length + 4096 ≤ 8193 := by
    rw [← optimizeModuleCore_eq]
    decide +kernel
  omega

/-- The maximally permissive `LNIR0` oracle, used only to instantiate the universal
    `lcnf_pipeline_emit_llvm_sim_fn`. The conclusion of `inc64_lcnf_emitted_end_to_end` does not
    mention `ext`, and `inc64Lp` makes no `extCall` step on the LCNF side (`extCall := False`);
    every `extCall`-side hypothesis of `lcnf_pipeline_emit_llvm_sim_fn` (`ShimAgree`,
    `OracleAgree` (b)-(e), `ExtRename`, `ExtNorm`, `ExtOwnSig`, `ExternDet`) is universal over
    `extCall` outcomes and therefore holds for the `True` oracle. -/
private def inc64OpenExt : ExtOracle := fun _ _ _ _ => True

private theorem inc64_openExt_shim :
    ShimAgree (progOf inc64OpenExt inc64Module) where
  ext := by
    intro s hs
    show inc64Module.decls.find? (fun x => x.name == s) = none
    have hname : inc64Module.decls = [inc64Decl] := rfl
    rw [hname]
    unfold inc64Decl
    rcases hs with rfl | rfl | rfl | ⟨ty, sw, hsw⟩
    all_goals first
      | (simp only [List.find?_cons, List.find?_nil]; decide)
      | (rcases IngestSoundWitness.sset_sym hsw with rfl | rfl | rfl | rfl <;>
         (simp only [List.find?_cons, List.find?_nil]; decide))
  oset := by intro h h' a i v Qm _ _; unfold progOf inc64OpenExt; trivial
  uset := by intros; unfold progOf inc64OpenExt; trivial
  sset := by intros; unfold progOf inc64OpenExt; trivial
  setTag := by intro h h' a c Qm _ _; unfold progOf inc64OpenExt; trivial

private theorem inc64_openExt_oracleAgree :
    OracleAgree IngestSoundWitness.callees inc64Lp.extCall
      (progOf inc64OpenExt inc64Module).extCall := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f info hf args h Q hE
    exact hE.elim
  · intro h a i y Q _; trivial
  · intro h a i bv Q _; trivial
  · intro h a off s bv hs4 Q _; trivial
  · intro h a tag Q _; trivial

set_option maxHeartbeats 8000000 in
theorem inc64_lcnf_emitted_end_to_end :
    ∃ (raw : Module) (llText : String) (llEmit : LLVMModule) (fnEmit : LLVMFn),
      ingestDecls "" IngestSoundWitness.callees [sampleImpureAddOneLCNF] = .ok raw.decls ∧
      emitModuleLLVMExtAttr? (selected "inc64_wit" raw [] .x86_64) .x86_64 = some llText ∧
      parseModule llText = some llEmit ∧
      llEmit.fns.find? (·.name == "l_inc64") = some fnEmit ∧
      ∀ (x : BitVec 64) (k : Nat), 8193 ≤ k →
        execFn llEmit fnEmit [.bits .i64 x] (k + 1) = .returned (some (.bits .i64 (x + 1#64))) := by
  classical
  have hIngest : ingestDecls "" IngestSoundWitness.callees inc64Lp.decls = .ok inc64Module.decls := by
    have h1 := inc64_ingest_eq
    have h2 : inc64Module.decls = [inc64Decl] := rfl
    rw [h2]
    exact h1
  have hX : ExtResultsConform IngestSoundWitness.callees inc64Lp.extCall := by
    intro fn info ht args h Q hh hE
    exact hE.elim
  -- Instantiate the universal `.impure` LCNF -> emitted LLVM composition at the open oracle.
  obtain ⟨_, llText, _, llEmit, hEmit, _, hParse, _, H⟩ :=
    lcnf_pipeline_emit_llvm_sim_fn (ext := inc64OpenExt) (extSig := fun _ _ => ([], false))
      "" "inc64_wit" inc64Module IngestSoundWitness.callees [] ["l_inc64"] "l_inc64" .x86_64
      inc64_progInFrag inc64_progSimFrag hX inc64_openExt_oracleAgree inc64_openExt_shim
      hIngest inc64_mangle
      (by intro n₀ m; show ExtRename n₀ (progOf (fun _ _ _ _ => True) m); intro fn args args' hR hO ρ Q hE _ _; exact trivial)
      (by intro m; show ExtNorm (progOf (fun _ _ _ _ => True) m); intro fn args h Q hE _ _; exact trivial)
      (by intro fn args h Q R hE hC; exact trivial)
      (by intro m; show ExternDet (progOf (fun _ _ _ _ => True) m); intro fn args h Q1 Q2 hE1 hE2; exact trivial)
      inc64_pipeOK
  have hAt : ∀ (x : BitVec 64), ∃ fnEmit,
      llEmit.fns.find? (·.name == "l_inc64") = some fnEmit ∧
      ∀ k, 8193 ≤ k →
        ∃ lv, execFn llEmit fnEmit [.bits .i64 x] (k + 1) = .returned (some lv) ∧ lv = .bits .i64 (x + 1#64) := by
    intro x
    obtain ⟨_, fnEmit, _, _, _, hfn, hk⟩ :=
      H sampleImpureAddOneLCNF inc64Decl (LCNFEvalWit.inc64BodyWith ``UInt64.add) []
        [(({ name := `x0 } : Lean.FVarId), .word .i64 x)] {} (fun v _ => v = .word .i64 (x + 1#64))
        [.word .i64 x] [.bits .i64 x]
        (by simp [inc64Lp]) inc64_lower_eq rfl
        (LCNFEvalWit.inc64_value) (IngestSoundWitness.wit_inputs_inc64 x)
        (LCNFEvalWit.inc64_bind x) (fun env hbind => by have h1 := (inc64_adm x).1; rw [h1] at hbind; cases hbind; exact (inc64_adm x).2.1)
        (LeanNative.Proofs.Passes.AiPccJoinProofs.obsClosed_word (x + 1#64))
        (inc64_adm x).2.2.1 (inc64_adm x).2.2.2
        (LCNFEval.mono (LCNFEvalWit.inc64_lcnfEval inc64Lp x {}) fun v h' hq => hq.1)
    refine ⟨fnEmit, hfn, ?_⟩
    intro k hk'
    obtain ⟨lv, v, ty, hx, hq, hvl, hty⟩ := hk k (inc64_topoJ_le k hk')
    refine ⟨lv, hx, ?_⟩
    subst hq
    cases ty with
    | scalar s =>
      obtain ⟨rfl, rfl⟩ := hvl
      simp only [intWidthOfScalar, IntWidth.bits, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | obj => simp [ValLL] at hvl
    | unit => simp [ValLL] at hvl
  obtain ⟨fnEmit, hfn, hrun⟩ := hAt 0
  refine ⟨inc64Module, llText, llEmit, fnEmit, hIngest, hEmit, hParse, hfn, ?_⟩
  intro x k hk'
  obtain ⟨fnEmit', hfn', hrun'⟩ := hAt x
  rw [hfn] at hfn'
  cases hfn'
  obtain ⟨lv, hexec, hlv⟩ := hrun' k hk'
  rw [hlv] at hexec
  exact hexec

/-- Shallow deletion (`Code.del`) is rejected BOTH by `LCNFIngest.lowerImpureCode` (`.isOk = false`)
    and by `LCNFImpure.inFragAux` (`false`), for every fuel, context and live-variable list;
    reconciling `#259`. -/
theorem del_lcnf_rejected_both (fv : Lean.FVarId) (k : Lean.Compiler.LCNF.Code .impure)
    (fuel : Nat) (ctx : IngestCtx) (live : List Lean.FVarId) :
    (lowerImpureCode (fuel + 1) ctx (.del fv k)).isOk = false ∧
    inFragAux (fuel + 1) live (.del fv k) = false :=
  ⟨rfl, rfl⟩

/-- Re-export of the witness declaration under the continuity namespace so the spec lock's
    opened namespaces resolve it. -/
abbrev sampleImpureAddOneLCNF : Lean.Compiler.LCNF.Decl .impure :=
  LeanNative.Proofs.sampleImpureAddOneLCNF

end LeanNative.Proofs.Continuity
