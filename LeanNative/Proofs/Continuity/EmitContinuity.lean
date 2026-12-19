import LeanNative.Proofs.Continuity.SelectionAndLookup
import LeanNative.Proofs.Continuity.AttrContinuity
import LeanNative.Proofs.Lowering.PipeLowerJP
import LeanNative.Proofs.IngestAndLoweringProofs
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs

/-!
# End-to-End Production Hybrid Selection & Emitted LLVM Continuity (`EmitContinuity`)

Closes the model-to-production gap between:
* `PipeLowerJP` (`lowerModuleFrag (subOf (optimizeModule raw).1 T) = some llSub`), which lowers
  only the isolated callee-closure submodule `subOf` with `externSigs := []`, and
* Production `BuildExe` + `ExtAttrs`:
  `selected filePath raw fb arch` (`BuildExe.closeNativeCone`) →
  `ExtAttrs.emitModuleLLVMExtAttr?` →
  emitted `.lnir.ll` text →
  `LLVMAst.parseModule` →
  `LLVMAst.execFn`.

Main theorems:
1. `lowerDeclToFn_sigSwap`: when `L1` and `L2` agree (`some`-to-`some`) on every callee satisfying
   `P`, any declaration `d` with `jCode cl tp [] d.body = true` and `rcodeJ P d.body = true` lowers
   to the exact same `(fn, exts)` under `(L1, E1)` and `(L2, E2)`, and every `.call` instruction in
   `fn.blocks` targets a callee satisfying `P` (`FnCallsIn P fn = true`).
2. `superset_execFn_eq`: under `reachableGuard`, `closedBJ`, and `callModJOK`, every declaration in
   `T` lowers identically in `subOf (optimizeModule raw).1 T` and in `selected filePath raw fb arch`,
   and `execFn llSel fn args fuel oracle = execFn llSub fn args fuel oracle` for all arguments,
   fuels, and external oracles.
3. `pipeline_emit_llvm_sim_decl` / `pipeline_emit_llvm_sim_fn`: composes raw `LNIR0` `OmniEval`,
   `optimizeModule`, `BuildExe.closeNativeCone` (`selected`), `ExtAttrs.emitModuleLLVMExtAttr?`,
   and `LLVMAst.parseModule` down to `LLVMAst.execFn` on the parsed emitted LLVM module.
4. `pipeEmitFnOK_of_fast`: sound single-roundtrip kernel-reduction accelerator avoiding redundant
   call-by-name `parseModule` re-evaluations while proving the unmodified `pipeEmitFnOK`.
5. Two-sided hybrid witness (`jpHybridWitModule`): whole-module `lowerModuleChecked` fails because
   of an unlowerable sibling declaration, `BuildExe.closeNativeCone` drops the sibling and retains
   the `.jp`/`.jmp`-inlined function `"twice"`, `pipeEmitFnOK` rejects the dropped sibling (`false`)
   and accepts `"twice"` (`true`), and the parsed emitted LLVM text evaluates `"twice"` on both
   `0 ↦ 11` and `5 ↦ 17`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.ExtAttrs
open LeanNative.Driver.BuildExe
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Lowering.LowerSim

/-! ## 1. Call-closure instruction invariant & module-restriction `execFn` congruence -/

/-- True iff an instruction either is not `.call` or targets a callee satisfying `P`. -/
def InstrCallsIn (P : String → Bool) : LLVMInstr → Bool
  | .call _ _ callee _ _ _ _ => P callee
  | _ => true

/-- True iff every instruction in `b.body` targets only callees satisfying `P`. -/
def BlockCallsIn (P : String → Bool) (b : LLVMBlock) : Bool :=
  b.body.all (InstrCallsIn P)

/-- True iff every basic block of `fn` targets only callees satisfying `P`. -/
def FnCallsIn (P : String → Bool) (fn : LLVMFn) : Bool :=
  fn.blocks.all (BlockCallsIn P)

theorem stepInstrBy_congr_on {P : String → Bool} {R1 R2 : RunCall}
    (hR : ∀ st dst cc rty sym avs, P sym = true → R1 st dst cc rty sym avs = R2 st dst cc rty sym avs)
    (st : ExecState) (ins : LLVMInstr) (hP : InstrCallsIn P ins = true) :
    stepInstrBy R1 st ins = stepInstrBy R2 st ins := by
  cases ins <;> try rfl
  simp only [InstrCallsIn] at hP
  exact hR _ _ _ _ _ _ hP

theorem execInstrsBy_congr_on {P : String → Bool} {R1 R2 : RunCall}
    (hR : ∀ st dst cc rty sym avs, P sym = true → R1 st dst cc rty sym avs = R2 st dst cc rty sym avs) :
    ∀ (is : List LLVMInstr) (st : ExecState),
      is.all (InstrCallsIn P) = true →
      execInstrsBy R1 st is = execInstrsBy R2 st is
  | [], _, _ => rfl
  | i :: rest, st, hP => by
    simp only [List.all_cons, Bool.and_eq_true] at hP
    simp only [execInstrsBy, stepInstrBy_congr_on hR st i hP.1]
    cases stepInstrBy R2 st i with
    | inl _ => rfl
    | inr st' => exact execInstrsBy_congr_on hR rest st' hP.2

theorem execBlockBy_congr_on {P : String → Bool} {R1 R2 : RunCall}
    (hR : ∀ st dst cc rty sym avs, P sym = true → R1 st dst cc rty sym avs = R2 st dst cc rty sym avs)
    {fn : LLVMFn} (hFn : FnCallsIn P fn = true) :
    ∀ (bFuel : Nat) (st : ExecState) (blk : LLVMBlock),
      blk ∈ fn.blocks →
      execBlockBy R1 fn bFuel st blk = execBlockBy R2 fn bFuel st blk
  | 0, _, _, _ => rfl
  | k + 1, st, blk, hmem => by
    have hBlk : blk.body.all (InstrCallsIn P) = true := List.all_eq_true.mp hFn blk hmem
    have hIns := execInstrsBy_congr_on hR blk.body
      (commitPhis st (evalPhis st st.prevBlock blk.phis)) hBlk
    rw [execBlockBy, execBlockBy]
    dsimp only
    rw [hIns]
    cases execInstrsBy R2 (commitPhis st (evalPhis st st.prevBlock blk.phis)) blk.body with
    | inl out =>
      cases out <;> rfl
    | inr st' =>
      dsimp only
      cases blk.term with
      | ret r =>
        cases r <;> rfl
      | unreachable => rfl
      | br lbl =>
        dsimp only
        cases hfb : findBlock fn lbl with
        | none => rfl
        | some next =>
          exact execBlockBy_congr_on hR hFn k _ next (List.mem_of_find?_eq_some hfb)
      | condBr condOp tLbl eLbl =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · rename_i next hfb
            exact execBlockBy_congr_on hR hFn k _ next (List.mem_of_find?_eq_some hfb)
        · rfl
      | switch w scrutOp defLbl cases =>
        dsimp only
        split
        · rfl
        · split
          · split
            · rfl
            · rename_i next hfb
              exact execBlockBy_congr_on hR hFn k _ next (List.mem_of_find?_eq_some hfb)
          · rfl
        · rfl

theorem runCallWith_congr_on {P : String → Bool} {m1 m2 : LLVMModule}
    (hAgree : ∀ sym, P sym = true →
      m1.fns.find? (·.name == sym) = m2.fns.find? (·.name == sym) ∧
      ∀ fn, m2.fns.find? (·.name == sym) = some fn → FnCallsIn P fn = true)
    (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult) :
    ∀ (fuel : Nat) (st : ExecState) (dst : Option RegName) (cc : CallingConv)
      (rty : LLVMType) (sym : GlobalSym) (avs : List LLVMVal),
      P sym = true →
      runCallWith m1 fuel st dst cc rty sym avs oracle =
      runCallWith m2 fuel st dst cc rty sym avs oracle
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, st, dst, cc, rty, sym, avs, hP => by
    obtain ⟨hFind, hClosed⟩ := hAgree sym hP
    by_cases ht : sym == "llvm.trap"
    · simp only [runCallWith, ht, ↓reduceIte]
    · cases hi : intrinsicResult sym avs with
      | some v =>
        simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi]
      | none =>
        simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi, hFind]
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
                have hExec := execBlockBy_congr_on
                  (R1 := fun s d c r g a => runCallWith m1 k s d c r g a oracle)
                  (R2 := fun s d c r g a => runCallWith m2 k s d c r g a oracle)
                  (fun s d c r g a hg => runCallWith_congr_on hAgree oracle k s d c r g a hg)
                  (hClosed fn hf) (k + 1) calleeSt entry hEntryMem
                simp only [hExec]

theorem execFn_congr_on {P : String → Bool} {m1 m2 : LLVMModule}
    (hg1 : m1.globals = []) (hg2 : m2.globals = [])
    (hAgree : ∀ sym, P sym = true →
      m1.fns.find? (·.name == sym) = m2.fns.find? (·.name == sym) ∧
      ∀ fn, m2.fns.find? (·.name == sym) = some fn → FnCallsIn P fn = true)
    {fn : LLVMFn} (hFn : FnCallsIn P fn = true)
    (args : List LLVMVal) (fuel : Nat)
    (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult) :
    execFn m1 fn args fuel oracle = execFn m2 fn args fuel oracle := by
  have hig1 : initGlobals m1 = some ({}, []) := by simp [initGlobals, initGlobalsAux, hg1]
  have hig2 : initGlobals m2 = some ({}, []) := by simp [initGlobals, initGlobalsAux, hg2]
  simp only [execFn, hig1, hig2]
  cases hblks : fn.blocks with
  | nil => rfl
  | cons entry rest =>
    dsimp only
    cases bindArgs { mem := {}, globals := [] } fn.params args with
    | none => rfl
    | some st =>
      have hEntryMem : entry ∈ fn.blocks := by
        rw [hblks]
        exact List.mem_cons_self ..
      simp only [execBlock]
      rw [execBlockBy_congr_on
        (fun s d c r g a hg => runCallWith_congr_on hAgree oracle fuel s d c r g a hg)
        hFn fuel st entry hEntryMem]

/-! ## 2. Signature-table swap invariance (`sigSwap`) across `lowerCodeCFG` and `lowerDeclToFn` -/

/-- Replace only `localSigs` and `externSigs` in `st`, preserving all codegen counters, tables,
    join-point registrations, and emitted blocks verbatim. -/
def sigSwap (L2 E2 : List (String × List LNIRType × LNIRType)) (st : LowerState) : LowerState :=
  { st with localSigs := L2, externSigs := E2 }

private theorem registerJP_sigSwap (L2 E2 : List (String × List LNIRType × LNIRType))
    (st : LowerState) (id : JoinPointId) (ps : List Param) (body : Code) :
    (sigSwap L2 E2 st).registerJP id ps body =
      (st.registerJP id ps body).map (sigSwap L2 E2) := by
  unfold LowerState.registerJP sigSwap
  split <;> rfl

private theorem recordJump_sigSwap (L2 E2 : List (String × List LNIRType × LNIRType))
    (st : LowerState) (id : JoinPointId) (lbl : BlockLabel) (args : List VarId) :
    (sigSwap L2 E2 st).recordJump id lbl args =
      (st.recordJump id lbl args).map (fun (t, s1) => (t, sigSwap L2 E2 s1)) := by
  unfold LowerState.recordJump sigSwap
  dsimp only [LowerState.lookupVar?]
  cases st.activeJps.find? (·.1 == id) with
  | none => rfl
  | some p =>
    dsimp only [bind, Option.bind]
    cases st.allJps.find? (·.uid == p.2) with
    | none => rfl
    | some info =>
      dsimp only
      split
      · rfl
      · cases (info.params.zip args).mapM (m := Option) _ with
        | none => rfl
        | some ops => rfl

private theorem lowerPrimOp_sigSwap {P : String → Bool}
    (L2 E2 : List (String × List LNIRType × LNIRType))
    {st : LowerState} {d : VarId} {ty : LNIRType} {op : PrimOp} {args : List VarId}
    (hok : opOK op args = true) :
    lowerPrimOp (sigSwap L2 E2 st) d ty op args =
      (lowerPrimOp st d ty op args).map (fun (ins, st1) => (ins, sigSwap L2 E2 st1)) ∧
    ∀ ins st1, lowerPrimOp st d ty op args = some (ins, st1) →
      ins.all (InstrCallsIn P) = true ∧
      st1.blocks = st.blocks ∧ st1.allJps = st.allJps ∧ st1.localSigs = st.localSigs := by
  have hlv : ∀ v, (sigSwap L2 E2 st).lookupVar? v = st.lookupVar? v := fun _ => rfl
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  · cases op <;> simp [opOK] at hok
  · cases op <;> simp [opOK] at hok
    case not =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerPrimOp, hlv, ha]
      | some pa =>
        obtain ⟨tyA, oa⟩ := pa
        simp only [lowerPrimOp, hlv, ha, bind, Option.bind]
        split
        · simp
        · refine ⟨rfl, fun _ _ h => ?_⟩
          cases h
          exact ⟨rfl, rfl, rfl, rfl⟩
    case copy =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerPrimOp, hlv, ha]
      | some pa =>
        obtain ⟨tyA, oa⟩ := pa
        simp only [lowerPrimOp, hlv, ha, bind, Option.bind]
        split
        · simp
        · refine ⟨rfl, fun _ _ h => ?_⟩
          cases h
          exact ⟨rfl, rfl, rfl, rfl⟩
    case zext =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerPrimOp, hlv, ha]
      | some pa =>
        obtain ⟨tyA, oa⟩ := pa
        simp only [lowerPrimOp, hlv, ha, bind, Option.bind]
        split
        · simp
        · split
          · refine ⟨rfl, fun _ _ h => ?_⟩
            cases h
            exact ⟨rfl, rfl, rfl, rfl⟩
          · split
            · refine ⟨rfl, fun _ _ h => ?_⟩
              cases h
              exact ⟨rfl, rfl, rfl, rfl⟩
            · simp
  · cases op <;> simp [opOK, isBin] at hok
    case add | sub | mul | band | bor | bxor =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerPrimOp, hlv, ha]
      | some pa =>
        obtain ⟨tyA, oa⟩ := pa
        cases hb : st.lookupVar? b with
        | none => simp [lowerPrimOp, hlv, ha, hb]
        | some pb =>
          obtain ⟨tyB, ob⟩ := pb
          simp only [lowerPrimOp, hlv, ha, hb, bind, Option.bind]
          split
          · simp
          · refine ⟨rfl, fun _ _ h => ?_⟩
            cases h
            exact ⟨rfl, rfl, rfl, rfl⟩
    case shl | lshr =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerPrimOp, hlv, ha]
      | some pa =>
        obtain ⟨tyA, oa⟩ := pa
        cases hb : st.lookupVar? b with
        | none => simp [lowerPrimOp, hlv, ha, hb]
        | some pb =>
          obtain ⟨tyB, ob⟩ := pb
          simp only [lowerPrimOp, hlv, ha, hb, bind, Option.bind]
          split
          · simp
          · refine ⟨rfl, fun _ _ h => ?_⟩
            cases h
            exact ⟨by simp [emitSafeShift, InstrCallsIn], rfl, rfl, rfl⟩
    case udiv | urem =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerPrimOp, hlv, ha]
      | some pa =>
        obtain ⟨tyA, oa⟩ := pa
        cases hb : st.lookupVar? b with
        | none => simp [lowerPrimOp, hlv, ha, hb]
        | some pb =>
          obtain ⟨tyB, ob⟩ := pb
          simp only [lowerPrimOp, hlv, ha, hb, bind, Option.bind]
          split
          · simp
          · refine ⟨rfl, fun _ _ h => ?_⟩
            cases h
            exact ⟨by simp [emitSafeDivRem, InstrCallsIn], rfl, rfl, rfl⟩
    case eq | ne | ult | ule =>
      cases ha : st.lookupVar? a with
      | none => simp [lowerPrimOp, hlv, ha]
      | some pa =>
        obtain ⟨tyA, oa⟩ := pa
        cases hb : st.lookupVar? b with
        | none => simp [lowerPrimOp, hlv, ha, hb]
        | some pb =>
          obtain ⟨tyB, ob⟩ := pb
          simp only [lowerPrimOp, hlv, ha, hb, bind, Option.bind]
          split
          · simp
          · cases ty with
            | scalar s2 =>
              cases s2 <;> simp [emitCmpToTy, InstrCallsIn, LowerState.bindVar, LowerState.freshTmp, sigSwap]
            | obj | unit =>
              simp [emitCmpToTy]
  · cases op <;> simp [opOK] at hok

private theorem lowerGuardCond_sigSwap {P : String → Bool}
    (L2 E2 : List (String × List LNIRType × LNIRType))
    {st : LowerState} {g : GuardCond} (hg : gSimple g = true) :
    lowerGuardCond (sigSwap L2 E2 st) g =
      (lowerGuardCond st g).map (fun (cop, ins, st1) => (cop, ins, sigSwap L2 E2 st1)) ∧
    ∀ cop ins st1, lowerGuardCond st g = some (cop, ins, st1) →
      ins.all (InstrCallsIn P) = true ∧
      st1.blocks = st.blocks ∧ st1.allJps = st.allJps ∧ st1.localSigs = st.localSigs := by
  have hlv : ∀ v, (sigSwap L2 E2 st).lookupVar? v = st.lookupVar? v := fun _ => rfl
  cases g <;> try (simp [gSimple] at hg)
  case constBool b =>
    refine ⟨rfl, fun _ _ _ h => ?_⟩
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  case wordEq s a b' | wordUlt s a b' =>
    cases ha : st.lookupVar? a with
    | none => simp [lowerGuardCond, hlv, ha]
    | some pa =>
      obtain ⟨tyA, oa⟩ := pa
      cases hb : st.lookupVar? b' with
      | none => simp [lowerGuardCond, hlv, ha, hb]
      | some pb =>
        obtain ⟨tyB, ob⟩ := pb
        simp only [lowerGuardCond, hlv, ha, hb, bind, Option.bind]
        split
        · simp
        · refine ⟨rfl, fun _ _ _ h => ?_⟩
          cases h
          exact ⟨rfl, rfl, rfl, rfl⟩
  case nonZero s v =>
    cases hv : st.lookupVar? v with
    | none => simp [lowerGuardCond, hlv, hv]
    | some pv =>
      obtain ⟨tyV, ov⟩ := pv
      simp only [lowerGuardCond, hlv, hv, bind, Option.bind]
      split
      · simp
      · refine ⟨rfl, fun _ _ _ h => ?_⟩
        cases h
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- Invariant propagated on `LowerState` during `lowerCodeCFG` and `drainDeferredJPs` for
    signature-table replacement. -/
def SigSwapInv (cl : String → Bool) (tp : LNIRType → Bool) (P : String → Bool)
    (L1 : List (String × List LNIRType × LNIRType)) (st : LowerState) : Prop :=
  st.localSigs = L1 ∧
  st.blocks.all (BlockCallsIn P) = true ∧
  ∀ info ∈ st.allJps, (∃ act, jCode cl tp act info.body = true) ∧ rcodeJ P info.body = true

private theorem emitRtCall_sigSwap (L2 E2 : List (String × List LNIRType × LNIRType))
    (st : LowerState) (dst? : Option RegName) (retTy : LLVMType)
    (sym : String) (args : List (LLVMType × Operand)) :
    emitRtCall (sigSwap L2 E2 st) dst? retTy sym args =
      (emitRtCall st dst? retTy sym args).map (fun (i, s1) => (i, sigSwap L2 E2 s1)) := by
  unfold emitRtCall LowerState.needExtern sigSwap
  split
  · split <;> rfl
  · rfl

theorem lowerCodeCFG_sigSwap (cl : String → Bool) (tp : LNIRType → Bool) (P : String → Bool)
    (L1 L2 E2 : List (String × List LNIRType × LNIRType))
    (hSigs : ∀ f, P f = true →
      ∃ s1 s2, L1.find? (·.1 == f) = some s1 ∧ L2.find? (·.1 == f) = some s2 ∧ s1.2 = s2.2)
    (rt : LLVMType) :
    ∀ (fuel : Nat) (active : List (JoinPointId × List LNIRType))
      (lbl : BlockLabel) (acc : List LLVMInstr) (st : LowerState) (c : Code),
      SigSwapInv cl tp P L1 st →
      acc.all (InstrCallsIn P) = true →
      jCode cl tp active c = true →
      rcodeJ P c = true →
      lowerCodeCFG rt fuel lbl [] acc (sigSwap L2 E2 st) c =
        (lowerCodeCFG rt fuel lbl [] acc st c).map (sigSwap L2 E2) ∧
      ∀ st', lowerCodeCFG rt fuel lbl [] acc st c = some st' →
        SigSwapInv cl tp P L1 st' := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel IH =>
    intro active lbl acc st c hInv hAcc hjc hrc
    rcases fuel with _ | n
    · simp [lowerCodeCFG]
    have ih := IH n (Nat.lt_succ_self n)
    have hlv : ∀ v, (sigSwap L2 E2 st).lookupVar? v = st.lookupVar? v := fun _ => rfl
    cases c
    case ret x =>
      cases hxv : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hlv, hxv]
      | some p =>
        obtain ⟨tyX, opX⟩ := p
        simp only [lowerCodeCFG, hlv, hxv, bind, Option.bind]
        split
        · simp
        · refine ⟨rfl, fun _ h => ?_⟩
          cases h
          refine ⟨hInv.1, ?_, hInv.2.2⟩
          simp [LowerState.addBlock, List.all_append, hInv.2.1, BlockCallsIn, hAcc]
    case letLit dst ty lit k =>
      cases lit with
      | imm _ => simp [jCode] at hjc
      | word s bv =>
        simp only [jCode, Bool.and_eq_true] at hjc
        simp only [rcodeJ] at hrc
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG]
          exact ih active lbl acc (st.bindVar dst (.scalar s) (constWordOp s bv)) k
            ⟨hInv.1, hInv.2.1, hInv.2.2⟩ hAcc hjc.2 hrc
        · simp [lowerCodeCFG, hty]
      | unit =>
        simp only [jCode, Bool.and_eq_true] at hjc
        simp only [rcodeJ] at hrc
        by_cases hty : ty = .unit
        · subst hty
          simp [lowerCodeCFG]
          exact ih active lbl acc (st.bindVar dst .unit (.constInt .i8 0)) k
            ⟨hInv.1, hInv.2.1, hInv.2.2⟩ hAcc hjc.2 hrc
        · simp [lowerCodeCFG, hty]
    case letOp dst ty op args k =>
      simp only [jCode, Bool.and_eq_true] at hjc
      simp only [rcodeJ] at hrc
      obtain ⟨heqOp, hPostOp⟩ := lowerPrimOp_sigSwap (P := P) L2 E2 hjc.1.1
      rw [lowerCodeCFG, lowerCodeCFG, heqOp]
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp
      | some pair =>
        obtain ⟨ins, st1⟩ := pair
        obtain ⟨hInsP, hb1, haj1, hLs1⟩ := hPostOp ins st1 hp
        dsimp only [Option.map, bind, Option.bind]
        have hInv1 : SigSwapInv cl tp P L1 st1 :=
          ⟨hLs1.trans hInv.1, hb1 ▸ hInv.2.1, haj1 ▸ hInv.2.2⟩
        have hAcc1 : (acc ++ ins).all (InstrCallsIn P) = true := by
          simp [List.all_append, hAcc, hInsP]
        exact ih active lbl (acc ++ ins) st1 k hInv1 hAcc1 hjc.2 hrc
    case call dst ty callee args k =>
      simp only [jCode, Bool.and_eq_true] at hjc
      simp only [rcodeJ, Bool.and_eq_true] at hrc
      obtain ⟨⟨⟨⟨_, _⟩, htyU⟩, hnotRt⟩, hjcK⟩ := hjc
      obtain ⟨hPcallee, hrcK⟩ := hrc
      have hmapEq : (args.mapM fun v => do
          let (vTy, op) ← (sigSwap L2 E2 st).lookupVar? v
          some (llvmTypeOfLNIR vTy, op)) =
        (args.mapM fun v => do
          let (vTy, op) ← st.lookupVar? v
          some (llvmTypeOfLNIR vTy, op)) := rfl
      rw [lowerCodeCFG, lowerCodeCFG, hmapEq]
      cases hap : (args.mapM fun v => do
          let (vTy, op) ← st.lookupVar? v
          some (llvmTypeOfLNIR vTy, op)) with
      | none => simp
      | some argPairs =>
        have htyUF : (ty == .unit) = false := by
          simpa [bne] using htyU
        have hrtF : callee.startsWith "lean_native_rt_" = false := by
          simpa using hnotRt
        dsimp only [bind, Option.bind]
        simp only [htyUF, Bool.false_and, ↓reduceIte, hrtF, Bool.false_eq_true]
        obtain ⟨⟨f1, pTys1, rTy1⟩, ⟨f2, pTys2, rTy2⟩, hf1, hf2, hprEq⟩ := hSigs callee hPcallee
        simp only [Prod.mk.injEq] at hprEq
        obtain ⟨rfl, rfl⟩ := hprEq
        have hst0Ls1 : (st.freshVarReg dst).2.localSigs = L1 := hInv.1
        have hst0Ls2 : ((sigSwap L2 E2 st).freshVarReg dst).2.localSigs = L2 := rfl
        rw [hst0Ls1, hst0Ls2, hf1, hf2]
        dsimp only
        split
        · let callIns := LLVMInstr.call (some (st.freshVarReg dst).1) (llvmTypeOfLNIR ty) callee argPairs
          let st2 := (st.freshVarReg dst).2.bindVar dst ty (.reg (st.freshVarReg dst).1)
          have hInv2 : SigSwapInv cl tp P L1 st2 := ⟨hInv.1, hInv.2.1, hInv.2.2⟩
          have hAcc2 : (acc ++ [callIns]).all (InstrCallsIn P) = true := by
            simp [List.all_append, hAcc, callIns, InstrCallsIn, hPcallee]
          exact ih active lbl (acc ++ [callIns]) st2 k hInv2 hAcc2 hjcK hrcK
        · simp
    case guard cond fast fall =>
      simp only [jCode, Bool.and_eq_true] at hjc
      simp only [rcodeJ, Bool.and_eq_true] at hrc
      obtain ⟨⟨hg, hjF⟩, hjR⟩ := hjc
      obtain ⟨hrF, hrR⟩ := hrc
      obtain ⟨heqG, hPostG⟩ := lowerGuardCond_sigSwap (P := P) L2 E2 hg
      rw [lowerCodeCFG, lowerCodeCFG, heqG]
      cases hgc : lowerGuardCond st cond with
      | none => simp
      | some triple =>
        obtain ⟨cop, cins, st1⟩ := triple
        obtain ⟨hInsP, hb1, haj1, hLs1⟩ := hPostG cop cins st1 hgc
        dsimp only [Option.map, bind, Option.bind]
        let fastLbl := st1.freshBlk.1
        let fallLbl := st1.freshBlk.2.freshBlk.1
        let st4 := st1.freshBlk.2.freshBlk.2.addBlock
          { label := lbl, phis := [], body := acc ++ cins, term := .condBr cop fastLbl fallLbl }
        have hInv4 : SigSwapInv cl tp P L1 st4 := by
          refine ⟨hLs1.trans hInv.1, ?_, ?_⟩
          · simp [st4, LowerState.addBlock, LowerState.freshBlk, hb1,
              List.all_append, hInv.2.1, BlockCallsIn, hAcc, hInsP]
          · simpa [st4, LowerState.addBlock, LowerState.freshBlk, haj1] using hInv.2.2
        change (do
          let st5 ← lowerCodeCFG rt n fastLbl [] [] (sigSwap L2 E2 st4) fast
          let st6 : LowerState :=
            { st5 with varTys := st4.varTys, varOps := st4.varOps, activeJps := st4.activeJps }
          lowerCodeCFG rt n fallLbl [] [] st6 fall) = _ ∧ _
        obtain ⟨heqF, hPostF⟩ := ih active fastLbl [] st4 fast hInv4 rfl hjF hrF
        rw [heqF]
        cases h5 : lowerCodeCFG rt n fastLbl [] [] st4 fast with
        | none => simp
        | some st5 =>
          have hInv5 := hPostF st5 h5
          dsimp only [Option.map, bind, Option.bind]
          let st6 : LowerState :=
            { st5 with varTys := st4.varTys, varOps := st4.varOps, activeJps := st4.activeJps }
          have hInv6 : SigSwapInv cl tp P L1 st6 := ⟨hInv5.1, hInv5.2.1, hInv5.2.2⟩
          exact ih active fallLbl [] st6 fall hInv6 rfl hjR hrR
    case jp id ps body k =>
      simp only [jCode, Bool.and_eq_true] at hjc
      simp only [rcodeJ, Bool.and_eq_true] at hrc
      obtain ⟨⟨⟨_, _⟩, hjB⟩, hjK⟩ := hjc
      obtain ⟨hrB, hrK⟩ := hrc
      rw [lowerCodeCFG, lowerCodeCFG, registerJP_sigSwap]
      cases hr : st.registerJP id ps body with
      | none => simp
      | some st1 =>
        dsimp only [Option.map, bind, Option.bind]
        have hInv1 : SigSwapInv cl tp P L1 st1 := by
          unfold LowerState.registerJP at hr
          split at hr
          · simp at hr
          · simp only [Option.some.injEq] at hr
            subst hr
            refine ⟨hInv.1, hInv.2.1, ?_⟩
            intro info hinfo
            rcases List.mem_append.1 hinfo with hold | hnew
            · exact hInv.2.2 info hold
            · simp only [List.mem_singleton] at hnew
              subst hnew
              exact ⟨⟨_, hjB⟩, hrB⟩
        exact ih ((id, ps.map (·.ty)) :: active.filter (·.1 != id)) lbl acc st1 k hInv1 hAcc hjK hrK
    case jmp id args =>
      rw [lowerCodeCFG, lowerCodeCFG, recordJump_sigSwap]
      cases hr : st.recordJump id lbl args with
      | none => simp
      | some pair =>
        obtain ⟨targetLbl, st1⟩ := pair
        dsimp only [Option.map, bind, Option.bind]
        refine ⟨rfl, fun _ h => ?_⟩
        cases h
        unfold LowerState.recordJump at hr
        cases haf : st.activeJps.find? (·.1 == id) with
        | none => simp [haf] at hr
        | some ap =>
          rw [haf] at hr
          dsimp only [bind, Option.bind] at hr
          cases hfi : st.allJps.find? (·.uid == ap.2) with
          | none => simp [hfi] at hr
          | some info =>
            rw [hfi] at hr
            dsimp only at hr
            split at hr
            · simp at hr
            · cases hm : (info.params.zip args).mapM (m := Option) _ with
              | none =>
                rw [hm] at hr
                simp at hr
              | some ops =>
                rw [hm] at hr
                simp only [Option.some.injEq, Prod.mk.injEq] at hr
                obtain ⟨rfl, rfl⟩ := hr
                refine ⟨hInv.1, ?_, ?_⟩
                · simp [LowerState.addBlock, List.all_append, hInv.2.1, BlockCallsIn, hAcc]
                · intro j' hj'
                  simp only [LowerState.addBlock, List.mem_map] at hj'
                  obtain ⟨j, hj, rfl⟩ := hj'
                  have hji := hInv.2.2 j hj
                  split <;> exact hji
    case cases scrut alts d =>
      obtain ⟨⟨hneAlts, hwAlts⟩, hdJ⟩ :
          ((!alts.isEmpty) = true ∧ wAlts (jCode cl tp active) alts = true) ∧
          d.all (jCode cl tp active) = true := by
        cases d <;> simp_all [jCode, jAlts_w]
      have ⟨hwR, hdR⟩ : raltsJ P alts = true ∧ d.all (rcodeJ P) = true := by
        cases d <;> simp_all [rcodeJ]
      cases hsv : st.lookupVar? scrut with
      | none => simp [lowerCodeCFG, hlv, hsv]
      | some p =>
        obtain ⟨sty, sop⟩ := p
        cases sty with
        | unit => simp [lowerCodeCFG, hlv, hsv]
        | obj =>
          cases alts with
          | nil => simp at hneAlts
          | cons alt more =>
            cases alt with
            | ctorAlt _ _ _ _ => simp [wAlts] at hwAlts
            | litAlt l b =>
              cases l with
              | imm _ | unit => simp [wAlts] at hwAlts
              | word s' bv =>
                rw [lowerCodeCFG, lowerCodeCFG]
                simp only [hlv, hsv, bind, Option.bind]
                have hftSwap : (sigSwap L2 E2 st).freshTmp.2.freshTmp.2.freshTmp.2.freshTmp.2 =
                    sigSwap L2 E2 st.freshTmp.2.freshTmp.2.freshTmp.2.freshTmp.2 := rfl
                have hft1 : (sigSwap L2 E2 st).freshTmp.1 = st.freshTmp.1 := rfl
                have hft4 : (sigSwap L2 E2 st).freshTmp.2.freshTmp.2.freshTmp.2.freshTmp.1 =
                    st.freshTmp.2.freshTmp.2.freshTmp.2.freshTmp.1 := rfl
                rw [hftSwap, hft1, hft4, emitRtCall_sigSwap]
                cases emitRtCall st.freshTmp.2.freshTmp.2.freshTmp.2.freshTmp.2 _ _ _ _ with
                | none => simp
                | some p1 =>
                  dsimp only [Option.map]
                  rw [emitRtCall_sigSwap]
                  cases emitRtCall p1.2 _ _ _ _ with
                  | none => simp
                  | some p2 =>
                    rcases n with _ | rf <;> exact ⟨rfl, fun _ h => by cases h⟩
        | scalar s =>
          rw [lowerCodeCFG, lowerCodeCFG]
          simp only [hlv, hsv, bind, Option.bind]
          have hAlts : ∀ (rem : Nat), rem ≤ n + 1 →
              ∀ (as : List (Alt Code)) (clbl : BlockLabel) (cins : List LLVMInstr) (cst : LowerState),
                SigSwapInv cl tp P L1 cst →
                cins.all (InstrCallsIn P) = true →
                wAlts (jCode cl tp active) as = true →
                raltsJ P as = true →
                lowerCodeCFG.emitScalarAlts rt d sop st.varTys st.varOps st.activeJps s
                  (intWidthOfScalar s) rem clbl [] cins (sigSwap L2 E2 cst) as =
                (lowerCodeCFG.emitScalarAlts rt d sop st.varTys st.varOps st.activeJps s
                  (intWidthOfScalar s) rem clbl [] cins cst as).map (sigSwap L2 E2) ∧
                ∀ st', lowerCodeCFG.emitScalarAlts rt d sop st.varTys st.varOps st.activeJps s
                  (intWidthOfScalar s) rem clbl [] cins cst as = some st' →
                  SigSwapInv cl tp P L1 st' := by
            intro rem
            induction rem with
            | zero =>
              intro _ as clbl cins cst _ _ _ _
              simp [lowerCodeCFG.emitScalarAlts]
            | succ rf ihrf =>
              intro hrem as clbl cins cst hCst hCins hwA hrA
              cases as with
              | nil =>
                cases d with
                | none =>
                  simp only [lowerCodeCFG.emitScalarAlts]
                  refine ⟨rfl, fun _ h => ?_⟩
                  cases h
                  refine ⟨hCst.1, ?_, hCst.2.2⟩
                  simp [LowerState.addBlock, List.all_append, hCst.2.1, BlockCallsIn, hCins]
                | some dc =>
                  simp only [lowerCodeCFG.emitScalarAlts]
                  let sReset : LowerState :=
                    { cst with varTys := st.varTys, varOps := st.varOps, activeJps := st.activeJps }
                  have hInvR : SigSwapInv cl tp P L1 sReset := ⟨hCst.1, hCst.2.1, hCst.2.2⟩
                  exact IH rf (by omega) active clbl cins sReset dc hInvR hCins
                    (by simpa using hdJ) (by simpa using hdR)
              | cons alt more =>
                cases alt with
                | ctorAlt _ _ _ _ => simp [wAlts] at hwA
                | litAlt l b =>
                  cases l with
                  | imm _ | unit => simp [wAlts] at hwA
                  | word s' bv =>
                    simp only [wAlts, Bool.and_eq_true] at hwA
                    simp only [raltsJ, Bool.and_eq_true] at hrA
                    by_cases hss : s' == s
                    · simp only [lowerCodeCFG.emitScalarAlts, hss, ↓reduceIte, bind, Option.bind]
                      let cmpIns := LLVMInstr.icmp cst.freshTmp.1 .eq (.int (intWidthOfScalar s))
                        sop (constWordOp s bv)
                      let s4 := cst.freshTmp.2.freshBlk.2.freshBlk.2.addBlock
                        { label := clbl, phis := [], body := cins ++ [cmpIns],
                          term := .condBr (.reg cst.freshTmp.1) cst.freshTmp.2.freshBlk.1
                            cst.freshTmp.2.freshBlk.2.freshBlk.1 }
                      let sHit : LowerState :=
                        { s4 with varTys := st.varTys, varOps := st.varOps, activeJps := st.activeJps }
                      have hInvHit : SigSwapInv cl tp P L1 sHit := by
                        refine ⟨hCst.1, ?_, hCst.2.2⟩
                        simp [sHit, s4, LowerState.addBlock, LowerState.freshTmp, LowerState.freshBlk,
                          List.all_append, hCst.2.1, BlockCallsIn, hCins, cmpIns, InstrCallsIn]
                      obtain ⟨heqB, hPostB⟩ := IH rf (by omega) active cst.freshTmp.2.freshBlk.1
                        [] sHit b hInvHit rfl hwA.1 hrA.1
                      change (do
                        let s5 ← lowerCodeCFG rt rf cst.freshTmp.2.freshBlk.1 [] [] (sigSwap L2 E2 sHit) b
                        lowerCodeCFG.emitScalarAlts rt d sop st.varTys st.varOps st.activeJps s
                          (intWidthOfScalar s) rf cst.freshTmp.2.freshBlk.2.freshBlk.1 [] [] s5 more) = _ ∧ _
                      rw [heqB]
                      cases h5 : lowerCodeCFG rt rf cst.freshTmp.2.freshBlk.1 [] [] sHit b with
                      | none => simp
                      | some s5 =>
                        dsimp only [Option.map, bind, Option.bind]
                        exact ihrf (by omega) more _ [] s5 (hPostB s5 h5) rfl hwA.2 hrA.2
                    · simp [lowerCodeCFG.emitScalarAlts, hss]
          dsimp only [sigSwap]
          exact hAlts n (Nat.le_succ n) alts lbl acc st hInv hAcc hwAlts hwR
    all_goals simp [jCode] at hjc

theorem drainDeferredJPs_sigSwap (cl : String → Bool) (tp : LNIRType → Bool) (P : String → Bool)
    (L1 L2 E2 : List (String × List LNIRType × LNIRType))
    (hSigs : ∀ f, P f = true →
      ∃ s1 s2, L1.find? (·.1 == f) = some s1 ∧ L2.find? (·.1 == f) = some s2 ∧ s1.2 = s2.2)
    (rt : LLVMType) (codeFuel : Nat) :
    ∀ (bdg : Nat) (st : LowerState),
      SigSwapInv cl tp P L1 st →
      drainDeferredJPs rt bdg codeFuel (sigSwap L2 E2 st) =
        (drainDeferredJPs rt bdg codeFuel st).map (sigSwap L2 E2) ∧
      ∀ st2, drainDeferredJPs rt bdg codeFuel st = some st2 →
        SigSwapInv cl tp P L1 st2
  | 0, _, _ => by simp [drainDeferredJPs]
  | bdg + 1, st, hInv => by
    unfold drainDeferredJPs
    have hajEq : (sigSwap L2 E2 st).allJps = st.allJps := rfl
    rw [hajEq]
    cases hfd : st.allJps.find? (fun info => !info.incoming.isEmpty && !info.elaborated) with
    | none =>
      exact ⟨rfl, fun _ h => by cases h; exact hInv⟩
    | some info =>
      simp only [List.forIn_pure_yield_eq_foldl]
      simp only [pure, bind, Option.bind]
      have hfoldSwap : ∀ (ps : List Param) (s : LowerState),
          ps.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id))) (sigSwap L2 E2 s) =
          sigSwap L2 E2 (ps.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id))) s) := by
        intro ps
        induction ps with
        | nil => intro _; rfl
        | cons hd tl ihp =>
          intro s
          simp only [List.foldl_cons]
          exact ihp (s.bindVar hd.id hd.ty (.reg (jpPhiReg info.uid hd.id)))
      have hfoldInv : ∀ (ps : List Param) (s : LowerState),
          SigSwapInv cl tp P L1 s →
          SigSwapInv cl tp P L1 (ps.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id))) s) := by
        intro ps
        induction ps with
        | nil => intro _ hs; exact hs
        | cons hd tl ihp =>
          intro s hs
          simp only [List.foldl_cons]
          exact ihp _ ⟨hs.1, hs.2.1, hs.2.2⟩
      let marked := st.allJps.map fun j =>
        if j.uid == info.uid then { j with elaborated := true } else j
      let sBase : LowerState :=
        { st with
          allJps := marked
          varTys := info.capVars
          varOps := info.capOps
          activeJps := info.capActiveJps }
      have hInvBase : SigSwapInv cl tp P L1 sBase := by
        refine ⟨hInv.1, hInv.2.1, ?_⟩
        intro j' hj'
        simp only [sBase, marked, List.mem_map] at hj'
        obtain ⟨j, hj, rfl⟩ := hj'
        have hji := hInv.2.2 j hj
        split <;> exact hji
      let sBody := info.params.foldl (fun (b : LowerState) (a : Param) =>
        b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id))) sBase
      have him : info ∈ st.allJps := List.mem_of_find?_eq_some hfd
      obtain ⟨⟨actI, hjI⟩, hrI⟩ := hInv.2.2 info him
      obtain ⟨heqBody, hPostBody⟩ := lowerCodeCFG_sigSwap cl tp P L1 L2 E2 hSigs rt
        codeFuel actI (jpLabel info.uid) [] sBody info.body (hfoldInv _ sBase hInvBase) rfl hjI hrI
      change (do
        let stAfter ← lowerCodeCFG rt codeFuel (jpLabel info.uid) [] []
          (info.params.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id))) (sigSwap L2 E2 sBase)) info.body
        drainDeferredJPs rt bdg codeFuel stAfter) = _ ∧ _
      rw [hfoldSwap, heqBody]
      cases hAfter : lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] sBody info.body with
      | none => simp
      | some stAfter =>
        dsimp only [Option.map, bind, Option.bind]
        exact drainDeferredJPs_sigSwap cl tp P L1 L2 E2 hSigs rt codeFuel bdg stAfter
          (hPostBody stAfter hAfter)

private theorem attachJPPhis_callsIn {P : String → Bool} {st : LowerState} {blks : List LLVMBlock}
    (hB : st.blocks.all (BlockCallsIn P) = true) (ha : attachJPPhis st = some blks) :
    blks.all (BlockCallsIn P) = true := by
  unfold attachJPPhis at ha
  let f : LLVMBlock → Option LLVMBlock := fun blk =>
    match st.allJps.find? (fun info => jpLabel info.uid == blk.label) with
    | none => some blk
    | some info =>
      if info.incoming.isEmpty then none
      else
        let phis := info.params.zipIdx.map fun (p, idx) =>
          let inc := info.incoming.map fun (predLbl, ops) =>
            (ops[idx]?.getD (.constInt .i8 0), predLbl)
          { dst := jpPhiReg info.uid p.id, ty := llvmTypeOfLNIR p.ty, incomings := inc : PhiNode }
        some { blk with phis := phis }
  have hfPres : ∀ b y, BlockCallsIn P b = true → f b = some y → BlockCallsIn P y = true := by
    intro b y hb hy
    dsimp only [f] at hy
    split at hy
    · cases hy
      exact hb
    · split at hy
      · cases hy
      · cases hy
        exact hb
  have hgo : ∀ (bs : List LLVMBlock) (out : List LLVMBlock),
      bs.all (BlockCallsIn P) = true → bs.mapM f = some out → out.all (BlockCallsIn P) = true := by
    intro bs
    induction bs with
    | nil =>
      intro out _ h
      cases h
      rfl
    | cons b rest ih =>
      intro out hb h
      simp only [List.all_cons, Bool.and_eq_true] at hb
      simp only [List.mapM_cons, bind, Option.bind] at h
      cases h1 : f b with
      | none => simp [h1] at h
      | some y =>
        rw [h1] at h
        dsimp only at h
        cases h2 : rest.mapM f with
        | none => simp [h2] at h
        | some ys =>
          rw [h2] at h
          simp only [pure, Option.some.injEq] at h
          subst h
          simp [hfPres b y hb.1 h1, ih ys hb.2 h2]
  exact hgo st.blocks blks hB ha

/-- **Declaration-level signature-table swap invariance.** -/
theorem lowerDeclToFn_sigSwap {cl : String → Bool} {tp : LNIRType → Bool} {P : String → Bool}
    (L1 E1 L2 E2 : List (String × List LNIRType × LNIRType))
    (hSigs : ∀ f, P f = true →
      ∃ s1 s2, L1.find? (·.1 == f) = some s1 ∧ L2.find? (·.1 == f) = some s2 ∧ s1.2 = s2.2)
    (d : Decl) (fuel : Nat)
    (hjc : jCode cl tp [] d.body = true) (hrc : rcodeJ P d.body = true) :
    lowerDeclToFn L2 d fuel E2 = lowerDeclToFn L1 d fuel E1 ∧
    ∀ fn exts, lowerDeclToFn L1 d fuel E1 = some (fn, exts) → FnCallsIn P fn = true := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl]
  split
  · simp
  · simp only [pure, bind, Option.bind]
    let stepP := fun (b : LowerState × List LLVMParam) (a : Param) =>
      let (r, stNext) := b.1.freshVarReg a.id
      (stNext.bindVar a.id a.ty (.reg r),
       b.2 ++ [{ ty := llvmTypeOfLNIR a.ty, name := r : LLVMParam }])
    have hParamSwap : ∀ (ps : List Param) (s : LowerState) (accP : List LLVMParam),
        ps.foldl stepP (sigSwap L2 E2 s, accP) =
        let res := ps.foldl stepP (s, accP)
        (sigSwap L2 E2 res.1, res.2) := by
      intro ps
      induction ps with
      | nil => intro _ _; rfl
      | cons hd tl ihp =>
        intro s accP
        simp only [List.foldl_cons]
        exact ihp ((s.freshVarReg hd.id).2.bindVar hd.id hd.ty (.reg (s.freshVarReg hd.id).1))
          (accP ++ [{ ty := llvmTypeOfLNIR hd.ty, name := (s.freshVarReg hd.id).1 }])
    have hParamInv : ∀ (ps : List Param) (s : LowerState) (accP : List LLVMParam),
        SigSwapInv cl tp P L1 s →
        SigSwapInv cl tp P L1 (ps.foldl stepP (s, accP)).1 := by
      intro ps
      induction ps with
      | nil => intro _ _ hs; exact hs
      | cons hd tl ihp =>
        intro s accP hs
        simp only [List.foldl_cons]
        exact ihp _ _ ⟨hs.1, hs.2.1, hs.2.2⟩
    let init1 : LowerState := { localSigs := L1, externSigs := E1 }
    have hInitEq : ({ localSigs := L2, externSigs := E2 } : LowerState) = sigSwap L2 E2 init1 := rfl
    rw [hInitEq]
    change (let pSwap := d.params.foldl stepP (sigSwap L2 E2 init1, [])
      do
        let st1 ← lowerCodeCFG (llvmTypeOfLNIR d.retTy) fuel "entry" [] [] pSwap.1 d.body
        let st2 ← drainDeferredJPs (llvmTypeOfLNIR d.retTy) fuel fuel st1
        let blocks ← attachJPPhis st2
        some (({ retTy := llvmTypeOfLNIR d.retTy, name := d.name, params := pSwap.2,
                 blocks := blocks } : LLVMFn), st2.externs)) = _ ∧ _
    rw [hParamSwap]
    let pRes := d.params.foldl stepP (init1, [])
    have hInv0 : SigSwapInv cl tp P L1 pRes.1 :=
      hParamInv d.params init1 [] ⟨rfl, rfl, fun _ h => by simp [init1] at h⟩
    obtain ⟨heq1, hPost1⟩ := lowerCodeCFG_sigSwap cl tp P L1 L2 E2 hSigs
      (llvmTypeOfLNIR d.retTy) fuel [] "entry" [] pRes.1 d.body hInv0 rfl hjc hrc
    dsimp only
    rw [heq1]
    cases h1 : lowerCodeCFG (llvmTypeOfLNIR d.retTy) fuel "entry" [] [] pRes.1 d.body with
    | none => simp
    | some st1 =>
      dsimp only [Option.map, bind, Option.bind]
      obtain ⟨heq2, hPost2⟩ := drainDeferredJPs_sigSwap cl tp P L1 L2 E2 hSigs
        (llvmTypeOfLNIR d.retTy) fuel fuel st1 (hPost1 st1 h1)
      rw [heq2]
      cases h2 : drainDeferredJPs (llvmTypeOfLNIR d.retTy) fuel fuel st1 with
      | none => simp
      | some st2 =>
        dsimp only [Option.map, bind, Option.bind]
        have hAttSwap : attachJPPhis (sigSwap L2 E2 st2) = attachJPPhis st2 := rfl
        have hExtSwap : (sigSwap L2 E2 st2).externs = st2.externs := rfl
        rw [hAttSwap, hExtSwap]
        cases ha : attachJPPhis st2 with
        | none => simp
        | some blocks =>
          refine ⟨rfl, fun _ _ h => ?_⟩
          cases h
          exact attachJPPhis_callsIn (hPost2 st2 h2).2.1 ha

/-! ## 3. Superset lowering & execution equivalence (`subOf` ↔ `selected`) -/

private theorem assemble_inv_arch {m : Module} {arch : TargetArch} {ll : LLVMModule}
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

private theorem sigsOf_find (m : Module) (sym : String) :
    (sigsOf m).find? (·.1 == sym) =
      (m.decls.find? (·.name == sym)).map (fun d => (d.name, d.params.map (·.ty), d.retTy)) := by
  unfold sigsOf
  induction m.decls with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.find?_cons]
    cases (d.name == sym) with
    | true => rfl
    | false => exact ih

private theorem fn_find_unique {m : Module} {arch : TargetArch} {ll : LLVMModule}
    (ha : assembleModule m arch = some ll) {d : Decl}
    (hfindD : m.decls.find? (·.name == d.name) = some d) :
    ∃ fn exts, lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some (fn, exts) ∧
      ll.fns.find? (·.name == d.name) = some fn := by
  obtain ⟨_, hnds, hsrc, hall⟩ := assemble_inv_arch ha
  have hdm : d ∈ m.decls := List.mem_of_find?_eq_some hfindD
  obtain ⟨⟨fn, exts⟩, hl, hmemFn⟩ := hall d hdm
  refine ⟨fn, exts, hl, ?_⟩
  have hfnName : fn.name = d.name := lowerDeclToFn_name hl
  cases hff : ll.fns.find? (·.name == d.name) with
  | none =>
    have := List.find?_eq_none.1 hff fn hmemFn
    simp [hfnName] at this
  | some fn' =>
    have hmemFn' : fn' ∈ ll.fns := List.mem_of_find?_eq_some hff
    have hfnName' : fn'.name = d.name := by simpa using List.find?_some hff
    obtain ⟨d', hd', exts', hl'⟩ := hsrc fn' hmemFn'
    have hdEq : d' = d := eq_of_name _ hnds d' hd' d hdm
      (by rw [← lowerDeclToFn_name hl', hfnName'])
    subst hdEq
    rw [hl] at hl'
    cases hl'
    rfl

/-- **Superset lowering & execution equivalence (`subOf` ↔ `selected`).** -/
theorem superset_execFn_eq (filePath : String) (raw : Module) (fb : List (String × String))
    (T : List String) (arch : TargetArch)
    (hReach : reachableGuard filePath raw fb T arch = true)
    (hClosed : closedBJ T (optimizeModule raw).1 = true)
    (hModJ : callModJOK (subOf (optimizeModule raw).1 T) = true)
    {llSub llSel : LLVMModule}
    (hlSub : lowerModuleFrag (subOf (optimizeModule raw).1 T) = some llSub)
    (hlSel : lowerModuleChecked (selected filePath raw fb arch) arch = some llSel) :
    ∀ sym, sym ∈ T →
      llSel.fns.find? (·.name == sym) = llSub.fns.find? (·.name == sym) ∧
      ∀ fn, llSub.fns.find? (·.name == sym) = some fn →
        ∀ args fuel oracle,
          execFn llSel fn args fuel oracle = execFn llSub fn args fuel oracle := by
  let opt := (optimizeModule raw).1
  let sub := subOf opt T
  let sel := selected filePath raw fb arch
  have hlfSub : lfModule sub = true := by
    have hc := hModJ
    simp only [callModJOK, Bool.and_eq_true] at hc
    exact hc.1.1
  rw [lowerModuleFrag_accepts hlfSub] at hlSub
  simp only [lowerModuleChecked, Option.bind] at hlSub hlSel
  cases haSub : assembleModule sub .x86_64 with
  | none =>
    rw [haSub] at hlSub
    cases hlSub
  | some lSub0 =>
    rw [haSub] at hlSub
    have heSub : llSub = lSub0 := verify_eq hlSub
    cases haSel : assembleModule sel arch with
    | none =>
      rw [haSel] at hlSel
      cases hlSel
    | some lSel0 =>
      rw [haSel] at hlSel
      have heSel : llSel = lSel0 := verify_eq hlSel
      rw [heSub, heSel]
      obtain ⟨hgSub, _, _, _⟩ := assemble_inv_arch haSub
      obtain ⟨hgSel, _, _, _⟩ := assemble_inv_arch haSel
      have hSigsAgree : ∀ f, T.contains f = true →
          ∃ s1 s2, (sigsOf sub).find? (·.1 == f) = some s1 ∧
            (sigsOf sel).find? (·.1 == f) = some s2 ∧ s1.2 = s2.2 := by
        intro f hfT
        obtain ⟨df, hdfSel, hdfOpt⟩ := guarded_lookup filePath raw fb T arch hReach f
          (List.contains_iff_mem.1 hfT)
        unfold Module.findDecl? at hdfSel hdfOpt
        have hdfSub : sub.decls.find? (·.name == f) = some df := by
          show (subOf opt T).decls.find? (·.name == f) = some df
          rw [find_sub hfT]
          exact hdfOpt
        refine ⟨(df.name, df.params.map (·.ty), df.retTy),
          (df.name, df.params.map (·.ty), df.retTy), ?_, ?_, rfl⟩
        · rw [sigsOf_find, hdfSub]
          rfl
        · rw [sigsOf_find, hdfSel]
          rfl
      have hFnAgree : ∀ sym, T.contains sym = true →
          lSel0.fns.find? (·.name == sym) = lSub0.fns.find? (·.name == sym) ∧
          ∀ fn, lSub0.fns.find? (·.name == sym) = some fn → FnCallsIn (T.contains ·) fn = true := by
        intro sym hsymT
        obtain ⟨d, hdSel, hdOpt⟩ := guarded_lookup filePath raw fb T arch hReach sym
          (List.contains_iff_mem.1 hsymT)
        unfold Module.findDecl? at hdSel hdOpt
        have hdName : d.name = sym := by simpa using List.find?_some hdOpt
        subst hdName
        have hdSub : sub.decls.find? (·.name == d.name) = some d := by
          show (subOf opt T).decls.find? (·.name == d.name) = some d
          rw [find_sub hsymT]
          exact hdOpt
        have hjcD : jCode (before (topoJ sub) d.name) (fun t => decide (t ∈ modTysJ sub)) [] d.body = true := by
          have hc := hModJ
          simp only [callModJOK, Bool.and_eq_true, List.all_eq_true] at hc
          exact ((((hc.2 d (List.mem_of_find?_eq_some hdSub)).1.1.1).1).1)
        have hrcD : rcodeJ (T.contains ·) d.body = true := by
          have hc := List.all_eq_true.mp hClosed d.name (List.contains_iff_mem.1 hsymT)
          rw [hdOpt] at hc
          exact hc
        obtain ⟨fnSub, extsSub, hlDSub, hffSub⟩ := fn_find_unique haSub hdSub
        obtain ⟨fnSel, extsSel, hlDSel, hffSel⟩ := fn_find_unique haSel hdSel
        obtain ⟨heqLower, hCallsSub⟩ := lowerDeclToFn_sigSwap (sigsOf sub) sub.externSigs
          (sigsOf sel) sel.externSigs hSigsAgree d 4096 hjcD hrcD
        rw [heqLower, hlDSub] at hlDSel
        cases hlDSel
        refine ⟨hffSel.trans hffSub.symm, ?_⟩
        intro fn hfn
        rw [hffSub] at hfn
        cases hfn
        exact hCallsSub fnSub extsSub hlDSub
      intro sym hsymMem
      have hsymT : T.contains sym = true := List.contains_iff_mem.2 hsymMem
      obtain ⟨hFindEq, hCallsFn⟩ := hFnAgree sym hsymT
      refine ⟨hFindEq, ?_⟩
      intro fn hfn args fuel oracle
      exact execFn_congr_on hgSel hgSub hFnAgree (hCallsFn fn hfn) args fuel oracle

/-! ## 4. Composed raw-`LNIR0` → `optimizeModule` → `selected` → `emitModuleLLVMExtAttr?` → `parseModule` → `execFn` -/

/-- Decidable production emission gate for cone `T` on target `arch`. -/
def pipeEmitDeclOK (extSig : Sig) (filePath : String) (raw : Module)
    (fb : List (String × String)) (S T : List String) (arch : TargetArch := .x86_64) : Bool :=
  pipeLowerDeclJOK extSig raw S T &&
    reachableGuard filePath raw fb T arch &&
    (emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch).isSome

/-- Decidable production emission gate for a single declaration `fn` via its optimized callee closure. -/
def pipeEmitFnOK (extSig : Sig) (filePath : String) (raw : Module)
    (fb : List (String × String)) (S : List String) (fn : String)
    (arch : TargetArch := .x86_64) : Bool :=
  S.contains fn &&
    (closeOver fn (optimizeModule raw).1).contains fn &&
    pipeEmitDeclOK extSig filePath raw fb S (closeOver fn (optimizeModule raw).1) arch

/-- **Production-connected per-declaration continuity theorem across optimization, hybrid cone
    selection (`BuildExe.closeNativeCone`), target extension-attribute LLVM emission
    (`ExtAttrs.emitModuleLLVMExtAttr?`), and textual round-trip parsing (`LLVMAst.parseModule`).** -/
theorem pipeline_emit_llvm_sim_decl {ext : ExtOracle} {extSig : Sig}
    (filePath : String) (raw : Module) (fb : List (String × String))
    (S T : List String) (arch : TargetArch)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hOK : pipeEmitDeclOK extSig filePath raw fb S T arch = true) :
    arch ≠ .hostUnknown ∧
    ∃ llText llSel llEmit,
      emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧
      lowerModuleChecked (selected filePath raw fb arch) arch = some llSel ∧
      parseModule llText = some llEmit ∧
      llEmit = annotateExtAttrs arch llSel ∧
      ∀ fn d roots env h Q vals args,
        raw.decls.find? (·.name == fn) = some d → fn ∈ S → fn ∈ T →
        pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
        bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
        OmniEval (progOf ext raw) env [] h d.body Q →
        ∃ d' fnEmit,
          (selected filePath raw fb arch).findDecl? fn = some d' ∧
          (optimizeModule raw).1.findDecl? fn = some d' ∧
          d'.params = d.params ∧
          llEmit.fns.find? (·.name == fn) = some fnEmit ∧
          ∀ k, 4097 * (topoJ (subOf (optimizeModule raw).1 T)).length + 4096 ≤ k →
            ∃ lv v ty,
              execFn llEmit fnEmit args (k + 1) = .returned (some lv) ∧
              Q v h ∧ ValLL ty v lv ∧
              llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy := by
  simp only [pipeEmitDeclOK, Bool.and_eq_true] at hOK
  obtain ⟨⟨hPipe, hReach⟩, hEmitSome⟩ := hOK
  obtain ⟨llText, hEmit⟩ := Option.isSome_iff_exists.1 hEmitSome
  obtain ⟨hArch, llSel, hlSel, hParse, _, hExecAttr⟩ :=
    emitExtAttr_continuity (selected filePath raw fb arch) arch llText hEmit
  obtain ⟨llSub, hlSub, hSim⟩ :=
    pipeline_lower_sim_declJ S T hX hN hE hD hPipe
  have hPipeParts := hPipe
  simp only [pipeLowerDeclJOK, Bool.and_eq_true] at hPipeParts
  obtain ⟨⟨⟨_, hClosed⟩, hModJ⟩, _⟩ := hPipeParts
  have hSup := superset_execFn_eq filePath raw fb T arch hReach hClosed hModJ hlSub hlSel
  refine ⟨hArch, llText, llSel, annotateExtAttrs arch llSel, hEmit, hlSel, hParse, rfl, ?_⟩
  intro fn d roots env h Q vals args hd hS hT hAdm hObs hb hAL hAN hO
  obtain ⟨d', fnSub, hdOpt, hps, hfnSub, hRunSub⟩ :=
    hSim fn d roots env h Q vals args hd hS hT hAdm hObs hb hAL hAN hO
  obtain ⟨dSel, hdSelFind, hdOptFind⟩ := guarded_lookup filePath raw fb T arch hReach fn hT
  unfold Module.findDecl? at hdOptFind
  rw [hdOpt] at hdOptFind
  cases hdOptFind
  obtain ⟨hFindSelSub, hExecSelSub⟩ := hSup fn hT
  have hfnSel : llSel.fns.find? (·.name == fn) = some fnSub := hFindSelSub.trans hfnSub
  have hfnEmit : (annotateExtAttrs arch llSel).fns.find? (·.name == fn) =
      some (annotated arch fnSub) := by
    rw [lookup_annot, hfnSel]
    rfl
  refine ⟨d', annotated arch fnSub, hdSelFind, hdOpt, hps, hfnEmit, ?_⟩
  intro k hk
  obtain ⟨lv, v, ty, hxSub, hQv, hvl, hty⟩ := hRunSub k hk
  refine ⟨lv, v, ty, ?_, hQv, hvl, hty⟩
  rw [hExecAttr fnSub args (k + 1) extOracle, hExecSelSub fnSub hfnSub args (k + 1) extOracle]
  exact hxSub

/-- **Single-function production emission continuity theorem** instantiated on
    `closeOver fn (optimizeModule raw).1`. -/
theorem pipeline_emit_llvm_sim_fn {ext : ExtOracle} {extSig : Sig}
    (filePath : String) (raw : Module) (fb : List (String × String))
    (S : List String) (fn : String) (arch : TargetArch)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hOK : pipeEmitFnOK extSig filePath raw fb S fn arch = true) :
    arch ≠ .hostUnknown ∧
    ∃ llText llSel llEmit,
      emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧
      lowerModuleChecked (selected filePath raw fb arch) arch = some llSel ∧
      parseModule llText = some llEmit ∧
      llEmit = annotateExtAttrs arch llSel ∧
      ∀ d roots env h Q vals args,
        raw.decls.find? (·.name == fn) = some d →
        pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
        bindParamList d.params vals [] = some env → ArgsLL d.params vals args → ArgsNorm vals →
        OmniEval (progOf ext raw) env [] h d.body Q →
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
  simp only [pipeEmitFnOK, Bool.and_eq_true] at hOK
  obtain ⟨⟨hS, hT⟩, hDeclOK⟩ := hOK
  obtain ⟨hArch, llText, llSel, llEmit, hEmit, hlSel, hParse, hEq, H⟩ :=
    pipeline_emit_llvm_sim_decl filePath raw fb S _ arch hX hN hE hD hDeclOK
  exact ⟨hArch, llText, llSel, llEmit, hEmit, hlSel, hParse, hEq,
    fun d roots env h Q vals args hd =>
      H fn d roots env h Q vals args hd
        (List.contains_iff_mem.1 hS) (List.contains_iff_mem.1 hT)⟩

/-! ## 5. Single-roundtrip kernel-reduction accelerator (`fastCone`, `wideLLVMSigs`, `pipeEmitFnOK_of_fast`) -/

/-- Pure syntactic callee-cone pruning step of `closeNativeCone` without invoking `parseModule`
    until the fixed point is reached. -/
def fastCone (externSigs : List (String × List LNIRType × LNIRType)) :
    Nat → List Decl → List (String × String) → List Decl × List (String × String)
  | 0, decls, fbs => (decls, fbs)
  | fuel + 1, decls, fbs =>
    let nativeNames := decls.map (·.name)
    let resolves (c : String) : Bool :=
      (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
      nativeNames.contains c || externSigs.any (·.1 == c)
    let validHere (d : Decl) : Bool :=
      !LeanNative.IR.LCNFIngest.isInitOrClosedSym d.name &&
      d.name != "_lean_main" &&
      d.body.callees.all resolves
    let (kept, dropped) := decls.partition validHere
    if dropped.isEmpty then (kept, fbs)
    else fastCone externSigs fuel kept
      (fbs ++ dropped.map (fun d => (d.name, "calls_fallback_or_entry")))

theorem closeNativeCone_eq_fastCone (arch : TargetArch)
    (externSigs : List (String × List LNIRType × LNIRType)) :
    ∀ (fuel : Nat) (decls : List Decl) (fbs : List (String × String)),
      (lowerModuleChecked
        { moduleName := "cone"
          decls := (fastCone externSigs fuel decls fbs).1
          externSigs := externSigs } arch).isSome = true →
      closeNativeCone arch externSigs (fun c => (lowerModuleChecked c arch).isSome) fuel decls fbs =
        fastCone externSigs fuel decls fbs
  | 0, _, _, _ => rfl
  | fuel + 1, decls, fbs, hOk => by
    simp only [fastCone] at hOk
    simp only [closeNativeCone, fastCone]
    let validHere (d : Decl) : Bool :=
      !LeanNative.IR.LCNFIngest.isInitOrClosedSym d.name &&
      d.name != "_lean_main" &&
      d.body.callees.all fun c =>
        (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
        (decls.map (·.name)).contains c || externSigs.any (·.1 == c)
    change (lowerModuleChecked
      { moduleName := "cone"
        decls := (if (decls.partition validHere).2.isEmpty then ((decls.partition validHere).1, fbs)
          else fastCone externSigs fuel (decls.partition validHere).1
            (fbs ++ (decls.partition validHere).2.map (fun d => (d.name, "calls_fallback_or_entry")))).1
        externSigs := externSigs } arch).isSome = true at hOk
    change (if (decls.partition validHere).2.isEmpty then _ else _) =
      (if (decls.partition validHere).2.isEmpty then _ else _)
    cases hd : (decls.partition validHere).2.isEmpty with
    | false =>
      rw [hd] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      exact closeNativeCone_eq_fastCone arch externSigs fuel (decls.partition validHere).1 _ hOk
    | true =>
      rw [hd] at hOk
      simp only [↓reduceIte] at hOk ⊢
      let kept := (decls.partition validHere).1
      obtain ⟨ll, hll⟩ := Option.isSome_iff_exists.1 hOk
      simp only [lowerModuleChecked, Option.bind] at hll
      cases ha : assembleModule { moduleName := "cone", decls := kept, externSigs := externSigs } arch with
      | none =>
        rw [ha] at hll
        cases hll
      | some ll0 =>
        obtain ⟨_, _, _, hall⟩ := assemble_inv_arch ha
        have hBadNil : (kept.partition fun d =>
            (lowerDeclToFn (kept.map fun d => (d.name, d.params.map (·.ty), d.retTy))
              d (externSigs := externSigs)).isSome).2 = [] := by
          rw [List.partition_eq_filter_filter, List.filter_eq_nil_iff]
          intro d hdMem
          obtain ⟨x, hx, _⟩ := hall d hdMem
          show ¬(!(lowerDeclToFn (sigsOf { moduleName := "cone", decls := kept, externSigs := externSigs })
            d 4096 externSigs).isSome) = true
          rw [hx]
          simp
        rw [hBadNil]
        change (if (!([] : List Decl).isEmpty) = true then _ else _) = _
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change (if (lowerModuleChecked { moduleName := "cone", decls := kept, externSigs := externSigs } arch).isSome = true
          then (kept, fbs) else _) = (kept, fbs)
        rw [hOk]
        rfl

private theorem assembleModule_congr {m1 m2 : Module} (arch : TargetArch)
    (hD : m1.decls = m2.decls) (hE : m1.externSigs = m2.externSigs) :
    assembleModule m1 arch = assembleModule m2 arch := by
  cases m1
  cases m2
  dsimp only at hD hE
  subst hD
  subst hE
  rfl

/-- True iff `annotateCallInstr` leaves `ins` unchanged: a non-intrinsic call whose return and every
    argument type require no extension attribute and which carries no return or argument attribute. -/
def wideCallInstr : LLVMInstr → Bool
  | .call _ retTy callee args _ retExtAttr argExtAttrs =>
    if isIntrinsicCallee callee then true
    else (PP.extAttrOfTy retTy).isNone && retExtAttr.isNone &&
      (args.all fun p => (PP.extAttrOfTy p.1).isNone) && argExtAttrs.isEmpty
  | _ => true

/-- True iff no function or extern signature in `ll` carries a narrow (`i1`/`i8`/`i16`) integer
    parameter or return type and no call site needs annotation (so `annotateExtAttrs arch ll = ll`
    identically). -/
def wideLLVMSigs (ll : LLVMModule) : Bool :=
  (ll.fns.all fun fn =>
    (PP.extAttrOfTy fn.retTy).isNone &&
    (fn.params.all fun p => (PP.extAttrOfTy p.ty).isNone) &&
    (fn.blocks.all fun b => b.body.all wideCallInstr)) &&
  (ll.externs.all fun e =>
    (PP.extAttrOfTy e.retTy).isNone &&
    e.paramExtAttrs.isEmpty &&
    e.paramTys.all fun ty => (PP.extAttrOfTy ty).isNone)

private theorem list_map_eq_self {α : Type _} (f : α → α) :
    ∀ (l : List α), (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x (by simp), list_map_eq_self f xs (fun y hy => h y (by simp [hy]))]

private theorem mergeArgAttrs_nil_all_none :
    ∀ (args : List (LLVMType × Operand)),
      args.all (fun p => (PP.extAttrOfTy p.1).isNone) = true →
      (mergeArgAttrs args []).all (fun a => a.isNone) = true
  | [], _ => rfl
  | (ty, _) :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [mergeArgAttrs, List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, mergeArgAttrs_nil_all_none ps h.2⟩

private theorem annotateCallInstr_eq_of_wide (ins : LLVMInstr) :
    wideCallInstr ins = true → annotateCallInstr ins = ins := by
  cases ins with
  | call dst? retTy callee args cc retExtAttr argExtAttrs =>
    intro h
    simp only [wideCallInstr] at h
    by_cases hi : isIntrinsicCallee callee = true
    · simp only [annotateCallInstr, hi, ↓reduceIte]
    · have hi' : isIntrinsicCallee callee = false := Bool.eq_false_iff.2 hi
      simp only [hi', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hRet, hRetAttr⟩, hArgs⟩, hAttrs⟩ := h
      have hRetNone : PP.extAttrOfTy retTy = none := Option.isNone_iff_eq_none.1 hRet
      have hRetAttrNone : retExtAttr = none := Option.isNone_iff_eq_none.1 hRetAttr
      have hAttrsNil : argExtAttrs = [] := List.isEmpty_iff.1 hAttrs
      subst hRetAttrNone hAttrsNil
      simp only [annotateCallInstr, hi', Bool.false_eq_true, ↓reduceIte, hRetNone]
      have hAll : (mergeArgAttrs args []).all (fun a => a.isNone) = true :=
        mergeArgAttrs_nil_all_none args hArgs
      unfold callArgExtAttrs
      simp only [hAll, ↓reduceIte]
      rfl
  | _ =>
    intro _
    rfl

theorem annotateExtAttrs_eq_of_wide (arch : TargetArch) (ll : LLVMModule)
    (hWide : wideLLVMSigs ll = true) :
    annotateExtAttrs arch ll = ll := by
  unfold annotateExtAttrs
  split
  · rfl
  · simp only [wideLLVMSigs, Bool.and_eq_true] at hWide
    obtain ⟨hFnsAll, hExtsAll⟩ := hWide
    have hFns : ∀ fn ∈ ll.fns,
        ((PP.extAttrOfTy fn.retTy).isNone = true ∧
          (fn.params.all fun p => (PP.extAttrOfTy p.ty).isNone) = true) ∧
          (fn.blocks.all fun b => b.body.all wideCallInstr) = true := by
      intro fn hfn
      have h := List.all_eq_true.mp hFnsAll fn hfn
      simp only [Bool.and_eq_true] at h
      exact h
    have hExts : ∀ e ∈ ll.externs,
        ((PP.extAttrOfTy e.retTy).isNone = true ∧ e.paramExtAttrs.isEmpty = true) ∧
          (e.paramTys.all fun ty => (PP.extAttrOfTy ty).isNone) = true := by
      intro e he
      have h := List.all_eq_true.mp hExtsAll e he
      simp only [Bool.and_eq_true] at h
      exact h
    have hMapFns : (ll.fns.map fun fn : LLVMFn =>
        { fn with
          retExtAttr := fn.retExtAttr <|> PP.extAttrOfTy fn.retTy
          params := fn.params.map fun p =>
            if p.attrs.isEmpty then { p with attrs := (PP.extAttrOfTy p.ty).toList } else p
          blocks := fn.blocks.map annotateBlock }) =
        ll.fns := by
      apply list_map_eq_self
      intro fn hfn
      obtain ⟨⟨hRet, hPsAll⟩, hBlksAll⟩ := hFns fn hfn
      have hPs := List.all_eq_true.mp hPsAll
      have hBlks := List.all_eq_true.mp hBlksAll
      have hRetNone : PP.extAttrOfTy fn.retTy = none := Option.isNone_iff_eq_none.1 hRet
      have hPsEq : (fn.params.map fun p : LLVMParam =>
          if p.attrs.isEmpty then { p with attrs := (PP.extAttrOfTy p.ty).toList } else p) =
          fn.params := by
        apply list_map_eq_self
        intro p hp
        have hpNone : PP.extAttrOfTy p.ty = none := Option.isNone_iff_eq_none.1 (hPs p hp)
        rw [hpNone]
        cases ha : p.attrs with
        | nil =>
          cases p
          dsimp only at ha
          subst ha
          rfl
        | cons _ _ => rfl
      have hBlksEq : (fn.blocks.map annotateBlock) = fn.blocks := by
        apply list_map_eq_self
        intro b hb
        have hBody := List.all_eq_true.mp (hBlks b hb)
        have hBodyEq : (b.body.map annotateCallInstr) = b.body := by
          apply list_map_eq_self
          intro i hi
          exact annotateCallInstr_eq_of_wide i (hBody i hi)
        cases b
        dsimp only at hBodyEq ⊢
        simp only [annotateBlock, hBodyEq]
      cases fn with
      | mk nm rt ps cc blks rea =>
        dsimp only at hRetNone hPsEq hBlksEq ⊢
        rw [hRetNone, hPsEq, hBlksEq]
        cases rea <;> rfl
    have hZipAllNone : ∀ (tys : List LLVMType),
        (∀ ty ∈ tys, (PP.extAttrOfTy ty).isNone = true) →
        (((tys.zip (List.replicate tys.length (none : Option ParamAttr))).map
          fun (ty, a) => a <|> PP.extAttrOfTy ty).all (fun a => a.isNone)) = true := by
      intro tys
      induction tys with
      | nil => intro _; rfl
      | cons ty rest iht =>
        intro htys
        have h0 : PP.extAttrOfTy ty = none := Option.isNone_iff_eq_none.1 (htys ty (by simp))
        rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, List.all_cons]
        dsimp only
        rw [h0]
        exact iht (fun t ht => htys t (by simp [ht]))
    have hMapExts : (ll.externs.map fun e : LLVMExtern =>
        let pa := (e.paramTys.zip (e.paramExtAttrs ++ List.replicate e.paramTys.length none)).map
          fun (ty, a) => a <|> PP.extAttrOfTy ty
        { e with
          retExtAttr := e.retExtAttr <|> PP.extAttrOfTy e.retTy
          paramExtAttrs := if pa.all (fun a => a.isNone) then [] else pa }) =
        ll.externs := by
      apply list_map_eq_self
      intro e he
      obtain ⟨⟨hRet, hPaEmpty⟩, hTysAll⟩ := hExts e he
      have hTys := List.all_eq_true.mp hTysAll
      have hRetNone : PP.extAttrOfTy e.retTy = none := Option.isNone_iff_eq_none.1 hRet
      have hPaNil : e.paramExtAttrs = [] := List.isEmpty_iff.1 hPaEmpty
      cases e with
      | mk nm rt ptys rea pea =>
        dsimp only at hRetNone hPaNil hTys ⊢
        subst hPaNil
        have hAN := hZipAllNone ptys hTys
        rw [List.nil_append, hRetNone, hAN]
        cases rea <;> rfl
    cases ll
    simp only [hMapExts, hMapFns]

def checkValidIdent (s : String) : Bool :=
  !s.toList.isEmpty && s.toList.all isIdentChar

def checkValidHeaderStr (s : String) : Bool :=
  s.toList.all (fun c => c != '"' && c != '\n')

def checkValidAlign (a : Nat) : Bool :=
  (a == 0) || isPow2 a

def checkIsAggregateOrVoid : LLVMType → Bool
  | .void | .structFields _ _ | .array _ _ | .vec _ _ => true
  | .int _ | .float _ | .ptr _ => false

def checkIsIntTy (w : IntWidth) : LLVMType → Bool
  | .int w' => w' == w
  | _ => false

def checkIsF64Ty : LLVMType → Bool
  | .float .f64 => true
  | _ => false

def checkWellFormedOp (ty : LLVMType) : Operand → Bool
  | .reg r => checkValidIdent r
  | .global g => checkValidIdent g
  | .constInt w _ => checkIsIntTy w ty
  | .constFloat .f64 _ => checkIsF64Ty ty
  | .constFloat .f32 _ => false
  | .constNull => match ty with | .ptr _ => true | _ => false
  | .constUndef => true
  | .constZero => checkIsAggregateOrVoid ty
  | .poison => true
  | .aggNil | .aggCons _ _ => false

def checkWellFormedRawOp (ty : LLVMType) : Operand → Bool
  | .reg r => checkValidIdent r
  | .global g => checkValidIdent g
  | .constInt w _ => checkIsIntTy w ty
  | .constFloat .f64 _ => checkIsF64Ty ty
  | .constFloat .f32 _ => false
  | .constNull | .constUndef | .constZero | .poison => true
  | .aggNil | .aggCons _ _ => false

def checkVecOp : Operand → Bool
  | .reg r => checkValidIdent r
  | .global g => checkValidIdent g
  | .constZero | .poison => true
  | _ => false

/-- Decidable mirror of `Parse.KnownCallExtAttrs` for call-site extension attributes. -/
def checkKnownCallExtAttrs (args : List (LLVMType × Operand)) (retExtAttr : Option ParamAttr)
    (argExtAttrs : List (Option ParamAttr)) : Bool :=
  decide (retExtAttr = none ∨ retExtAttr = some .zeroext ∨ retExtAttr = some .signext) &&
    decide (∀ a ∈ argExtAttrs, a = none ∨ a = some .zeroext ∨ a = some .signext) &&
    decide (¬ argExtAttrs.all (fun a => a.isNone) ∨ argExtAttrs = []) &&
    decide (argExtAttrs = [] ∨ argExtAttrs.length = args.length)

def checkWellFormedInstr : LLVMInstr → Bool
  | .alloca dst _ align => checkValidIdent dst && checkValidAlign align
  | .load dst _ _ ptrOp align as_ =>
    checkValidIdent dst && checkWellFormedRawOp (.ptr as_) ptrOp && checkValidAlign align
  | .store _ ty valOp ptrOp align as_ =>
    checkWellFormedOp ty valOp && checkWellFormedRawOp (.ptr as_) ptrOp && checkValidAlign align
  | .add dst _ w aOp bOp | .sub dst _ w aOp bOp | .mul dst _ w aOp bOp
  | .udiv dst _ w aOp bOp | .sdiv dst _ w aOp bOp | .urem dst w aOp bOp | .srem dst w aOp bOp
  | .and_ dst w aOp bOp | .or_ dst w aOp bOp | .xor dst w aOp bOp
  | .shl dst _ w aOp bOp | .lshr dst _ w aOp bOp | .ashr dst _ w aOp bOp =>
    checkValidIdent dst && checkWellFormedRawOp (.int w) aOp && checkWellFormedRawOp (.int w) bOp
  | .icmp dst _ ty aOp bOp =>
    checkValidIdent dst && checkWellFormedRawOp ty aOp && checkWellFormedRawOp ty bOp
  | .fadd dst fw aOp bOp | .fsub dst fw aOp bOp | .fmul dst fw aOp bOp | .fdiv dst fw aOp bOp
  | .fcmp dst _ fw aOp bOp =>
    checkValidIdent dst && checkWellFormedRawOp (.float fw) aOp && checkWellFormedRawOp (.float fw) bOp
  | .zext dst sw op _ | .sext dst sw op _ | .trunc dst sw op _ =>
    checkValidIdent dst && checkWellFormedRawOp (.int sw) op
  | .bitcast dst srcTy op _ =>
    checkValidIdent dst && checkWellFormedOp srcTy op
  | .inttoptr dst sw op _ =>
    checkValidIdent dst && checkWellFormedRawOp (.int sw) op
  | .ptrtoint dst as_ op _ =>
    checkValidIdent dst && checkWellFormedRawOp (.ptr as_) op
  | .getelementptr dst _ _ baseOp idxs as_ =>
    checkValidIdent dst && checkWellFormedRawOp (.ptr as_) baseOp &&
      idxs.all fun p => checkWellFormedRawOp (.int p.1) p.2
  | .select dst condOp ty tOp eOp =>
    checkValidIdent dst && checkWellFormedRawOp (.int .i1) condOp &&
      checkWellFormedOp ty tOp && checkWellFormedOp ty eOp
  | .call dst? _ callee args _ retExtAttr argExtAttrs =>
    ((match dst? with | none => true | some d => checkValidIdent d) &&
      checkValidIdent callee && (args.all fun p => checkWellFormedOp p.1 p.2)) &&
      checkKnownCallExtAttrs args retExtAttr argExtAttrs
  | .atomicrmw dst _ ptrOp ty valOp _ align as_ =>
    checkValidIdent dst && checkWellFormedRawOp (.ptr as_) ptrOp &&
      checkWellFormedOp ty valOp && checkValidAlign align
  | .insertelement dst n et vecOp elemOp idxW idxOp =>
    checkValidIdent dst && checkWellFormedOp (.vec n et) vecOp &&
      checkWellFormedOp et elemOp && checkWellFormedRawOp (.int idxW) idxOp
  | .extractelement dst n et vecOp idxW idxOp =>
    checkValidIdent dst && checkWellFormedOp (.vec n et) vecOp &&
      checkWellFormedRawOp (.int idxW) idxOp
  | .shufflevector dst n m et aOp bOp _ =>
    checkValidIdent dst && checkWellFormedOp (.vec n et) aOp && checkWellFormedOp (.vec m et) bOp
  | .insertvalue dst ty aggOp elemTy elemOp _ =>
    checkValidIdent dst && checkWellFormedOp ty aggOp && checkWellFormedOp elemTy elemOp
  | .extractvalue dst ty aggOp _ =>
    checkValidIdent dst && checkWellFormedOp ty aggOp
  | .vbin dst _ _ _ aOp bOp =>
    checkValidIdent dst && checkVecOp aOp && checkVecOp bOp

def checkWellFormedTerm : Terminator → Bool
  | .br lbl => checkValidIdent lbl
  | .condBr condOp tLbl eLbl =>
    checkWellFormedRawOp (.int .i1) condOp && checkValidIdent tLbl && checkValidIdent eLbl
  | .switch w scrutOp defLbl cases =>
    checkWellFormedRawOp (.int w) scrutOp && checkValidIdent defLbl &&
      cases.all fun c => checkValidIdent c.2
  | .ret none => true
  | .ret (some (ty, op)) => decide (ty ≠ .void) && checkWellFormedOp ty op
  | .unreachable => true

def checkWellFormedPhi (p : PhiNode) : Bool :=
  checkValidIdent p.dst && !p.incomings.isEmpty &&
    p.incomings.all fun arm => checkWellFormedOp p.ty arm.1 && checkValidIdent arm.2

def checkWellFormedBlock (b : LLVMBlock) : Bool :=
  checkValidIdent b.label &&
    b.phis.all checkWellFormedPhi &&
    b.body.all checkWellFormedInstr &&
    checkWellFormedTerm b.term

def checkWellFormedFn (fn : LLVMFn) : Bool :=
  checkValidIdent fn.name &&
    fn.params.all (fun p => checkValidIdent p.name) &&
    !fn.blocks.isEmpty &&
    fn.blocks.all checkWellFormedBlock &&
    decide (fn.retExtAttr = none ∨ fn.retExtAttr = some .zeroext ∨ fn.retExtAttr = some .signext)

def checkWellFormedGlobal (g : LLVMGlobal) : Bool :=
  checkValidIdent g.name && checkValidAlign g.align &&
    match g.init with
    | none => decide (g.linkage = .external)
    | some op => checkWellFormedOp g.ty op

def checkKnownExtAttrs (e : LLVMExtern) : Bool :=
  decide (e.retExtAttr = none ∨ e.retExtAttr = some .zeroext ∨ e.retExtAttr = some .signext) &&
    decide (∀ a ∈ e.paramExtAttrs, a = none ∨ a = some .zeroext ∨ a = some .signext) &&
    decide (¬ e.paramExtAttrs.all (fun a => a.isNone) ∨ e.paramExtAttrs = []) &&
    decide (e.paramExtAttrs = [] ∨ e.paramExtAttrs.length = e.paramTys.length)

def checkWellFormedExtern (e : LLVMExtern) : Bool :=
  checkValidIdent e.name && checkKnownExtAttrs e

/-- Total structural checker for `LLVMAst.WellFormed` (avoids running the character-stream parser
    in kernel reduction while discharging `verifyModuleRoundtrip` via `ppModule_roundtrip`). -/
def checkWellFormed (m : LLVMModule) : Bool :=
  checkValidHeaderStr m.dataLayout &&
    checkValidHeaderStr m.triple &&
    m.globals.all checkWellFormedGlobal &&
    m.externs.all checkWellFormedExtern &&
    m.fns.all checkWellFormedFn

private theorem validIdent_of_check {s : String} (h : checkValidIdent s = true) : ValidIdent s := by
  simp only [checkValidIdent, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

private theorem validHeaderStr_of_check {s : String} (h : checkValidHeaderStr s = true) :
    ValidHeaderStr s := by
  simp only [checkValidHeaderStr, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h

private theorem validAlign_of_check {a : Nat} (h : checkValidAlign a = true) : ValidAlign a := by
  simp only [checkValidAlign, Bool.or_eq_true, beq_iff_eq] at h
  exact h

private theorem wfOp_of_check {ty : LLVMType} {op : Operand}
    (h : checkWellFormedOp ty op = true) : WellFormedOp ty op := by
  cases op with
  | reg r => exact validIdent_of_check h
  | global g => exact validIdent_of_check h
  | constInt w _ =>
    cases ty <;> simp [checkWellFormedOp, checkIsIntTy, WellFormedOp] at h ⊢
    exact h
  | constFloat fw _ =>
    cases fw with
    | f32 => cases h
    | f64 =>
      cases ty with
      | float fw' =>
        cases fw' <;> simp [checkWellFormedOp, checkIsF64Ty, WellFormedOp] at h ⊢
      | _ => cases h
  | constNull =>
    cases ty <;> simp [checkWellFormedOp, WellFormedOp] at h ⊢
  | constUndef | poison => trivial
  | constZero =>
    cases ty <;> simp [checkWellFormedOp, checkIsAggregateOrVoid, WellFormedOp, IsAggregateOrVoid] at h ⊢
  | aggNil | aggCons _ _ => cases h

private theorem wfRawOp_of_check {ty : LLVMType} {op : Operand}
    (h : checkWellFormedRawOp ty op = true) : WellFormedRawOp ty op := by
  cases op with
  | reg r => exact validIdent_of_check h
  | global g => exact validIdent_of_check h
  | constInt w _ =>
    cases ty <;> simp [checkWellFormedRawOp, checkIsIntTy, WellFormedRawOp] at h ⊢
    exact h
  | constFloat fw _ =>
    cases fw with
    | f32 => cases h
    | f64 =>
      cases ty with
      | float fw' =>
        cases fw' <;> simp [checkWellFormedRawOp, checkIsF64Ty, WellFormedRawOp] at h ⊢
      | _ => cases h
  | constNull | constUndef | constZero | poison => trivial
  | aggNil | aggCons _ _ => cases h

private theorem wfVecOp_of_check {n : Nat} {w : IntWidth} {op : Operand}
    (h : checkVecOp op = true) : VecOperandWellFormed n w op := by
  cases op <;> try cases h
  all_goals first | exact validIdent_of_check h | trivial

private theorem wfInstr_of_check {ins : LLVMInstr}
    (h : checkWellFormedInstr ins = true) : WellFormedInstr ins := by
  cases ins <;> simp only [checkWellFormedInstr, Bool.and_eq_true, List.all_eq_true] at h
  · exact ⟨validIdent_of_check h.1, validAlign_of_check h.2⟩
  · exact ⟨validIdent_of_check h.1.1, wfRawOp_of_check h.1.2, validAlign_of_check h.2⟩
  · exact ⟨wfOp_of_check h.1.1, wfRawOp_of_check h.1.2, validAlign_of_check h.2⟩
  case getelementptr =>
    exact ⟨validIdent_of_check h.1.1, wfRawOp_of_check h.1.2, fun p hp => wfRawOp_of_check (h.2 p hp)⟩
  case select =>
    exact ⟨validIdent_of_check h.1.1.1, wfRawOp_of_check h.1.1.2, wfOp_of_check h.1.2, wfOp_of_check h.2⟩
  case call dst? _ _ _ _ retExtAttr argExtAttrs =>
    refine ⟨?_, validIdent_of_check h.1.1.2, fun p hp => wfOp_of_check (h.1.2 p hp), ?_⟩
    · intro d hd
      subst hd
      exact validIdent_of_check h.1.1.1
    · simp only [checkKnownCallExtAttrs, Bool.and_eq_true] at h
      exact ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩
  case atomicrmw =>
    exact ⟨validIdent_of_check h.1.1.1, wfRawOp_of_check h.1.1.2, wfOp_of_check h.1.2, validAlign_of_check h.2⟩
  case insertelement =>
    exact ⟨validIdent_of_check h.1.1.1, wfOp_of_check h.1.1.2, wfOp_of_check h.1.2, wfRawOp_of_check h.2⟩
  case extractelement =>
    exact ⟨validIdent_of_check h.1.1, wfOp_of_check h.1.2, wfRawOp_of_check h.2⟩
  case shufflevector | insertvalue =>
    exact ⟨validIdent_of_check h.1.1, wfOp_of_check h.1.2, wfOp_of_check h.2⟩
  case extractvalue | bitcast =>
    exact ⟨validIdent_of_check h.1, wfOp_of_check h.2⟩
  case zext | sext | trunc | inttoptr | ptrtoint =>
    exact ⟨validIdent_of_check h.1, wfRawOp_of_check h.2⟩
  case vbin =>
    exact ⟨validIdent_of_check h.1.1, wfVecOp_of_check h.1.2, wfVecOp_of_check h.2⟩
  all_goals exact ⟨validIdent_of_check h.1.1, wfRawOp_of_check h.1.2, wfRawOp_of_check h.2⟩

private theorem wfTerm_of_check {t : Terminator}
    (h : checkWellFormedTerm t = true) : WellFormedTerm t := by
  cases t with
  | br lbl => exact validIdent_of_check h
  | condBr _ _ _ =>
    simp only [checkWellFormedTerm, Bool.and_eq_true] at h
    exact ⟨wfRawOp_of_check h.1.1, validIdent_of_check h.1.2, validIdent_of_check h.2⟩
  | switch _ _ _ _ =>
    simp only [checkWellFormedTerm, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨wfRawOp_of_check h.1.1, validIdent_of_check h.1.2, fun c hc => validIdent_of_check (h.2 c hc)⟩
  | ret r =>
    cases r with
    | none => trivial
    | some p =>
      simp only [checkWellFormedTerm, Bool.and_eq_true] at h
      exact ⟨of_decide_eq_true h.1, wfOp_of_check h.2⟩
  | unreachable => trivial

theorem wellFormed_of_check {m : LLVMModule} (h : checkWellFormed m = true) : WellFormed m := by
  simp only [checkWellFormed, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨validHeaderStr_of_check h.1.1.1.1, validHeaderStr_of_check h.1.1.1.2,
    fun g hg => ?_, fun e he => ?_, fun fn hfn => ?_⟩
  · have hg' := h.1.1.2 g hg
    simp only [checkWellFormedGlobal, Bool.and_eq_true] at hg'
    refine ⟨validIdent_of_check hg'.1.1, validAlign_of_check hg'.1.2, ?_⟩
    cases hi : g.init with
    | none => rw [hi] at hg'; exact of_decide_eq_true hg'.2
    | some op => rw [hi] at hg'; exact wfOp_of_check hg'.2
  · have he' := h.1.2 e he
    simp only [checkWellFormedExtern, checkKnownExtAttrs, Bool.and_eq_true] at he'
    exact ⟨validIdent_of_check he'.1, he'.2.1.1.1, he'.2.1.1.2, he'.2.1.2, he'.2.2⟩
  · have hf' := h.2 fn hfn
    simp only [checkWellFormedFn, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true] at hf'
    refine ⟨validIdent_of_check hf'.1.1.1.1, fun p hp => validIdent_of_check (hf'.1.1.1.2 p hp),
      hf'.1.1.2, fun b hb => ?_, hf'.2⟩
    have hb' := hf'.1.2 b hb
    simp only [checkWellFormedBlock, Bool.and_eq_true, List.all_eq_true] at hb'
    refine ⟨validIdent_of_check hb'.1.1.1, fun p hp => ?_,
      fun ins hi => wfInstr_of_check (hb'.1.2 ins hi), wfTerm_of_check hb'.2⟩
    have hp' := hb'.1.1.2 p hp
    simp only [checkWellFormedPhi, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true] at hp'
    exact ⟨validIdent_of_check hp'.1.1, hp'.1.2, fun arm ha =>
      ⟨wfOp_of_check (hp'.2 arm ha).1, validIdent_of_check (hp'.2 arm ha).2⟩⟩

/-- Discharges `verifyModuleRoundtrip m = some m` via `ppModule_roundtrip` from `checkWellFormed`. -/
theorem verifyModuleRoundtrip_of_checkWellFormed {m : LLVMModule}
    (h : checkWellFormed m = true) :
    verifyModuleRoundtrip m = some m := by
  simp [verifyModuleRoundtrip, ppModule_roundtrip m (wellFormed_of_check h)]

/-- Structural fragment + `WellFormed` check implying `(lowerModuleFrag m).isSome = true`
    without running `parseModule` in kernel reduction. -/
def checkLowerModuleFragWF (m : Module) : Bool :=
  lfModule m &&
  match assembleModule m .x86_64 with
  | none => false
  | some ll => checkWellFormed ll

theorem lowerModuleFrag_isSome_of_check {m : Module}
    (h : checkLowerModuleFragWF m = true) :
    (lowerModuleFrag m).isSome = true := by
  unfold checkLowerModuleFragWF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hlf, haWf⟩ := h
  simp only [lowerModuleFrag, hlf, ↓reduceIte]
  cases ha : assembleModule m .x86_64 with
  | none =>
    rw [ha] at haWf
    cases haWf
  | some ll =>
    rw [ha] at haWf
    simp [lowerModuleChecked, ha, verifyModuleRoundtrip_of_checkWellFormed haWf]

/-- Fast parser-free decidable sufficient check for `pipeEmitFnOK`: certifies roundtrip via
    structural `checkWellFormed` + `ppModule_roundtrip` (Spec Card L4-2) with zero `parseModule`
    invocations during kernel reduction. -/
def fastPipeEmitFnOK (extSig : Sig) (raw : Module)
    (fb : List (String × String)) (S : List String) (fn : String)
    (arch : TargetArch := .x86_64) : Bool :=
  (arch != .hostUnknown) &&
  let opt := optimizeModuleCore raw
  let T := closeOver fn opt
  let kept := (fastCone opt.externSigs (opt.decls.length + 1) opt.decls fb).1
  let coneMod : Module := { moduleName := "cone", decls := kept, externSigs := opt.externSigs }
  S.contains fn &&
  T.contains fn &&
  decide (opt.decls.map Decl.name).Nodup &&
  nativeGuard coneMod T &&
  pipeOwnOK extSig raw S &&
  closedBJ T opt &&
  callModJOK (subOf opt T) &&
  checkLowerModuleFragWF (subOf opt T) &&
  match assembleModule coneMod arch with
  | none => false
  | some ll =>
    checkWellFormed ll &&
      (wideLLVMSigs ll || checkWellFormed (annotateExtAttrs arch ll))

/-- Soundness of `fastPipeEmitFnOK`: implies the full production `pipeEmitFnOK`. -/
theorem pipeEmitFnOK_of_fast {extSig : Sig} {raw : Module}
    {fb : List (String × String)} {S : List String} {fn : String} {arch : TargetArch}
    (filePath : String)
    (hFast : fastPipeEmitFnOK extSig raw fb S fn arch = true) :
    pipeEmitFnOK extSig filePath raw fb S fn arch = true := by
  unfold fastPipeEmitFnOK at hFast
  dsimp only at hFast
  simp only [Bool.and_eq_true] at hFast
  obtain ⟨hArchB, ⟨⟨⟨⟨⟨⟨⟨⟨hS, hT⟩, hNodup⟩, hNatG⟩, hOwn⟩, hClosed⟩, hModJ⟩, hFragWf⟩, hAssmV⟩⟩ := hFast
  have hFrag : (lowerModuleFrag (subOf (optimizeModuleCore raw)
      (closeOver fn (optimizeModuleCore raw)))).isSome = true :=
    lowerModuleFrag_isSome_of_check hFragWf
  let opt := optimizeModuleCore raw
  let T := closeOver fn opt
  let kept := (fastCone opt.externSigs (opt.decls.length + 1) opt.decls fb).1
  let coneMod : Module := { moduleName := "cone", decls := kept, externSigs := opt.externSigs }
  cases ha : assembleModule coneMod arch with
  | none =>
    rw [ha] at hAssmV
    cases hAssmV
  | some ll =>
    rw [ha] at hAssmV
    dsimp only at hAssmV
    simp only [Bool.and_eq_true] at hAssmV
    obtain ⟨hWfLl, hAttrWf⟩ := hAssmV
    have hv : verifyModuleRoundtrip ll = some ll :=
      verifyModuleRoundtrip_of_checkWellFormed hWfLl
    have hConeChecked : lowerModuleChecked coneMod arch = some ll := by
      simp [lowerModuleChecked, ha, hv]
    have hConeEq := closeNativeCone_eq_fastCone arch opt.externSigs
      (opt.decls.length + 1) opt.decls fb (by rw [hConeChecked]; rfl)
    have hSelDecls : (selected filePath raw fb arch).decls = coneMod.decls := by
      show (closeNativeCone arch opt.externSigs
        (fun c => (lowerModuleChecked c arch).isSome)
        (opt.decls.length + 1) opt.decls fb).1 = kept
      rw [hConeEq]
    have hSelExts : (selected filePath raw fb arch).externSigs = coneMod.externSigs := rfl
    have hSelChecked : lowerModuleChecked (selected filePath raw fb arch) arch = some ll := by
      simp only [lowerModuleChecked]
      rw [assembleModule_congr arch hSelDecls hSelExts]
      exact hConeChecked
    have hNatSel : nativeGuard (selected filePath raw fb arch) T = true := by
      unfold nativeGuard Module.findDecl? at hNatG ⊢
      rw [hSelDecls]
      exact hNatG
    have hEmitSome : (emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch).isSome = true := by
      cases arch with
      | hostUnknown => cases hArchB
      | x86_64 | arm64 | riscv64 | macosArm64 | macosX86_64 =>
        simp only [emitModuleLLVMExtAttr?, hSelChecked, Option.bind]
        rcases Bool.or_eq_true_iff.1 hAttrWf with hWide | hWfAnn
        · simp only [verifyAnnotatedExtAttrs?, annotateExtAttrs_eq_of_wide _ _ hWide, hv]
          rfl
        · simp [verifyAnnotatedExtAttrs?, verifyModuleRoundtrip_of_checkWellFormed hWfAnn]
    unfold pipeEmitFnOK pipeEmitDeclOK pipeLowerDeclJOK reachableGuard
    rw [← optimizeModuleCore_eq]
    simp only [Bool.and_eq_true]
    exact ⟨⟨hS, hT⟩, ⟨⟨⟨⟨hOwn, hClosed⟩, hModJ⟩, hFrag⟩, ⟨hNodup, hNatSel⟩⟩, hEmitSome⟩

/-! ## 6. Two-sided hybrid witness: unlowerable sibling dropped by `closeNativeCone`, `.jp` retained -/

/-- Sibling declaration calling an undeclared symbol so whole-module `lowerModuleChecked` fails
    while `BuildExe.closeNativeCone` drops `jpBadSibling` and retains `jpInlStep` + `jpInlTwice`. -/
def jpBadSibling : Decl where
  name := "badSibling"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .call 1 (.scalar .i64) "undeclared_missing_extern" [0] (.ret 1)

def jpHybridWitModule : Module :=
  { moduleName := "jp_hybrid_wit", decls := [jpInlStep, jpInlTwice, jpBadSibling] }

set_option maxRecDepth 65536 in
/-- Whole-module lowering fails (`= none`) on the unpruned optimized module, and `pipeEmitFnOK`
    refuses the dropped declaration `"badSibling"` (`= false`). -/
theorem jpHybridWit_rejected_controls :
    lowerModuleChecked (optimizeModuleCore jpHybridWitModule) .x86_64 = none ∧
    pipeEmitFnOK (fun _ _ => ([], false)) "jp_hybrid_wit" jpHybridWitModule []
      ["step", "twice", "badSibling"] "badSibling" .x86_64 = false := by
  refine ⟨?_, ?_⟩
  · have hAssm : assembleModule (optimizeModuleCore jpHybridWitModule) .x86_64 = none := by
      decide +kernel
    simp [lowerModuleChecked, hAssm]
  · have hPipeFalse : pipeLowerDeclJOK (fun _ _ => ([], false)) jpHybridWitModule
        ["step", "twice", "badSibling"]
        (closeOver "badSibling" (optimizeModuleCore jpHybridWitModule)) = false := by
      unfold pipeLowerDeclJOK
      rw [← optimizeModuleCore_eq]
      have hFrag : (lowerModuleFrag
          (subOf (optimizeModuleCore jpHybridWitModule)
            (closeOver "badSibling" (optimizeModuleCore jpHybridWitModule)))).isSome = false := by
        simp only [lowerModuleFrag]
        split
        · have hA : assembleModule (subOf (optimizeModuleCore jpHybridWitModule)
              (closeOver "badSibling" (optimizeModuleCore jpHybridWitModule))) .x86_64 = none := by
            decide +kernel
          simp [lowerModuleChecked, hA]
        · rfl
      simp [hFrag]
    unfold pipeEmitFnOK pipeEmitDeclOK
    rw [← optimizeModuleCore_eq]
    simp [hPipeFalse]

set_option maxRecDepth 65536 in
/-- `BuildExe.closeNativeCone` (`selected`) drops `jpBadSibling`, retains `"twice"` (whose
    optimized body uses a `.jp`/`.jmp` join point and a default `cases` arm), and passes
    `pipeEmitFnOK` on `.x86_64`. -/
theorem jpHybridWit_twice_pipeEmitFnOK :
    pipeEmitFnOK (fun _ _ => ([], false)) "jp_hybrid_wit" jpHybridWitModule []
      ["step", "twice"] "twice" .x86_64 = true :=
  pipeEmitFnOK_of_fast "jp_hybrid_wit" (by decide +kernel)

private theorem jpInlTwice_adm (x : BitVec 64) :
    pipeOwnAdm "twice" jpInlTwice.params [] (VarEnv.bind [] 0 (.word .i64 x)) ({} : Heap) := by
  have hWF : HeapWF ({} : Heap) := callAdm_empty.1.1
  have noPtr : ∀ v a, (VarEnv.bind [] 0 (.word .i64 x)).lookup? v ≠ some (.ptr a) := by
    intro v a
    by_cases h0 : v = 0
    · subst h0
      simp [VarEnv.bind, VarEnv.lookup?]
    · simp [VarEnv.bind, VarEnv.lookup?, List.find?, Ne.symm h0]
  have hNP : ∀ v a, (VarEnv.bind [] 0 (.word .i64 x)).lookup? v = some (.ptr a) →
      a < ({} : Heap).nextAddr :=
    fun v a hv => (noPtr v a hv).elim
  refine ⟨⟨⟨hWF, hNP, by simp, [],
    ⟨hWF.1, hWF.2.1, fun _ => by
      simp [ownedVals, jpInlTwice, VarEnv.bind, VarEnv.lookup?, pc, refs, refsL, rcOf, Heap.lookup?]⟩,
    by simp, by simp [jpInlTwice],
    fun r _ _ => noPtr r.id,
    by simp [jpInlTwice, VarEnv.bind, VarEnv.lookup?, ObjShaped]⟩,
    callAdm_empty.2.1,
    fun v hx => by
      have hv0 : v ≠ 0 := fun e => hx (by simp [jpInlTwice, e])
      simp [VarEnv.bind, VarEnv.lookup?, List.find?, Ne.symm hv0],
    by simp [jpInlTwice, VarEnv.bind, VarEnv.lookup?]⟩,
    hWF, hNP, by simp,
    fun p hp => by
      simp [VarEnv.bind] at hp
      subst hp
      exact LeanNative.Proofs.Passes.AiPccJoinProofs.i64_clamp x,
    by simp [HeapNorm]⟩

private theorem jpHybridWit_omni_zero :
    OmniEval (progOf (fun _ _ _ _ => False) jpHybridWitModule)
      (VarEnv.bind [] 0 (.word .i64 0#64)) [] {} jpInlTwice.body
      (fun v _ => v = .word .i64 11#64) := by
  refine OmniEval.callInternal (d := jpInlStep) (argVals := [.word .i64 0#64])
    (Qmid := fun v _ => v = .word .i64 1#64) rfl rfl rfl ?_ ?_
  · refine OmniEval.cases (scrutVal := .word .i64 0#64) rfl rfl ?_
    exact OmniEval.letLit (OmniEval.ret rfl rfl rfl)
  · intro v _ hv
    subst hv
    refine OmniEval.letLit ?_
    exact OmniEval.letOp (argVals := [.word .i64 1#64, .word .i64 10#64]) rfl rfl
      (OmniEval.ret rfl rfl rfl)

private theorem jpHybridWit_omni_five :
    OmniEval (progOf (fun _ _ _ _ => False) jpHybridWitModule)
      (VarEnv.bind [] 0 (.word .i64 5#64)) [] {} jpInlTwice.body
      (fun v _ => v = .word .i64 17#64) := by
  refine OmniEval.callInternal (d := jpInlStep) (argVals := [.word .i64 5#64])
    (Qmid := fun v _ => v = .word .i64 7#64) rfl rfl rfl ?_ ?_
  · refine OmniEval.cases (scrutVal := .word .i64 5#64) rfl rfl ?_
    refine OmniEval.letLit ?_
    exact OmniEval.letOp (argVals := [.word .i64 5#64, .word .i64 2#64]) rfl rfl
      (OmniEval.ret rfl rfl rfl)
  · intro v _ hv
    subst hv
    refine OmniEval.letLit ?_
    exact OmniEval.letOp (argVals := [.word .i64 7#64, .word .i64 10#64]) rfl rfl
      (OmniEval.ret rfl rfl rfl)

/-- **End-to-end non-vacuity witness for `pipeline_emit_llvm_sim_fn`**:
    from raw `jpHybridWitModule`, production `selected` + `emitModuleLLVMExtAttr?` emits `.ll` text
    whose parsed `LLVMModule` evaluates `"twice"` to `11` on `0` (literal branch) and `17` on `5`
    (default branch, traversing the inlined `.jp`/`.jmp` phi join point in both paths). -/
theorem jpHybridWit_emitted_end_to_end :
    ∃ llText llEmit fnEmit,
      emitModuleLLVMExtAttr? (selected "jp_hybrid_wit" jpHybridWitModule [] .x86_64) .x86_64 =
        some llText ∧
      parseModule llText = some llEmit ∧
      llEmit.fns.find? (·.name == "twice") = some fnEmit ∧
      ∀ k, 8193 ≤ k →
        execFn llEmit fnEmit [.bits .i64 0] (k + 1) = .returned (some (.bits .i64 11)) ∧
        execFn llEmit fnEmit [.bits .i64 5] (k + 1) = .returned (some (.bits .i64 17)) := by
  obtain ⟨_, llText, _, llEmit, hEmit, _, hParse, _, H⟩ :=
    pipeline_emit_llvm_sim_fn (ext := fun _ _ _ _ => False)
      "jp_hybrid_wit" jpHybridWitModule [] ["step", "twice"] "twice" .x86_64
      LeanNative.Proofs.Passes.UnboxSim.extRename_false
      LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
      (fun _ _ _ _ _ hF _ => hF.elim)
      (fun _ _ _ _ _ _ hF _ => hF.elim)
      jpHybridWit_twice_pipeEmitFnOK
  obtain ⟨_, fnEmit0, _, _, _, hfn0, hk0⟩ :=
    H jpInlTwice [] _ {} (fun v _ => v = .word .i64 11#64) [.word .i64 0#64] [.bits .i64 0] rfl
      (jpInlTwice_adm 0#64) (LeanNative.Proofs.Passes.AiPccJoinProofs.obsClosed_word 11#64)
      rfl ⟨⟨rfl, rfl⟩, trivial⟩
      (fun v hv => by simp at hv; subst hv; rfl)
      jpHybridWit_omni_zero
  obtain ⟨_, fnEmit5, _, _, _, hfn5, hk5⟩ :=
    H jpInlTwice [] _ {} (fun v _ => v = .word .i64 17#64) [.word .i64 5#64] [.bits .i64 5] rfl
      (jpInlTwice_adm 5#64) (LeanNative.Proofs.Passes.AiPccJoinProofs.obsClosed_word 17#64)
      rfl ⟨⟨rfl, rfl⟩, trivial⟩
      (fun v hv => by simp at hv; subst hv; rfl)
      jpHybridWit_omni_five
  rw [hfn0] at hfn5
  cases hfn5
  have hBound : 4097 * (topoJ (subOf (optimizeModule jpHybridWitModule).1
      (closeOver "twice" (optimizeModule jpHybridWitModule).1))).length + 4096 ≤ 8193 := by
    rw [← optimizeModuleCore_eq]
    decide +kernel
  refine ⟨llText, llEmit, fnEmit0, hEmit, hParse, hfn0, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨lv, v, ty, hx, hq, hvl, _⟩ := hk0 k (Nat.le_trans hBound hk)
    subst hq
    cases ty with
    | scalar _ =>
      obtain ⟨rfl, rfl⟩ := hvl
      exact hx
    | obj | unit =>
      simp [ValLL] at hvl
  · obtain ⟨lv, v, ty, hx, hq, hvl, _⟩ := hk5 k (Nat.le_trans hBound hk)
    subst hq
    cases ty with
    | scalar _ =>
      obtain ⟨rfl, rfl⟩ := hvl
      exact hx
    | obj | unit =>
      simp [ValLL] at hvl

end LeanNative.Proofs.Continuity
