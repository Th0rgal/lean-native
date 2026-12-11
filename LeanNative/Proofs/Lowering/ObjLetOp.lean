import LeanNative.Proofs.Lowering.ObjEnv

/-!
# Track B (object lowering 16/n): read-only object `letOp`s against `EnvLLO`

`OpStepO` is the object analogue of `OpStep`. The `lowerPrimOp` output runs under the runtime
oracle (`RC`), re-establishes `EnvLLO φ` with the destination bound to the `evalPrimOp` result, and
leaves memory and globals unchanged. The heap only has to satisfy `HeapMemS φ h σ.mem`.
`NoShimFns` says no module function shadows a `lean_native_rt_*` symbol.

For each op, an inversion lemma pins the emitted instruction and the result state
(`lowerPrimOp_projObj`, `_projScalar`, `_box32`, `_unbox32`). The `*_step` theorems then lift the
#206 primitive lemmas to `OpStepO`:
- `projObj_step` (`ShimProj`);
- `projScalar_step` (`ShimSGet`; the result is normalized because `lookupScalarAtByte?` clamps);
- `box32_step` / `unbox32_step` (`ShimBox32`).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi

theorem lowerPrimOp_projObj {st : LowerState} {d : VarId} {ty : LNIRType} {idx : Nat} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (h : lowerPrimOp st d ty (.projObj idx) [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.obj, oa) ∧ ty = .obj ∧ idx < 2 ^ 31 ∧
      ins = [getCall (varReg d st.nextTmp) oa idx .ccc] ∧
      st1 = ((st.freshVarReg d).2.needExtern "lean_native_rt_ctor_get").bindVar d .obj (.reg (varReg d st.nextTmp)) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    cases tA <;> cases ty <;> simp [lowerPrimOp, ha] at h
    have hv : validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i32] (.ptr 0) = true := by decide
    simp [emitRtCall, hv, LowerState.freshVarReg] at h
    obtain ⟨hi, rfl, rfl⟩ := h
    exact ⟨oa, rfl, rfl, hi, rfl, rfl⟩


/-- The lowered call semantics with the runtime oracle. -/
abbrev RC (oracle : Oracle) (mod_ : LLVMModule) (k : Nat) :
    ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal → ExecOutcome ⊕ ExecState :=
  fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle

/-- No module function shadows a runtime shim. -/
def NoShimFns (mod_ : LLVMModule) : Prop :=
  ∀ sym : String, sym.startsWith "lean_native_rt_" = true → mod_.fns.find? (fun f => f.name == sym) = none

/-- The contract of one lowered read-only object `letOp`: memory and globals are unchanged. -/
def OpStepO (oracle : Oracle) (mod_ : LLVMModule) (k : Nat) (st st1 : LowerState) (d : VarId) (op : PrimOp)
    (args : List VarId) (ins : List LLVMInstr) : Prop :=
  st.nextTmp ≤ st1.nextTmp ∧ st1.blocks = st.blocks ∧ st1.allJps = st.allJps ∧
  st1.localSigs = st.localSigs ∧ st1.externSigs = st.externSigs ∧
  ∀ φ h env σ vals v, EnvLLO φ st env σ → HeapMemS φ h σ.mem → args.mapM env.lookup? = some vals →
    evalPrimOp op vals h = some v →
    ∃ σ', execInstrsBy (RC oracle mod_ k) σ ins = .inr σ' ∧ EnvLLO φ st1 (env.bind d v) σ' ∧
      σ'.mem = σ.mem ∧ σ'.globals = σ.globals

theorem evalTyped_old {n : Nat} {op : Operand} (σ : ExecState) (ty : LLVMType) (h : OpOld n op) :
    evalTypedOperand σ ty op = evalOperand σ op := by
  rcases h with ⟨r, rfl, -⟩ | ⟨w, b, rfl⟩ <;> rfl

theorem needExtern_bindVar (st : LowerState) (s : String) (d : VarId) (ty : LNIRType) (o : Operand) :
    ((st.needExtern s).bindVar d ty o).varTys = (st.bindVar d ty o).varTys ∧
    ((st.needExtern s).bindVar d ty o).varOps = (st.bindVar d ty o).varOps ∧
    ((st.needExtern s).bindVar d ty o).nextTmp = (st.bindVar d ty o).nextTmp ∧
    ((st.needExtern s).bindVar d ty o).blocks = st.blocks ∧
    ((st.needExtern s).bindVar d ty o).allJps = st.allJps ∧
    ((st.needExtern s).bindVar d ty o).localSigs = st.localSigs ∧
    ((st.needExtern s).bindVar d ty o).externSigs = st.externSigs := by
  unfold LowerState.needExtern
  split <;> simp [LowerState.bindVar]

/-- Binding the destination of a lowered shim call. -/
theorem EnvLLO.bindCall {φ st env σ d ty v lv} (s : String) (hE : EnvLLO φ st env σ) (hv : VRel φ ty v lv) :
    EnvLLO φ (((st.freshVarReg d).2.needExtern s).bindVar d ty (.reg (varReg d st.nextTmp))) (env.bind d v)
      (bindReg σ (varReg d st.nextTmp) lv) := by
  obtain ⟨h1, h2, h3, -⟩ := needExtern_bindVar (st.freshVarReg d).2 s d ty (.reg (varReg d st.nextTmp))
  exact (hE.bindFresh hv).congr h1 h2 (Nat.le_of_eq h3.symm)

/-- **`projObj` as an object `letOp`.** -/
theorem projObj_step {oracle : Oracle} (hP : ShimProj oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_)
    (k : Nat) {st : LowerState} {d : VarId} {ty : LNIRType} {idx : Nat} {a : VarId} {ins : List LLVMInstr}
    {st1 : LowerState} (hl : lowerPrimOp st d ty (.projObj idx) [a] = some (ins, st1)) :
    OpStepO oracle mod_ k st st1 d (.projObj idx) [a] ins := by
  obtain ⟨oa, hla, rfl, hi, rfl, rfl⟩ := lowerPrimOp_projObj hl
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ :=
    needExtern_bindVar (st.freshVarReg d).2 "lean_native_rt_ctor_get" d .obj (.reg (varReg d st.nextTmp))
  refine ⟨by rw [h3]; exact Nat.le_succ _, by rw [h4]; rfl, by rw [h5]; rfl, by rw [h6]; rfl,
    by rw [h7]; rfl, ?_⟩
  intro φ h env σ vals v hE hH hargs hev
  obtain ⟨va, hea, hva, hoa⟩ := hE.obj hla
  simp [hea] at hargs
  subst hargs
  cases va with
  | ptr c =>
    obtain ⟨lv', hstep, hrel⟩ := projObj_prim_sim hP mod_ k (varReg d st.nextTmp) oa .ccc σ
      (hM _ (by simp)) hH.1 hva (evalTyped_old σ _ hoa) hev hi
    exact ⟨_, by simp [execInstrsBy, hstep], hE.bindCall _ hrel, rfl, rfl⟩
  | _ => simp [evalPrimOp] at hev

theorem lowerPrimOp_box32 {st : LowerState} {d : VarId} {ty : LNIRType} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (h : lowerPrimOp st d ty (.box .i32) [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.scalar .i32, oa) ∧ ty = .obj ∧
      ins = [.call (some (varReg d st.nextTmp)) (.ptr 0) "lean_native_rt_box_uint32" [(.int .i32, oa)] .ccc] ∧
      st1 = ((st.freshVarReg d).2.needExtern "lean_native_rt_box_uint32").bindVar d .obj
        (.reg (varReg d st.nextTmp)) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    have hv : validateRuntimeShimCall "lean_native_rt_box_uint32" [.int .i32] (.ptr 0) = true := by decide
    cases tA with
    | scalar s' =>
      cases ty <;> cases s' <;> simp [lowerPrimOp, ha, emitRtCall, hv, LowerState.freshVarReg, intWidthOfScalar, ScalarTy.bits] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

theorem lowerPrimOp_unbox32 {st : LowerState} {d : VarId} {ty : LNIRType} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (h : lowerPrimOp st d ty (.unbox .i32) [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.obj, oa) ∧ ty = .scalar .i32 ∧
      ins = [.call (some (varReg d st.nextTmp)) (.int .i32) "lean_native_rt_unbox_uint32" [(.ptr 0, oa)] .ccc] ∧
      st1 = ((st.freshVarReg d).2.needExtern "lean_native_rt_unbox_uint32").bindVar d (.scalar .i32)
        (.reg (varReg d st.nextTmp)) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    have hv : validateRuntimeShimCall "lean_native_rt_unbox_uint32" [.ptr 0] (.int .i32) = true := by decide
    cases tA with
    | obj =>
      cases ty with
      | scalar s' => cases s' <;> simp [lowerPrimOp, ha, emitRtCall, hv, LowerState.freshVarReg, intWidthOfScalar, ScalarTy.bits] at h ⊢ <;>
          (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | _ => simp [lowerPrimOp, ha] at h
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

theorem lowerPrimOp_projScalar {st : LowerState} {d : VarId} {ty : LNIRType} {off : Nat} {s : ScalarTy} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState}
    (h : lowerPrimOp st d ty (.projScalar off s) [a] = some (ins, st1)) :
    ∃ oa sym w, st.lookupVar? a = some (.obj, oa) ∧ ty = .scalar s ∧ off < 2 ^ 31 ∧
      ctorGetScalarShim? s = some (sym, w) ∧
      ins = [sgetCall (varReg d st.nextTmp) sym w oa off .ccc] ∧
      st1 = ((st.freshVarReg d).2.needExtern sym).bindVar d (.scalar s) (.reg (varReg d st.nextTmp)) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    have h8 : validateRuntimeShimCall "lean_native_rt_ctor_get_uint8" [.ptr 0, .int .i32] (.int .i8) = true := by
      decide
    have h16 : validateRuntimeShimCall "lean_native_rt_ctor_get_uint16" [.ptr 0, .int .i32] (.int .i16) = true := by
      decide
    have h32 : validateRuntimeShimCall "lean_native_rt_ctor_get_uint32" [.ptr 0, .int .i32] (.int .i32) = true := by
      decide
    have h64 : validateRuntimeShimCall "lean_native_rt_ctor_get_uint64" [.ptr 0, .int .i32] (.int .i64) = true := by
      decide
    cases tA with
    | obj =>
      cases ty with
      | scalar s' =>
        cases s <;> cases s' <;>
          simp [lowerPrimOp, ha, emitRtCall, ctorGetScalarShim?, LowerState.freshVarReg, h8, h16, h32, h64] at h ⊢ <;>
          (obtain ⟨hi, rfl, rfl⟩ := h; exact ⟨hi, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩)
      | _ => simp [lowerPrimOp, ha] at h
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

theorem ctorGetScalarShim_prefix {s : ScalarTy} {sym : String} {w : IntWidth}
    (h : ctorGetScalarShim? s = some (sym, w)) : sym.startsWith "lean_native_rt_" = true := by
  cases s <;> simp [ctorGetScalarShim?] at h <;> (obtain ⟨rfl, rfl⟩ := h; simp)

/-- Structural facts about a lowered shim call that binds `d`. -/
theorem callStruct (st : LowerState) (d : VarId) (sym : String) (ty : LNIRType) :
    st.nextTmp ≤ (((st.freshVarReg d).2.needExtern sym).bindVar d ty (.reg (varReg d st.nextTmp))).nextTmp ∧
    (((st.freshVarReg d).2.needExtern sym).bindVar d ty (.reg (varReg d st.nextTmp))).blocks = st.blocks ∧
    (((st.freshVarReg d).2.needExtern sym).bindVar d ty (.reg (varReg d st.nextTmp))).allJps = st.allJps ∧
    (((st.freshVarReg d).2.needExtern sym).bindVar d ty (.reg (varReg d st.nextTmp))).localSigs = st.localSigs ∧
    (((st.freshVarReg d).2.needExtern sym).bindVar d ty (.reg (varReg d st.nextTmp))).externSigs =
      st.externSigs := by
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := needExtern_bindVar (st.freshVarReg d).2 sym d ty (.reg (varReg d st.nextTmp))
  exact ⟨by rw [h3]; exact Nat.le_succ _, by rw [h4]; rfl, by rw [h5]; rfl, by rw [h6]; rfl, by rw [h7]; rfl⟩

theorem lookupScalarAtByte_norm : ∀ (off : Nat) (s : ScalarTy) (l : List (ScalarTy × BitVec 64)) (bv : BitVec 64),
    lookupScalarAtByte? off s l = some bv → s.clamp bv = bv
  | _, _, [], bv, h => by simp [lookupScalarAtByte?] at h
  | 0, s, (s0, b) :: _, bv, h => by
    simp only [lookupScalarAtByte?] at h
    split at h
    · cases h; exact clamp_idem _ _
    · cases h
  | n + 1, s, (s0, _) :: rest, bv, h => by
    simp only [lookupScalarAtByte?] at h
    split at h
    · cases h
    · exact lookupScalarAtByte_norm _ _ _ _ h

/-- **`box .i32` as an object `letOp`.** -/
theorem box32_step {oracle : Oracle} (hB : ShimBox32 oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_)
    (k : Nat) {st : LowerState} {d : VarId} {ty : LNIRType} {a : VarId} {ins : List LLVMInstr}
    {st1 : LowerState} (hl : lowerPrimOp st d ty (.box .i32) [a] = some (ins, st1)) :
    OpStepO oracle mod_ k st st1 d (.box .i32) [a] ins := by
  obtain ⟨oa, hla, rfl, rfl, rfl⟩ := lowerPrimOp_box32 hl
  refine ⟨(callStruct st d _ _).1, (callStruct st d _ _).2.1, (callStruct st d _ _).2.2.1,
    (callStruct st d _ _).2.2.2.1, (callStruct st d _ _).2.2.2.2, ?_⟩
  intro φ h env σ vals v hE hH hargs hev
  obtain ⟨va, hea, hva, -, hoa⟩ := hE.scalar hla
  simp [hea] at hargs
  subst hargs
  obtain ⟨lv', hstep, hrel⟩ := box32_prim_sim hB mod_ k φ (varReg d st.nextTmp) oa .ccc σ
    (hM _ (by simp)) hva (evalTyped_old σ _ hoa) hev
  exact ⟨_, by simp [execInstrsBy, hstep], hE.bindCall _ hrel, rfl, rfl⟩

/-- **`unbox .i32` as an object `letOp`.** -/
theorem unbox32_step {oracle : Oracle} (hB : ShimBox32 oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_)
    (k : Nat) {st : LowerState} {d : VarId} {ty : LNIRType} {a : VarId} {ins : List LLVMInstr}
    {st1 : LowerState} (hl : lowerPrimOp st d ty (.unbox .i32) [a] = some (ins, st1)) :
    OpStepO oracle mod_ k st st1 d (.unbox .i32) [a] ins := by
  obtain ⟨oa, hla, rfl, rfl, rfl⟩ := lowerPrimOp_unbox32 hl
  refine ⟨(callStruct st d _ _).1, (callStruct st d _ _).2.1, (callStruct st d _ _).2.2.1,
    (callStruct st d _ _).2.2.2.1, (callStruct st d _ _).2.2.2.2, ?_⟩
  intro φ h env σ vals v hE hH hargs hev
  obtain ⟨va, hea, hva, hoa⟩ := hE.obj hla
  simp [hea] at hargs
  subst hargs
  have hn : ValNorm v := by
    cases va <;> simp [evalPrimOp] at hev
    obtain ⟨-, rfl⟩ := hev
    exact clamp_idem _ _
  obtain ⟨lv', hstep, hrel⟩ := unbox32_prim_sim hB mod_ k (varReg d st.nextTmp) oa .ccc σ
    (hM _ (by simp)) hva (evalTyped_old σ _ hoa) hev
  exact ⟨_, by simp [execInstrsBy, hstep], hE.bindCall _ ⟨hrel, hn⟩, rfl, rfl⟩

/-- **`projScalar` as an object `letOp`.** -/
theorem projScalar_step {oracle : Oracle} (hS : ShimSGet oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_)
    (k : Nat) {st : LowerState} {d : VarId} {ty : LNIRType} {off : Nat} {s : ScalarTy} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (hl : lowerPrimOp st d ty (.projScalar off s) [a] = some (ins, st1)) :
    OpStepO oracle mod_ k st st1 d (.projScalar off s) [a] ins := by
  obtain ⟨oa, sym, w, hla, rfl, hoff, hsh, rfl, rfl⟩ := lowerPrimOp_projScalar hl
  refine ⟨(callStruct st d _ _).1, (callStruct st d _ _).2.1, (callStruct st d _ _).2.2.1,
    (callStruct st d _ _).2.2.2.1, (callStruct st d _ _).2.2.2.2, ?_⟩
  intro φ h env σ vals v hE hH hargs hev
  obtain ⟨va, hea, hva, hoa⟩ := hE.obj hla
  simp [hea] at hargs
  subst hargs
  cases va with
  | ptr c =>
    have hn : ValNorm v := by
      have hev' := hev
      simp only [evalPrimOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev'
      obtain ⟨o, -, hev'⟩ := hev'
      split at hev'
      · cases hev'
      simp only [Option.bind_eq_some_iff] at hev'
      obtain ⟨bv, hbv, hr⟩ := hev'
      cases hr
      exact lookupScalarAtByte_norm _ _ _ _ hbv
    obtain ⟨lv', hstep, hrel⟩ := projScalar_prim_sim hS mod_ k (varReg d st.nextTmp) oa .ccc σ
      (hM _ (ctorGetScalarShim_prefix hsh)) hH hva (evalTyped_old σ _ hoa) hev hoff hsh
    exact ⟨_, by simp [execInstrsBy, hstep], hE.bindCall _ ⟨hrel, hn⟩, rfl, rfl⟩
  | _ => simp [evalPrimOp] at hev

end LeanNative.Proofs.Lowering.ObjRel
