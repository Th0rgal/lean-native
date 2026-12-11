import LeanNative.Proofs.Lowering.ObjInvAlloc
import LeanNative.Proofs.Lowering.ObjScalarOps

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi

theorem lowerPrimOp_unbox8 {st : LowerState} {d : VarId} {ty : LNIRType} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (h : lowerPrimOp st d ty (.unbox .i8) [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.obj, oa) ∧ ty = .scalar .i8 ∧
      ins = [.call (some (tmpReg (st.nextTmp + 1))) (.int .i64) "lean_native_rt_unbox" [(.ptr 0, oa)] .ccc,
        .trunc (varReg d st.nextTmp) .i64 (.reg (tmpReg (st.nextTmp + 1))) .i8] ∧
      st1 = (({ st with nextTmp := st.nextTmp + 1 + 1 } : LowerState).needExtern "lean_native_rt_unbox").bindVar d
        (.scalar .i8) (.reg (varReg d st.nextTmp)) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    have hv : validateRuntimeShimCall "lean_native_rt_unbox" [.ptr 0] (.int .i64) = true := by decide
    cases tA with
    | obj =>
      cases ty with
      | scalar s' => cases s' <;> simp [lowerPrimOp, ha, emitRtCall, hv, LowerState.freshVarReg, LowerState.freshTmp,
          intWidthOfScalar, ScalarTy.bits] at h ⊢ <;> (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | _ => simp [lowerPrimOp, ha] at h
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

theorem unbox8_bridge (n : Nat) :
    (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 (ScalarTy.i8.clamp (BitVec.ofNat 64 n)).toNat := by
  have h := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 8
  simp only [Nat.reducePow, Nat.reduceSub] at h
  apply BitVec.eq_of_toNat_eq
  simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, h]

/-- **`unbox .i8` as an object `letOp`**: `call i64 @lean_native_rt_unbox(ptr x)`, then `trunc` to `i8`.
    It uses only the `unbox` clause of `ShimOwn`. -/
theorem unbox8_step {oracle : Oracle} (hS : ShimOwn oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_)
    (k : Nat) {st : LowerState} {d : VarId} {ty : LNIRType} {a : VarId} {ins : List LLVMInstr}
    {st1 : LowerState} (hl : lowerPrimOp st d ty (.unbox .i8) [a] = some (ins, st1)) :
    OpStepO oracle mod_ k st st1 d (.unbox .i8) [a] ins := by
  obtain ⟨oa, hla, rfl, rfl, rfl⟩ := lowerPrimOp_unbox8 hl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := needExtern_bindVar ({ st with nextTmp := st.nextTmp + 1 + 1 } : LowerState)
    "lean_native_rt_unbox" d (.scalar .i8) (.reg (varReg d st.nextTmp))
  refine ⟨by rw [h3]; simp [LowerState.bindVar]; omega, by rw [h4], by rw [h5], by rw [h6], by rw [h7], ?_⟩
  intro φ h env σ vals v hE hH hargs hev
  obtain ⟨va, hea, hva, hoa⟩ := hE.obj hla
  simp [hea] at hargs
  subst hargs
  cases va with
  | imm n =>
    simp [evalPrimOp, ScalarTy.bits] at hev
    subst hev
    have horc := hS.2.2.2.2.1 φ σ.mem n _ hva
    have hnf := hM "lean_native_rt_unbox" (by simp)
    have e1 := hE.frameTmp (m := st.nextTmp + 1) (lv := .bits .i64 (BitVec.ofNat 64 n)) (Nat.le_succ _)
    have e2 := e1.bindFresh (d := d) (ty := .scalar .i8) (v := .word .i8 (ScalarTy.i8.clamp (BitVec.ofNat 64 n)))
      (lv := .bits .i8 ((BitVec.ofNat 64 n).truncate 8))
      ⟨⟨rfl, by rw [unbox8_bridge n]; rfl⟩, by simp [ValNorm, clamp_idem]⟩
    refine ⟨_, ?_, e2.congr (h1.trans rfl) (h2.trans rfl) (by rw [h3]; simp [LowerState.bindVar, LowerState.freshVarReg]),
      rfl, rfl⟩
    have hc : stepInstrBy (RC oracle mod_ k) σ (.call (some (tmpReg (st.nextTmp + 1))) (.int .i64)
        "lean_native_rt_unbox" [(.ptr 0, oa)] .ccc) =
        .inr (bindReg σ (tmpReg (st.nextTmp + 1)) (.bits .i64 (BitVec.ofNat 64 n))) := by
      simp only [stepInstrBy, List.map, evalTyped_old σ _ hoa]
      simp [runCallWith, intrinsicResult, hnf, horc]
    rw [execInstrsBy, hc]
    simp [execInstrsBy, stepInstrBy, evalOperand, lookupReg, bindReg, IntWidth.bits]
  | ptr c => simp [evalPrimOp] at hev
  | word s bv => obtain ⟨p, hp, -⟩ := hva; exact absurd hp id
  | unit => simp [evalPrimOp] at hev

end LeanNative.Proofs.Lowering.ObjRel
