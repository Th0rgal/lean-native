import LeanNative.Proofs.Lowering.ObjRel

/-!
# Track B (object lowering 8/n): `imm` literal instruction simulation under `ShimOwn`

`letLit x obj (imm tag)` (with `tag < 2^31`) lowers to `x = call ptr @lean_native_rt_box(i64 tag)`.
Under any oracle satisfying `ShimOwn`, this call binds `x` to an LLVM value related by `ValRel` to
the heap value `.imm tag`. Memory is unchanged, so `HeapMem` carries over as is.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-- The lowered `imm` literal: `r = call ptr @lean_native_rt_box(i64 tag)`. -/
abbrev immCall (r : RegName) (tag : Nat) (cc : CallingConv) : LLVMInstr :=
  .call (some r) (.ptr 0) "lean_native_rt_box" [(.int .i64, .constInt .i64 (BitVec.ofNat 64 tag))] cc

/-- **`imm` literal simulation.** The box call binds `r` to some `lv` with `ValRel φ (.imm tag) lv`
and leaves memory unchanged. -/
theorem immLit_instr_sim {oracle : Oracle} (hS : ShimOwn oracle) (mod_ : LLVMModule) (k : Nat)
    (hnf : mod_.fns.find? (fun f => f.name == "lean_native_rt_box") = none) (r : RegName) (cc : CallingConv)
    (φ : AddrMap) (st : ExecState) (tag : Nat) (ht : tag < 2 ^ 31) :
    ∃ lv, stepInstrBy (fun s d c rt g a => runCallWith mod_ (k + 1) s d c rt g a oracle) st (immCall r tag cc) =
        .inr (bindReg st r lv) ∧ ValRel φ (.imm tag) lv := by
  have htn : (BitVec.ofNat 64 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  obtain ⟨lv, horc, hrel⟩ := (hS.2.2.2.1) φ st.mem (BitVec.ofNat 64 tag) (by rw [htn]; omega)
  rw [htn] at hrel
  refine ⟨lv, ?_, hrel⟩
  simp only [immCall, stepInstrBy, List.map]
  simp [runCallWith, intrinsicResult, hnf, evalTypedOperand, evalOperand, horc]

end LeanNative.Proofs.Lowering.ObjRel
