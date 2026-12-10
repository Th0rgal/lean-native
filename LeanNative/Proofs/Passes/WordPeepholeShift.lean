import LeanNative.IR.Types
import LeanNative.Semantics.HeapAndPrim

/-!
# i64 shift amount is not wrapped away (`LeanNative.Proofs.Passes.WordPeepholeShift`)

`evalPrimOp (.shl .i64)` masks the shift amount with `ScalarTy.i64.shiftMask64`, which
`LeanNative/IR/Types.lean` defines as `0x3F#64`. A shift of `63` is therefore still a
shift of `63`: `(63#64) &&& 0x3F#64 = 63#64`. The claim that this mask turns `63` into
`0` is false, and so is the claim that `x * (1 <<< 63)` and `x <<< 63` disagree because
of it. Both the multiply and the shift of `1` by `63` are `0x8000000000000000`.

`i64_shl_eq_mul_pow2` is the converse direction missing from `i64_mul_pow2_eq_shl`: it
connects that masked `evalPrimOp` shift to the plain `BitVec.shiftLeft` for every
`k < 64`, including `63`. `ScalarTy.i64.clamp` is the identity, so the clamps in
`evalPrimOp` do not change the word.
-/

namespace LeanNative.Proofs.Passes

open LeanNative.IR
open LeanNative.Semantics

private theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

/-- `ScalarTy.i64.shiftMask64` keeps a shift of `63`. It does not wrap `63` to `0`. -/
theorem i64_shiftMask_keeps_63 :
    (63#64) &&& ScalarTy.i64.shiftMask64 = 63#64 := by
  decide

/-- `evalPrimOp (.shl .i64)` of a constant amount `k < 64` is the plain left shift.

The amount is masked by `0x3F#64`, and every such `k` (including `63`) survives that
mask. `ScalarTy.i64.clamp` is the identity, so it does not change either operand or
the result. -/
theorem i64_shl_eq_mul_pow2 (x : BitVec 64) (k : Nat) (hk : k < 64) :
    evalPrimOp (.shl .i64) [.word .i64 x, .word .i64 (BitVec.ofNat 64 k)] {} =
      some (.word .i64 (ScalarTy.i64.clamp (BitVec.shiftLeft x k))) := by
  have hmask : BitVec.ofNat 64 k &&& ScalarTy.i64.shiftMask64 = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [show ScalarTy.i64.shiftMask64 = 0x3F#64 from rfl]
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hkPow : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
    have hmod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt hkPow
    have h63 : 63 % 2 ^ 64 = 63 := by decide
    rw [hmod, h63]
    have hpow : 2 ^ 6 - 1 = 63 := by decide
    rw [← hpow, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : k < 2 ^ 6)]
  simp only [evalPrimOp, ScalarTy.clamp, BitVec.shiftLeft_eq, BitVec.shiftLeft_eq', hmask]
  have hty : (ScalarTy.i64 == ScalarTy.i64 && ScalarTy.i64 == ScalarTy.i64) = true := by decide
  simp only [hty, ite_true, show ScalarTy.i64.mask64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  have hto : (BitVec.ofNat 64 k).toNat = k := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))
  simp only [hto]

end LeanNative.Proofs.Passes
