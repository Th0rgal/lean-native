import LeanNative.IR.Types
import LeanNative.Transform.WordPeephole

/-!
# Restricted i64 power-of-two multiply (`LeanNative.Proofs.Passes.WordPeepholePow2`)

`x * (1 <<< k) = x <<< k` on `ScalarTy.i64` is false at `k = 63`. The smallest witness is
`x = 1`: the product is `0x8000000000000000`, while `evalPrimOp (.shl .i64)` shifts by
`b &&& 63`, and `63 &&& 63 = 0`, so the shift result is `1`.

The equality holds for every `k` with `1 ≤ k < 63`, because `1 <<< k` is then the
bitvector `2^k` and `BitVec.mul_twoPow_eq_shiftLeft` applies. `k = 63` is not claimed.
-/

namespace LeanNative.Proofs.Passes

open LeanNative.IR
open LeanNative.Transform.WordPeephole

private theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

/-- On `ScalarTy.i64`, multiplying by `1 <<< k` is a left shift when `1 ≤ k < 63`.

`k = 63` is excluded: `1 * (1 <<< 63) = 0x8000000000000000`, but a shift amount of `63`
is masked to `0` by `evalPrimOp (.shl .i64)`. -/
theorem i64_mul_pow2_eq_shl (x : BitVec 64) (k : Nat) (hk : 1 ≤ k) (hk' : k < 63) :
    ScalarTy.i64.clamp (x * BitVec.shiftLeft (1#64) k) =
      ScalarTy.i64.clamp (BitVec.shiftLeft x k) := by
  rw [clamp_i64, clamp_i64]
  have _hk64 : k < 64 := Nat.lt_of_lt_of_le hk' (Nat.le_succ 63)
  have _hk1 : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 1) hk
  have hpow : BitVec.twoPow 64 k = BitVec.shiftLeft (1#64) k := BitVec.twoPow_eq 64 k
  rw [← hpow, BitVec.mul_twoPow_eq_shiftLeft, BitVec.shiftLeft_eq]

/-- `exactPow2Shift?` recognises `1 <<< 3` as shift `3` at `.i64`. -/
theorem exactPow2Shift_i64_shl3 :
    exactPow2Shift? .i64 (BitVec.shiftLeft (1#64) 3) = some 3 := by
  decide

end LeanNative.Proofs.Passes
