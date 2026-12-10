import LeanNative.IR.Types
import LeanNative.Transform.WordPeephole

/-!
# Width-clamp arithmetic for `WordPeephole` (`LeanNative.Proofs.Passes.WordClamp`)

`ScalarTy.clamp s x = x &&& s.mask64` keeps the low `s.bits` bits of a 64-bit container.
These lemmas, proved by hand (no bit-blasting decision procedure, so no TRUSTED.md line-lock), are the value
facts behind every `WordPeephole.rewriteOp` rule:

* `clamp_toNat`, `clamp_eq_iff`: `clamp` is reduction modulo `2 ^ s.bits`;
* congruences `clamp_add`, `clamp_sub`, `clamp_mul`, `clamp_neg`, `clamp_not`, `clamp_xor`,
  `clamp_and`, `clamp_or`: an operation only depends on the clamped operands;
* `clamp_xor_cancel_right/left`, `clamp_not_not`, `clamp_neg_neg` (fact-based rules);
* `exactPow2Shift_spec` and the strength reductions `clamp_mul_pow2`, `clamp_udiv_pow2`,
  `clamp_urem_pow2` (with `tmpShift_toNat`, the shift amount read back from the temporary).
-/

namespace LeanNative.Proofs.Passes.WordClamp
open LeanNative.IR
open LeanNative.Transform

theorem mask64_toNat (s : ScalarTy) : s.mask64.toNat = 2 ^ s.bits - 1 := by
  cases s <;> rfl

theorem clamp_toNat (s : ScalarTy) (x : BitVec 64) : (s.clamp x).toNat = x.toNat % 2 ^ s.bits := by
  rw [ScalarTy.clamp, BitVec.toNat_and, mask64_toNat, Nat.and_two_pow_sub_one_eq_mod]

theorem pow_dvd (s : ScalarTy) : 2 ^ s.bits ∣ 2 ^ 64 :=
  Nat.pow_dvd_pow 2 (ScalarTy.bits_le_64 s)

theorem clamp_eq_iff {s : ScalarTy} {x y : BitVec 64} :
    s.clamp x = s.clamp y ↔ x.toNat % 2 ^ s.bits = y.toNat % 2 ^ s.bits := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [clamp_toNat, clamp_toNat] at this
  · intro h; apply BitVec.eq_of_toNat_eq; rw [clamp_toNat, clamp_toNat, h]

theorem clamp_add (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp x + s.clamp y) = s.clamp (x + y) := by
  rw [clamp_eq_iff, BitVec.toNat_add, BitVec.toNat_add, clamp_toNat, clamp_toNat,
    Nat.mod_mod_of_dvd _ (pow_dvd s), Nat.mod_mod_of_dvd _ (pow_dvd s), ← Nat.add_mod]

theorem clamp_mul (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp x * s.clamp y) = s.clamp (x * y) := by
  rw [clamp_eq_iff, BitVec.toNat_mul, BitVec.toNat_mul, clamp_toNat, clamp_toNat,
    Nat.mod_mod_of_dvd _ (pow_dvd s), Nat.mod_mod_of_dvd _ (pow_dvd s), ← Nat.mul_mod]

theorem clamp_sub (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp x - s.clamp y) = s.clamp (x - y) := by
  rw [clamp_eq_iff, BitVec.toNat_sub, BitVec.toNat_sub, clamp_toNat, clamp_toNat,
    Nat.mod_mod_of_dvd _ (pow_dvd s), Nat.mod_mod_of_dvd _ (pow_dvd s)]
  have hx := x.isLt; have hy := y.isLt
  cases s <;> simp only [ScalarTy.bits] <;> omega

theorem clamp_neg (s : ScalarTy) (x : BitVec 64) : s.clamp (-(s.clamp x)) = s.clamp (-x) := by
  rw [clamp_eq_iff, BitVec.toNat_neg, BitVec.toNat_neg, clamp_toNat,
    Nat.mod_mod_of_dvd _ (pow_dvd s), Nat.mod_mod_of_dvd _ (pow_dvd s)]
  have hx := x.isLt
  cases s <;> simp only [ScalarTy.bits] <;> omega


theorem clamp_not (s : ScalarTy) (x : BitVec 64) : s.clamp (~~~(s.clamp x)) = s.clamp (~~~x) := by
  simp only [ScalarTy.clamp]; ext i hi; simp; cases x[i] <;> simp

theorem clamp_xor (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp x ^^^ s.clamp y) = s.clamp (x ^^^ y) := by
  simp only [ScalarTy.clamp]; ext i hi; simp; cases x[i] <;> cases y[i] <;> cases s.mask64[i] <;> simp

theorem clamp_and (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (x &&& y) = s.clamp x &&& s.clamp y := by
  simp only [ScalarTy.clamp]; ext i hi; simp; cases x[i] <;> cases y[i] <;> cases s.mask64[i] <;> simp

theorem clamp_or (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (x ||| y) = s.clamp x ||| s.clamp y := by
  simp only [ScalarTy.clamp]; ext i hi; simp; cases x[i] <;> cases y[i] <;> cases s.mask64[i] <;> simp

theorem clamp_idem (s : ScalarTy) (x : BitVec 64) : s.clamp (s.clamp x) = s.clamp x := by
  simp [ScalarTy.clamp, BitVec.and_assoc]

theorem shiftMask_and_mask (s : ScalarTy) (b : BitVec 64) : s.clamp b &&& s.shiftMask64 = b &&& s.shiftMask64 := by
  simp only [ScalarTy.clamp, BitVec.and_assoc]; congr 1; cases s <;> decide

theorem one_shl_eq {k : Nat} (hk : k < 64) : 1#64 <<< BitVec.ofNat 64 k = BitVec.twoPow 64 k := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.twoPow_eq]

theorem one_shl_toNat {k : Nat} (hk : k < 64) : (1#64 <<< BitVec.ofNat 64 k).toNat = 2 ^ k := by
  rw [one_shl_eq hk, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) hk)]

/-- The shift amount a strength-reduced `shl`/`lshr` reads back from its temporary literal. -/
theorem tmpShift_toNat {s : ScalarTy} {k : Nat} (hk : k < s.bits) :
    (s.clamp (BitVec.ofNat 64 k) &&& s.shiftMask64).toNat = k := by
  have h64 := ScalarTy.bits_le_64 s
  rw [shiftMask_and_mask, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases s <;> simp only [ScalarTy.bits] at hk <;> simp only [ScalarTy.shiftMask64]
  · obtain rfl : k = 0 := by omega
    rfl
  · rw [show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show (31#64 : BitVec 64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem pow2Search_spec {s : ScalarTy} {cc : BitVec 64} {k : Nat} :
    ∀ n, WordPeephole.exactPow2Shift?.search s cc n = some k →
      1 ≤ k ∧ k < s.bits ∧ cc = 1#64 <<< BitVec.ofNat 64 k
  | 0, h => by simp [WordPeephole.exactPow2Shift?.search] at h
  | n + 1, h => by
    simp only [WordPeephole.exactPow2Shift?.search] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · exact pow2Search_spec n h

theorem exactPow2Shift_spec {s : ScalarTy} {c : BitVec 64} {k : Nat}
    (h : WordPeephole.exactPow2Shift? s c = some k) :
    1 ≤ k ∧ k < s.bits ∧ s.clamp c = 1#64 <<< BitVec.ofNat 64 k :=
  pow2Search_spec s.bits h

theorem pow_lt_64 {s : ScalarTy} {k : Nat} (hk : k < s.bits) : k < 64 :=
  Nat.lt_of_lt_of_le hk (ScalarTy.bits_le_64 s)

/-- `x * 2^k` is `x <<< k` modulo the width (strength reduction of `mul`). -/
theorem clamp_mul_pow2 {s : ScalarTy} {k : Nat} {x y : BitVec 64} (hk : k < s.bits)
    (hy : s.clamp y = 1#64 <<< BitVec.ofNat 64 k) :
    s.clamp (x * y) =
      s.clamp (s.clamp x <<< (s.clamp (BitVec.ofNat 64 k) &&& s.shiftMask64)) := by
  have h64 := pow_lt_64 hk
  have hyN : y.toNat % 2 ^ s.bits = 2 ^ k := by
    rw [← clamp_toNat, hy, one_shl_toNat h64]
  rw [clamp_eq_iff, BitVec.shiftLeft_eq', tmpShift_toNat hk, BitVec.toNat_shiftLeft,
    BitVec.toNat_mul, clamp_toNat, Nat.mod_mod_of_dvd _ (pow_dvd s),
    Nat.mod_mod_of_dvd _ (pow_dvd s), Nat.shiftLeft_eq, Nat.mul_mod, hyN]

/-- `x / 2^k` is `x >>> k` (strength reduction of `udiv`). -/
theorem clamp_udiv_pow2 {s : ScalarTy} {k : Nat} {x y : BitVec 64} (hk : k < s.bits)
    (hy : s.clamp y = 1#64 <<< BitVec.ofNat 64 k) :
    s.clamp (s.clamp x / s.clamp y) =
      s.clamp (s.clamp x >>> (s.clamp (BitVec.ofNat 64 k) &&& s.shiftMask64)) := by
  have h64 := pow_lt_64 hk
  rw [BitVec.ushiftRight_eq', tmpShift_toNat hk, hy, one_shl_eq h64,
    BitVec.udiv_twoPow_eq_of_lt h64]

/-- `x % 2^k` is `x &&& (2^k - 1)` (strength reduction of `urem`). -/
theorem clamp_urem_pow2 {s : ScalarTy} {k : Nat} {x y : BitVec 64} (hk : k < s.bits)
    (hy : s.clamp y = 1#64 <<< BitVec.ofNat 64 k) :
    s.clamp (s.clamp x % s.clamp y) =
      s.clamp (x &&& s.clamp (s.clamp ((1#64 <<< BitVec.ofNat 64 k) - 1#64))) := by
  have h64 := pow_lt_64 hk
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hkb : 2 ^ k < 2 ^ s.bits := Nat.pow_lt_pow_of_lt (by decide) hk
  have hk64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_of_lt (by decide) h64
  have hm : ((1#64 <<< BitVec.ofNat 64 k) - 1#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, one_shl_toNat h64]
    simp only [BitVec.toNat_ofNat]
    omega
  have hdvd : 2 ^ k ∣ 2 ^ s.bits := Nat.pow_dvd_pow 2 (Nat.le_of_lt hk)
  have hyN : y.toNat % 2 ^ s.bits = 2 ^ k := by
    rw [← clamp_toNat, hy, one_shl_toNat h64]
  rw [clamp_eq_iff, BitVec.toNat_umod, BitVec.toNat_and, clamp_toNat, clamp_toNat, clamp_toNat,
    clamp_toNat, hyN, hm, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ s.bits),
    Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ s.bits), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ hdvd]

theorem clamp_xor_left (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp x ^^^ y) = s.clamp (x ^^^ y) := by
  rw [← clamp_xor, clamp_idem, clamp_xor]

theorem clamp_xor_cancel_right (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp (x ^^^ y) ^^^ y) = s.clamp x := by
  rw [clamp_xor_left, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem clamp_xor_cancel_left (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp (x ^^^ y) ^^^ x) = s.clamp y := by
  rw [clamp_xor_left, BitVec.xor_comm x y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem clamp_not_not (s : ScalarTy) (x : BitVec 64) : s.clamp (~~~(s.clamp (~~~x))) = s.clamp x := by
  rw [clamp_not, BitVec.not_not]

theorem clamp_neg_neg (s : ScalarTy) (x : BitVec 64) : s.clamp (-(s.clamp (-x))) = s.clamp x := by
  rw [clamp_neg, BitVec.neg_neg]

end LeanNative.Proofs.Passes.WordClamp
