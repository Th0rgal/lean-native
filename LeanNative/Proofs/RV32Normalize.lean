import Lean

set_option autoImplicit false

namespace LeanNative.RV32Scalar

private theorem mask_count (amount : UInt32) : amount &&& 31 = amount % 32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_mod]
  change amount.toNat &&& 31 = amount.toNat % 2^5
  apply Nat.eq_of_testBit_eq
  intro index
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Bool.and_comm]
  by_cases small : index < 5
  · have low : ∀ bit : Fin 5, Nat.testBit 31 bit.val = true := by decide +kernel
    rw [low ⟨index, small⟩, decide_eq_true small]
  · have high : 31 < 2^index := Nat.lt_of_lt_of_le (by decide : 31 < 2^5)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt small))
    rw [Nat.testBit_lt_two_pow high, decide_eq_false small]

private theorem decoded_zero : (⟨⟨⟨0, by decide⟩⟩⟩ : UInt32) = 0 := rfl

private theorem opposite_count (amount : UInt32) : (32 - amount) % 32 = (0 - amount) % 32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_mod, UInt32.toNat_mod, UInt32.toNat_sub, UInt32.toNat_sub]
  change ((2^32 - amount.toNat + 32) % 2^32) % 32 = ((2^32 - amount.toNat + 0) % 2^32) % 32
  omega

private theorem reduced_count (amount : UInt32) : (0 - amount % 32) % 32 = (0 - amount) % 32 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_mod, UInt32.toNat_sub]
  change ((2^32 - amount.toNat % 32 + 0) % 2^32) % 32 = ((2^32 - amount.toNat + 0) % 2^32) % 32
  have := amount.toNat_lt
  omega

private theorem count_twice (amount : UInt32) : amount % 32 % 32 = amount % 32 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_mod, Nat.mod_mod]

private theorem twice (value : UInt32) : value * (2 : UInt32) = value <<< (1 : UInt32) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, UInt32.toNat_mul]
  rfl

private def shl (value amount : UInt32) := value <<< amount
private def shr (value amount : UInt32) := value >>> amount

private theorem left_count (value amount : UInt32) : value <<< amount = shl value (amount % 32) :=
  UInt32.shiftLeft_eq_shiftLeft_mod _ _

private theorem right_count (value amount : UInt32) : value >>> amount = shr value (amount % 32) :=
  UInt32.shiftRight_eq_shiftRight_mod _ _

macro "rv32_normalize" : tactic =>
  `(tactic| first
    | (simp only [UInt32.sub_eq_add_neg, UInt32.zero_add, UInt32.add_zero, twice] <;> rfl)
    | rfl
    | (try simp only [decoded_zero, mask_count, left_count, right_count, count_twice,
          ← UInt32.zero_sub, opposite_count, reduced_count])
      <;> (try simp only [UInt32.sub_eq_add_neg, UInt32.zero_add])
      <;> ac_rfl)

end LeanNative.RV32Scalar
