import LeanNative.Semantics.RV32ArenaGuard
import LeanNative.Semantics.RV32CopyRange

set_option autoImplicit false

namespace LeanNative.RV32PairIndex

open RV32Leaf RV32CopyRange

def value (lo hi : UInt32) : Nat := hi.toNat * 2^32 + lo.toNat

theorem index64_eq (regs : Reg → UInt32) :
    RV32ArenaGuard.index64 regs = value (regs 11) (regs 12) := rfl

theorem zero_test (lo hi : UInt32) :
    Op.or.eval lo hi = 0 ↔ value lo hi = 0 := by
  rw [Op.eval, UInt32.or_eq_zero_iff, ← UInt32.toNat_inj, ← UInt32.toNat_inj (a := hi)]
  rw [UInt32.toNat_zero, value]
  exact ⟨fun ⟨low, high⟩ => by rw [low, high], fun _ => ⟨by omega, by omega⟩⟩

theorem add_carry (lo offset : UInt32) :
    let sum := Op.add.eval lo offset
    sum.toNat + (Op.sltu.eval sum lo).toNat * 2^32 = lo.toNat + offset.toNat := by
  simp only [Op.eval, UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
  by_cases small : lo.toNat + offset.toNat < 2^32
  · rw [Nat.mod_eq_of_lt small, ite_eq_right (by omega), UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero]
  · have left := lo.toNat_lt
    have right := offset.toNat_lt
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small), Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by omega), UInt32.toNat_one]
    omega

theorem add (lo hi offLo offHi : UInt32) (fits : value lo hi + value offLo offHi < 2^64) :
    let sum := Op.add.eval lo offLo
    let carry := Op.sltu.eval sum lo
    value sum (Op.add.eval (Op.add.eval hi offHi) carry) = value lo hi + value offLo offHi := by
  intro sum carry
  have low : sum.toNat + carry.toNat * 2^32 = lo.toNat + offLo.toNat := add_carry lo offLo
  unfold value at fits ⊢
  have high : hi.toNat + offHi.toNat + carry.toNat < 2^32 := by omega
  rw [Op.eval, UInt32.toNat_add, Op.eval, UInt32.toNat_add,
    Nat.mod_eq_of_lt (show hi.toNat + offHi.toNat < 2^32 by omega), Nat.mod_eq_of_lt high]
  omega

theorem decrement (lo hi : UInt32) (positive : 0 < value lo hi) :
    value (lo + 0xffffffff) (Op.sub.eval hi (Op.sltu.eval lo 1)) = value lo hi - 1 := by
  unfold value at positive ⊢
  rw [Op.eval, Op.eval, UInt32.toNat_add, show (0xffffffff : UInt32).toNat = 2^32 - 1 by rfl]
  split <;> rename_i test
  · rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_one] at test
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_one]; omega),
      UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_one] at test
    have limit := lo.toNat_lt
    rw [UInt32.sub_zero, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem guard_test (lo hi : UInt32) (bits : Fin 32) :
    Op.or.eval hi (lo >>> UInt32.ofNat bits.val) = 0 ↔ value lo hi < 2^bits.val := by
  exact RV32ArenaGuard.index_test (fun reg => if reg = 11 then lo else hi) bits

theorem iteration_index (lo hi offLo offHi base : UInt32) (bits : Fin 32)
    (positive : 0 < value lo hi) (bound : value offLo offHi + value lo hi ≤ 2^bits.val)
    (fits : base.toNat + 2^bits.val ≤ 2^32) :
    let prevLo := lo + 0xffffffff
    let prevHi := Op.sub.eval hi (Op.sltu.eval lo 1)
    let sum := Op.add.eval prevLo offLo
    let high := Op.add.eval (Op.add.eval prevHi offHi) (Op.sltu.eval sum prevLo)
    let index := value offLo offHi + (value lo hi - 1)
    Op.or.eval high (sum >>> UInt32.ofNat bits.val) = 0 ∧
      Op.add.eval base sum = addr base index ∧ (Op.add.eval base sum).toNat = base.toNat + index := by
  intro prevLo prevHi sum high index
  have dec : value prevLo prevHi = value lo hi - 1 := decrement lo hi positive
  have inside : index < 2^bits.val := by unfold index; omega
  have encoded : value sum high = index := by
    have total : value prevLo prevHi + value offLo offHi < 2^64 := by omega
    exact (add prevLo prevHi offLo offHi total).trans (by rw [dec, Nat.add_comm])
  have low : sum.toNat = index := by unfold value at encoded; omega
  have address : Op.add.eval base sum = addr base index := by
    rw [addr, ← low, UInt32.ofNat_toNat]; rfl
  exact ⟨(guard_test sum high bits).2 (encoded.symm ▸ inside), address,
    by rw [address]; exact addr_nat fits inside⟩

end LeanNative.RV32PairIndex
