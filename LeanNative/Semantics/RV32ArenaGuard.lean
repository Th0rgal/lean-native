import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32ArenaGuard

open RV32Leaf RV32Scalar RV32Memory

def index64 (regs : Reg → UInt32) : Nat := (regs 12).toNat * 2^32 + (regs 11).toNat

def Valid (base : UInt32) (bits : Fin 32) (regs : Reg → UInt32) : Prop :=
  regs 10 = base ∧ index64 regs < 2^bits.val

def scratch (store : Bool) : Reg := if store then 14 else 13

def check (pc : UInt32) (bytes : List UInt8) (base upper lower : UInt32) (bits : Fin 32)
    (store : Bool) : Bool :=
  let code := image pc bytes
  let tmp := scratch store
  decide (pc.toNat % 4 = 0 ∧ bytes.length = 48 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    base.toNat + 2^bits.val ≤ 2^32 ∧ upper + lower = base ∧
    fetchInst code pc = some (.immediate tmp 0 upper) ∧
    fetchInst code (pc + 4) = some (.immediate tmp tmp lower) ∧
    fetchInst code (pc + 8) = some (.equality false false 10 tmp 36) ∧
    fetchInst code (pc + 12) = some (.srli 10 11 bits) ∧
    fetchInst code (pc + 16) = some (.alu .or 10 12 10) ∧
    fetchInst code (pc + 20) = some (.equality false false 10 0 24))

theorem index_test (regs : Reg → UInt32) (bits : Fin 32) :
    regs 12 ||| (regs 11 >>> UInt32.ofNat bits.val) = 0 ↔ index64 regs < 2^bits.val := by
  have amount : (UInt32.ofNat bits.val).toNat % 32 = bits.val := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show bits.val < 2^32 by omega), Nat.mod_eq_of_lt bits.isLt]
  have limit : 2^bits.val ≤ 2^32 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt bits.isLt)
  rw [UInt32.or_eq_zero_iff, ← UInt32.toNat_inj, ← UInt32.toNat_inj (a := regs 11 >>> _),
    UInt32.toNat_shiftRight, amount, Nat.shiftRight_eq_div_pow, UInt32.toNat_zero, Nat.div_eq_zero_iff]
  have positive : 0 < 2^bits.val := Nat.pow_pos (by decide)
  unfold index64
  exact ⟨fun _ => by omega, fun _ => ⟨by omega, Or.inr (by omega)⟩⟩

def after (regs : Reg → UInt32) (base : UInt32) (bits : Fin 32) (store : Bool) (reg : Reg) : UInt32 :=
  if reg = scratch store then base else if reg = 10 ∧ regs 10 = base then
    regs 12 ||| (regs 11 >>> UInt32.ofNat bits.val) else regs reg

def fuel (regs : Reg → UInt32) (base : UInt32) : Nat := if regs 10 = base then 6 else 3

def nextPC (pc base : UInt32) (bits : Fin 32) (regs : Reg → UInt32) : UInt32 :=
  pc + (if regs 10 = base ∧ index64 regs < 2^bits.val then 24 else 44)

theorem checked_run {pc base upper lower bytes bits store}
    (valid : check pc bytes base upper lower bits store = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable (fuel regs base) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨nextPC pc base bits regs, after regs base bits store⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, sum, lui, addi, ptr, shift, high, branch⟩ := valid
  have nonzero : scratch store ≠ 0 := by cases store <;> decide
  have diff : (10 : Reg) ≠ scratch store := by cases store <;> decide
  have low : (11 : Reg) ≠ scratch store := by cases store <;> decide
  have hi : (12 : Reg) ≠ scratch store := by cases store <;> decide
  by_cases same : regs 10 = base
  · simp [fuel, same, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      lui, addi, ptr, shift, high, branch, execute, State.read, State.write, Op.eval,
      UInt32.add_assoc, nonzero, diff, low, hi, sum, nextPC, ← index_test, -UInt32.or_eq_zero_iff]
    constructor
    · by_cases zero : regs 12 ||| (regs 11 >>> UInt32.ofNat bits.val) = 0 <;>
        simp only [zero, ite_true, ite_false] <;> rfl
    funext reg
    by_cases out : reg = 10
    · subst reg; simp [after, diff, same]
    by_cases tmp : reg = scratch store
    · subst reg; simp [after, out, nonzero]
    simp [after, out, tmp]
  · simp [fuel, same, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      lui, addi, ptr, execute, State.read, State.write, UInt32.add_assoc, nonzero, diff, sum, nextPC]
    funext reg
    by_cases tmp : reg = scratch store
    · subst reg; simp [after, nonzero]
    simp [after, tmp, same]

end LeanNative.RV32ArenaGuard
