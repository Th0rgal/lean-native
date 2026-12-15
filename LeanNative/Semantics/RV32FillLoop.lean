import LeanNative.Semantics.RV32MemoryLoaded
import LeanNative.Semantics.RV32CopyRange

set_option autoImplicit false

namespace LeanNative.RV32FillLoop

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange

def check (pc : UInt32) (bytes : List UInt8) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 12 ∧ pc.toNat + 12 ≤ 2^32 ∧
    fetchInst code pc = none ∧ storeAt code pc = some ⟨13, 11, 0⟩ ∧
    fetchInst code (pc + 4) = some (.addi 12 0xffffffff) ∧
    fetchInst code (pc + 6) = some (.addi 13 1) ∧
    fetchInst code (pc + 8) = some (.equality true false 12 0 (0 - 8)) ∧
    fetchInst code (pc + 10) = some (.jr 1))

def advance (regs : Reg → UInt32) (reg : Reg) :=
  if reg = 13 then regs 13 + 1 else if reg = 12 then regs 12 - 1 else regs reg

variable {pc : UInt32} {bytes : List UInt8} {fetch : Fetch}

theorem iteration (valid : check pc bytes = true) (loaded : Loaded fetch pc bytes)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable)
    (access : writable (regs 13) = true) :
    RV32Permissions.run fetch readable writable 4 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if regs 12 - 1 = 0 then pc + 10 else pc, advance regs⟩,
        put data (regs 13) (regs 11).toUInt8⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, noReg, store, dec, inc, back, _⟩ := valid
  by_cases done : regs 12 + 0xffffffff = 0 <;>
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, noReg, store, dec, inc, back,
      execute, State.read, State.write, Store.address, RV32Memory.write, access, guard,
      UInt32.add_assoc, UInt32.sub_eq_add_neg, show -(1 : UInt32) = 0xffffffff by rfl,
      show (8 : UInt32) + -8 = 0 by decide, done] <;>
    funext reg <;> by_cases zero : reg = 0 <;>
      simp [zero, advance, UInt32.sub_eq_add_neg, show -(1 : UInt32) = 0xffffffff by rfl, done]

theorem checked_run (valid : check pc bytes = true) (loaded : Loaded fetch pc bytes)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable)
    (count : Nat) (positive : 0 < count) (small : count < 2^32)
    (size : regs 12 = UInt32.ofNat count) (fits : (regs 13).toNat + count ≤ 2^32)
    (access : ∀ pos, pos < count → writable (addr (regs 13) pos) = true) :
    ∃ result final, RV32Permissions.run fetch readable writable (4 * count + 1) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, result⟩, final⟩ ∧
      (∀ reg, reg ≠ 12 → reg ≠ 13 → result reg = regs reg) ∧ result 12 = 0 ∧
      (∀ pos, pos < count → final (addr (regs 13) pos) = (regs 11).toUInt8) ∧
      ∀ loc : UInt32, loc.toNat < (regs 13).toNat ∨ (regs 13).toNat + count ≤ loc.toNat →
        final loc = data loc := by
  induction count generalizing regs data with
  | zero => exact False.elim (Nat.lt_irrefl 0 positive)
  | succ count ih =>
    have ran := iteration valid loaded regs data readable writable (by simpa [addr] using access 0 positive)
    have dec : regs 12 - 1 = UInt32.ofNat count := by
      rw [size, UInt32.ofNat_add]; exact UInt32.add_sub_cancel _ 1
    have kept (reg : Reg) (first : reg ≠ 12) (second : reg ≠ 13) : advance regs reg = regs reg := by
      simp [advance, first, second]
    let updated := put data (regs 13) (regs 11).toUInt8
    by_cases last : count = 0
    · subst count
      rw [ite_eq_left (show regs 12 - 1 = 0 from dec)] at ran
      refine ⟨advance regs, updated, ?_, kept, dec, ?_, ?_⟩
      · rw [show 4 * (0 + 1) + 1 = 4 + 1 by rfl, RV32Permissions.run_append ran]
        apply (RV32Permissions.run_loaded loaded ?_).1
        simp only [check, decide_eq_true_eq] at valid
        obtain ⟨_, _, _, _, _, _, _, _, ret⟩ := valid
        simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, ret, execute, State.read,
          show advance regs 1 = regs 1 by rfl, updated]
      · intro pos inside; rw [show pos = 0 by omega]; simp [updated, put, addr]
      · intro loc outside; exact ite_eq_right (by intro eq; subst loc; omega)
    have nonzero : regs 12 - 1 ≠ 0 := by
      rw [dec]; intro zero
      have eq := congrArg UInt32.toNat zero
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), UInt32.toNat_zero] at eq; contradiction
    rw [ite_eq_right nonzero] at ran
    have next : (advance regs 13).toNat = (regs 13).toNat + 1 := by
      change (regs 13 + 1).toNat = _
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have shift (pos : Nat) : addr (advance regs 13) pos = addr (regs 13) (pos + 1) := by
      change regs 13 + 1 + UInt32.ofNat pos = _
      rw [addr, UInt32.ofNat_add, UInt32.add_assoc, UInt32.add_comm 1]; rfl
    obtain ⟨result, final, tail, same, zero, filled, exterior⟩ := ih (advance regs) updated (by omega)
      (by omega) dec (by rw [next]; omega) (by intro pos inside; rw [shift]; exact access _ (by omega))
    refine ⟨result, final, ?_, fun reg first second => (same reg first second).trans (kept reg first second),
      zero, ?_, ?_⟩
    · rw [show 4 * (count + 1) + 1 = 4 + (4 * count + 1) by omega, RV32Permissions.run_append ran]
      exact tail
    · intro pos inside
      cases pos with
      | zero =>
        rw [show addr (regs 13) 0 = regs 13 by simp [addr], exterior _ (.inl (by omega))]
        simp [updated, put]
      | succ pos => rw [← shift]; exact filled pos (by omega)
    · intro loc outside
      rw [exterior loc (by omega)]
      exact ite_eq_right (by intro eq; subst loc; omega)

end LeanNative.RV32FillLoop
