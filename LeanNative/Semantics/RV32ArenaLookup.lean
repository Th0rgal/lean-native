import LeanNative.Semantics.RV32ArenaGuard
import LeanNative.Semantics.RV32ReadLoaded
import LeanNative.Semantics.RV32Buffers

set_option autoImplicit false

namespace LeanNative.RV32ArenaGuard

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers

def checkLookup (pc : UInt32) (bytes : List UInt8) (base upper lower : UInt32)
    (bits : Fin 32) (fallback : UInt8) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 32 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    base.toNat + 2^bits.val ≤ 2^32 ∧ upper + lower = base ∧
    fetchInst code pc = some (.srli 12 11 bits) ∧
    fetchInst code (pc + 4) = some (.equality true true 12 0 6) ∧
    fetchInst code (pc + 6) = some (.li 10 fallback.toUInt32) ∧
    fetchInst code (pc + 8) = some (.jr 1) ∧
    fetchInst code (pc + 10) = some (.immediate 12 0 upper) ∧
    fetchInst code (pc + 14) = some (.immediate 12 12 lower) ∧
    fetchInst code (pc + 18) = some (.equality false false 10 12 12) ∧
    fetchInst code (pc + 22) = some (.compact .add 11 11 12) ∧
    fetchInst code (pc + 28) = some (.jr 1) ∧ bytes.drop 30 = [0, 0]) &&
    RV32ReadLoaded.check code (pc + 24) ⟨11, 10, 0⟩

def lookup (arena : ByteArray) (index : UInt32) (fallback : UInt8) : UInt8 :=
  if inside : index.toNat < arena.size then arena[index.toNat] else fallback

theorem lookup_correct {pc base upper lower bytes bits fallback}
    (checked : checkLookup pc bytes base upper lower bits fallback = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) {data : Bytes} {arena : ByteArray}
    (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    {regs : Reg → UInt32} (ptr : regs 10 = base) (readable writable : Writable)
    (access : (regs 11).toNat < arena.size → readable (base + regs 11) = true) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable
        (if (regs 11).toNat < arena.size then 8 else 4) ⟨⟨pc, regs⟩, data⟩ = some final ∧
      final.cpu.pc = regs 1 &&& 0xfffffffe ∧
      final.cpu.read 10 = (lookup arena (regs 11) fallback).toUInt32 ∧ final.data = data ∧
      ∀ reg, reg ≠ 10 → reg ≠ 11 → reg ≠ 12 → final.cpu.read reg = (State.mk pc regs).read reg := by
  simp only [checkLookup, Bool.and_eq_true, RV32ReadLoaded.check, decide_eq_true_eq] at checked
  obtain ⟨⟨_, _, _, _, sum, shift, branch, li, early, lui, addi, guardPtr, add, ret, _⟩,
    scalar, rest⟩ := checked
  have test := index_test (fun reg => if reg = 12 then 0 else regs reg) bits
  simp [index64, ← extent] at test
  by_cases inside : (regs 11).toNat < arena.size
  · have zero := test.mpr inside
    have byte := initial.byte (regs 11).toNat inside
    rw [Array.getElem?_eq_getElem (show (regs 11).toNat < arena.data.size from inside),
      addr, UInt32.ofNat_toNat] at byte
    rw [ite_eq_left inside]
    refine ⟨⟨⟨regs 1 &&& 0xfffffffe, fun reg => if reg = 10 then (data (base + regs 11)).toUInt32
      else if reg = 11 then base + regs 11 else if reg = 12 then base else regs reg⟩, data⟩,
      (RV32Permissions.run_loaded loaded ?_).1, ?_⟩
    · simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, shift, branch, zero,
        lui, addi, guardPtr, add, ret, scalar, rest, execute, Op.eval, State.read, State.write,
        UInt32.add_assoc, sum, ptr, readByte, Load.address, UInt32.add_comm (regs 11) base,
        access inside, guard]
      funext reg
      by_cases null : reg = 0
      · subst reg; rfl
      by_cases tmp : reg = 12
      · subst reg; rfl
      simp [null, tmp]
    · simp [lookup, inside, State.read, ← Option.some.inj byte]
      refine ⟨rfl, ?_⟩
      intro reg result index tmp
      simp [result, index, tmp]
  · have nonzero := mt test.mp inside
    rw [ite_eq_right inside]
    refine ⟨⟨⟨regs 1 &&& 0xfffffffe, fun reg => if reg = 10 then fallback.toUInt32
      else if reg = 12 then regs 11 >>> UInt32.ofNat bits.val else regs reg⟩, data⟩,
      (RV32Permissions.run_loaded loaded ?_).1, ?_⟩
    · simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, shift, branch, nonzero,
        li, early, execute, State.read, State.write, UInt32.add_assoc]
      funext reg
      by_cases null : reg = 0
      · subst reg; rfl
      simp [null]
    · simp [lookup, inside, State.read]
      intro reg result _ tmp
      simp [result, tmp]

end LeanNative.RV32ArenaGuard
