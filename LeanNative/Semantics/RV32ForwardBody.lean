import LeanNative.Semantics.RV32ForwardBytes

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory

def checkBody (code : Fetch) (pc : UInt32) (bits : Fin 32) : Bool :=
  decide (pc.toNat % 2 = 0 ∧ pc.toNat + 44 ≤ 2^32 ∧
    fetchInst code pc = some (.alu .add 15 12 14) ∧
    fetchInst code (pc + 4) = some (.alu .add 11 13 14) ∧
    fetchInst code (pc + 8) = some (.cshift false 11 bits) ∧
    fetchInst code (pc + 10) = some (.cshift false 15 bits) ∧
    fetchInst code (pc + 12) = some (.equality true true 11 0 6) ∧
    fetchInst code (pc + 18) = some (.equality true false 15 0 (-28)) ∧
    fetchInst code (pc + 20) = some (.alu .add 11 16 14) ∧
    fetchInst code (pc + 28) = some (.alu .add 11 5 14) ∧
    fetchInst code (pc + 36) = some (.addi 14 1) ∧
    fetchInst code (pc + 38) = some (.equality false false 6 14 (-38)) ∧
    fetchInst code (pc + 42) = some (.jr 1)) &&
    RV32ReadLoaded.check code (pc + 24) ⟨11, 15, 0⟩ &&
    RV32WriteLoaded.check code (pc + 32) ⟨11, 15, 0⟩

structure Cursor (regs : Reg → UInt32) (base src dst index len bias : UInt32) : Prop where
  source : regs 13 + regs 14 = src + index
  target : regs 12 + regs 14 = dst + index
  fromPtr : regs 16 = base + regs 13
  toPtr : regs 5 = base + regs 12
  counter : regs 14 + bias = index
  limit : regs 6 + bias = len

def advance (regs : Reg → UInt32) (address : UInt32) (value : UInt8) (reg : Reg) : UInt32 :=
  if reg = 14 then regs 14 + 1 else if reg = 11 then address else
    if reg = 15 then value.toUInt32 else regs reg

variable {code : Fetch} {pc base src dst index len bias : UInt32} {regs : Reg → UInt32}
  {bits : Fin 32} {readable writable : Writable}

theorem Cursor.advance_cursor (cursor : Cursor regs base src dst index len bias)
    (address : UInt32) (value : UInt8) :
    Cursor (advance regs address value) base src dst (index + 1) len bias := by
  constructor
  · change regs 13 + (regs 14 + 1) = _
    rw [← UInt32.add_assoc, cursor.source, UInt32.add_assoc]
  · change regs 12 + (regs 14 + 1) = _
    rw [← UInt32.add_assoc, cursor.target, UInt32.add_assoc]
  · exact cursor.fromPtr
  · exact cursor.toPtr
  · change regs 14 + 1 + bias = _
    rw [UInt32.add_assoc, UInt32.add_comm 1 bias, ← UInt32.add_assoc, cursor.counter]
  · exact cursor.limit

theorem shift_zero {offset : UInt32} (bound : offset.toNat < 2^bits.val) :
    offset >>> UInt32.ofNat bits.val = 0 := by
  have test := RV32ArenaGuard.index_test (fun reg => if reg = 12 then 0 else offset) bits
  simp [RV32ArenaGuard.index64] at test
  exact test.mpr bound

theorem body_step (checked : checkBody code pc bits = true)
    (cursor : Cursor regs base src dst index len bias) (data : Bytes)
    (hs : (src + index).toNat < 2^bits.val) (hd : (dst + index).toNat < 2^bits.val)
    (read : readable (base + (src + index)) = true) (writeOK : writable (base + (dst + index)) = true) :
    RV32Permissions.run code readable writable 12 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if index + 1 = len then pc + 42 else pc,
        advance regs (base + (dst + index)) (data (base + (src + index)))⟩,
        put data (base + (dst + index)) (data (base + (src + index)))⟩ := by
  simp only [checkBody, Bool.and_eq_true, RV32ReadLoaded.check, RV32WriteLoaded.check,
    decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_, _, addD, addS, shiftS, shiftD, guardS, guardD, addrS, addrD, inc, back, _⟩,
    scalar, rest⟩, noScalar, store⟩ := checked
  have stop : regs 6 = regs 14 + 1 ↔ index + 1 = len := by
    rw [← cursor.limit, ← cursor.counter, UInt32.add_assoc (regs 14) bias,
      UInt32.add_comm bias 1, ← UInt32.add_assoc, UInt32.add_left_inj, eq_comm]
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval,
    State.read, State.write, addD, addS, shiftS, shiftD, guardS, guardD, addrS, addrD, inc, back,
    scalar, rest, noScalar, store, cursor.fromPtr, cursor.toPtr, UInt32.add_assoc,
    cursor.source, cursor.target, shift_zero hs, shift_zero hd, read, writeOK, guard,
    readByte, write, Load.address, Store.address, stop]
  constructor
  · by_cases done : index + 1 = len <;> simp [done] <;> decide
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases tmp : reg = 11
  · subst reg; rfl
  by_cases val : reg = 15
  · subst reg; rfl
  simp [null, tmp, val, advance]

end LeanNative.RV32ForwardBytes
