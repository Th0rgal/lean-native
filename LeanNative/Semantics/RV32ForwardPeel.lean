import LeanNative.Semantics.RV32ForwardRun

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory

def checkPeel (code : Fetch) (pc upper lower : UInt32) (bits : Fin 32) : Bool :=
  decide (fetchInst code pc = some (.branch false 14 13 202) ∧
    fetchInst code (pc + 4) = some (.alu .add 5 14 11) ∧
    fetchInst code (pc + 8) = some (.srli 15 5 bits) ∧
    fetchInst code (pc + 12) = some (.alu .add 16 14 12) ∧
    fetchInst code (pc + 16) = some (.equality true true 15 0 22) ∧
    fetchInst code (pc + 38) = some (.immediate 15 0 upper) ∧
    fetchInst code (pc + 42) = some (.immediate 17 15 lower) ∧
    fetchInst code (pc + 46) = some (.equality false false 10 17 158) ∧
    fetchInst code (pc + 50) = some (.srli 15 16 bits) ∧
    fetchInst code (pc + 54) = some (.equality true true 15 0 34) ∧
    fetchInst code (pc + 88) = some (.compact .add 17 17 5) ∧
    fetchInst code (pc + 94) = some (.immediate 15 0 upper) ∧
    fetchInst code (pc + 98) = some (.immediate 15 15 lower) ∧
    fetchInst code (pc + 102) = some (.equality false false 10 15 102) ∧
    fetchInst code (pc + 106) = some (.compact .add 15 15 16) ∧
    fetchInst code (pc + 112) = some (.immediate 15 14 1) ∧
    fetchInst code (pc + 116) = some (.immediate 10 0 upper) ∧
    fetchInst code (pc + 120) = some (.equality false true 15 13 (-42))) &&
    RV32ReadLoaded.check code (pc + 90) ⟨17, 17, 0⟩ &&
    RV32WriteLoaded.check code (pc + 108) ⟨15, 17, 0⟩

def staged (regs : Reg → UInt32) (reg : Reg) : UInt32 :=
  if reg = 5 then regs 11 + regs 14 else if reg = 16 then regs 12 + regs 14 else
  if reg = 17 then regs 10 else if reg = 15 then 0 else regs reg

def peeled (regs : Reg → UInt32) (upper : UInt32) (byte : UInt8) (reg : Reg) : UInt32 :=
  if reg = 10 then upper else if reg = 15 then regs 14 + 1 else
    if reg = 17 then byte.toUInt32 else staged regs reg

variable {code : Fetch} {pc upper lower : UInt32} {regs : Reg → UInt32}
  {bits : Fin 32} {readable writable : Writable}

theorem stage_run (checked : checkPeel code pc upper lower bits = true)
    (ptr : upper + lower = regs 10) (data : Bytes)
    (range : Range (regs 10) (regs 11) (regs 12) (regs 14) (regs 13) bits readable writable)
    (more : regs 14 < regs 13) :
    RV32Permissions.run code readable writable 10 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 88, staged regs⟩, data⟩ := by
  simp only [checkPeel, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨entry, src, shiftS, dst, testS, lui, addi, guardPtr, shiftD, testD, _⟩, _⟩, _⟩ := checked
  obtain ⟨hs, hd⟩ := range.bounds more
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval,
    State.read, State.write, entry, src, shiftS, dst, testS, lui, addi, guardPtr, shiftD, testD,
    UInt32.add_assoc, UInt32.add_comm (regs 14) (regs 11), UInt32.add_comm (regs 14) (regs 12),
    shift_zero hs, shift_zero hd, more, ptr]
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases tmp : reg = 15
  · subst reg; rfl
  by_cases fromReg : reg = 5
  · subst reg; rfl
  by_cases toReg : reg = 16
  · subst reg; rfl
  simp [staged, null, tmp, fromReg, toReg]

theorem peel_run (checked : checkPeel code pc upper lower bits = true)
    (ptr : upper + lower = regs 10) (data : Bytes)
    (range : Range (regs 10) (regs 11) (regs 12) (regs 14) (regs 13) bits readable writable)
    (more : regs 14 < regs 13) :
    RV32Permissions.run code readable writable 20 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if regs 14 + 1 = regs 13 then pc + 78 else pc + 124,
        peeled regs upper (data (regs 10 + (regs 11 + regs 14)))⟩,
        put data (regs 10 + (regs 12 + regs 14)) (data (regs 10 + (regs 11 + regs 14)))⟩ := by
  rw [RV32Permissions.run_append (stage_run checked ptr data range more) 10]
  simp only [checkPeel, Bool.and_eq_true, RV32ReadLoaded.check, RV32WriteLoaded.check,
    decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, source, lui, addi, guardPtr, target, inc, hi, branch⟩,
    scalar, rest⟩, noScalar, store⟩ := checked
  obtain ⟨read, writeOK⟩ := range.access _ (UInt32.le_refl _) more
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval, State.read,
    State.write, source, lui, addi, guardPtr, target, inc, hi, branch, scalar, rest, noScalar,
    store, UInt32.add_assoc, ptr, staged, read, writeOK, guard, readByte, write, Load.address,
    Store.address]
  constructor
  · by_cases done : regs 14 + 1 = regs 13 <;> simp [done] <;> decide
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases tmp : reg = 15
  · subst reg; rfl
  by_cases byte : reg = 17
  · subst reg; rfl
  simp [null, tmp, byte, peeled, staged]

end LeanNative.RV32ForwardBytes
