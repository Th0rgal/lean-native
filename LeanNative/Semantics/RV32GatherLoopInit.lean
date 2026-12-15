import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32GatherLoopInit

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (src dst threshold count : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 26 ∧ pc.toNat + 46 < 2^32 ∧
    fetchInst code pc = some (.li 10 0) ∧
    fetchInst code (pc + 2) = some (.li 11 threshold) ∧
    fetchInst code (pc + 4) = some (.immediate 12 0 dst) ∧
    fetchInst code (pc + 8) = some (.immediate 8 12 0) ∧
    fetchInst code (pc + 12) = some (.immediate 13 0 count) ∧
    fetchInst code (pc + 16) = some (.immediate 14 0 src) ∧
    fetchInst code (pc + 20) = some (.immediate 14 14 0) ∧
    fetchInst code (pc + 24) = some (.jump 22))

def initialized (regs : Reg → UInt32) (src dst threshold count : UInt32) (reg : Reg) : UInt32 :=
  if reg = 14 then src else if reg = 13 then count else if reg = 8 then dst else
  if reg = 12 then dst else if reg = 11 then threshold else if reg = 10 then 0 else regs reg

theorem checked_run {pc src dst threshold count : UInt32} {bytes : List UInt8}
    (valid : check pc bytes src dst threshold count = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 8 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 46, initialized regs src dst threshold count⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, zero, limit, dest, save, size, source, move, jump⟩ := valid
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, zero, limit, dest, save,
    size, source, move, jump, execute, State.read, State.write, UInt32.add_assoc]
  funext reg
  by_cases zeroReg : reg = 0
  · simp [initialized, zeroReg]
  by_cases sourceReg : reg = 14 <;> simp [initialized, zeroReg, sourceReg]

end LeanNative.RV32GatherLoopInit
