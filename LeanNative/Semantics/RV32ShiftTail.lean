import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32ShiftTail

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (target : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 16 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    fetchInst code pc = some (.compact .add 10 0 12) ∧
    fetchInst code (pc + 2) = some (.compact .add 11 0 13) ∧
    fetchInst code (pc + 4) = some (.compact .add 12 0 14) ∧
    fetchInst code (pc + 6) = some (.compact .add 13 0 15) ∧
    fetchInst code (pc + 8) = some (.compact .add 14 0 16) ∧
    fetchInst code (pc + 10) = some (.compact .add 15 0 17) ∧
    fetchInst code (pc + 12) = some (.jal 0 (target - (pc + 12))))

def after (regs : Reg → UInt32) (reg : Reg) : UInt32 :=
  if reg = 15 then regs 17 else if reg = 14 then regs 16 else
  if reg = 13 then regs 15 else if reg = 12 then regs 14 else
  if reg = 11 then regs 13 else if reg = 10 then regs 12 else regs reg

theorem checked_run {pc bytes target} (valid : check pc bytes target = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 7 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨target, after regs⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, mv0, mv1, mv2, mv3, mv4, mv5, jump⟩ := valid
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
    mv0, mv1, mv2, mv3, mv4, mv5, jump, execute, State.read, State.write, Op.eval,
    UInt32.add_assoc]
  constructor
  · rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  funext reg
  by_cases zero : reg = 0
  · subst reg; simp [after]
  simp [after, zero]

end LeanNative.RV32ShiftTail
