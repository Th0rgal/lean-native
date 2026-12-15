import LeanNative.Semantics.RV32WriteSource

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory

def exitOffset (isXor : Bool) : UInt32 := if isXor then 48 else 40

def setupCheck (pc : UInt32) (bytes : List UInt8) (isXor : Bool) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 4 = 0 ∧ bytes.length = (exitOffset isXor).toNat + 4 ∧
    pc.toNat + bytes.length ≤ 2^32 ∧
    fetchInst code pc = some (.equality false true 11 0 (exitOffset isXor)) ∧
    fetchInst code (pc + 4) = some (.immediate 13 10 0xffffffff) ∧
    fetchInst code (pc + 8) = some (.immediate 12 12 0xffffffff) ∧
    fetchInst code (pc + exitOffset isXor) = some (.jalr 0 1 0))

variable {pc : UInt32} {bytes : List UInt8} {isXor : Bool} {readable writable : Writable}

private theorem advance {fetch : Fetch} {state : Machine} {fuel : Nat} {inst : Inst}
    (decoded : fetchInst fetch state.cpu.pc = some inst) :
    RV32Permissions.run fetch readable writable (fuel + 1) state =
      RV32Permissions.run fetch readable writable fuel ⟨execute state.cpu inst, state.data⟩ := by
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, decoded]

theorem finish_run (valid : setupCheck pc bytes isXor = true) (regs : Reg → UInt32) (data : Bytes) :
    RV32Permissions.run (image pc bytes) readable writable 1 ⟨⟨pc + exitOffset isXor, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, data⟩ := by
  simp only [setupCheck, decide_eq_true_eq] at valid
  rw [advance (state := ⟨⟨pc + exitOffset isXor, regs⟩, data⟩) valid.2.2.2.2.2.2]
  simp [RV32Permissions.run, execute, State.write, State.read]

theorem zero_run (valid : setupCheck pc bytes isXor = true) (regs : Reg → UInt32) (data : Bytes)
    (zero : regs 11 = 0) :
    RV32Permissions.run (image pc bytes) readable writable 2 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, data⟩ := by
  have decoded := of_decide_eq_true valid
  rw [advance (state := ⟨⟨pc, regs⟩, data⟩) decoded.2.2.2.1]
  simpa [execute, State.read, zero] using finish_run (readable := readable) (writable := writable) valid regs data

def adjusted (regs : Reg → UInt32) (reg : Reg) :=
  if reg = 12 then regs 12 - 1 else if reg = 13 then regs 10 - 1 else regs reg

theorem setup_run (valid : setupCheck pc bytes isXor = true) (regs : Reg → UInt32) (data : Bytes)
    (more : regs 11 ≠ 0) :
    RV32Permissions.run (image pc bytes) readable writable 3 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 12, adjusted regs⟩, data⟩ := by
  simp only [setupCheck, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, guard, biasD, biasS, _⟩ := valid
  rw [advance (state := ⟨⟨pc, regs⟩, data⟩) guard]
  simp [execute, State.read, more]
  rw [advance (state := ⟨⟨pc + 4, regs⟩, data⟩) biasD]
  simp [execute, State.write, State.read, UInt32.add_assoc]
  rw [advance (state := ⟨⟨pc + 8, _⟩, data⟩) biasS]
  simp [RV32Permissions.run, execute, State.write, State.read, UInt32.add_assoc]
  funext reg
  by_cases first : reg = 12
  · subst reg; simp [adjusted, UInt32.sub_eq_add_neg]; rfl
  by_cases second : reg = 13
  · subst reg; simp [adjusted, UInt32.sub_eq_add_neg]; rfl
  simp [adjusted, first, second]

end LeanNative.RV32WriteLoop
