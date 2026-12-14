import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32GatherLoopCopy

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (exit : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 20 ∧ pc.toNat + 20 < 2^32 ∧
    exit.toNat % 2 = 0 ∧ pc + 20 < exit ∧
    fetchInst code pc = some (.compact .add 9 9 14) ∧
    fetchInst code (pc + 2) = none ∧ storeAt code (pc + 2) = none ∧ stackAt code (pc + 2) = none ∧
    loadAt code (pc + 2) = some ⟨9, 15, 0⟩ ∧
    fetchInst code (pc + 6) = some (.alu .add 12 8 10) ∧
    fetchInst code (pc + 10) = some (.addi 10 1) ∧
    fetchInst code (pc + 12) = none ∧ storeAt code (pc + 12) = some ⟨12, 15, 0⟩ ∧
    fetchInst code (pc + 16) = some (.equality false true 10 13 (exit - (pc + 16))))

def copied (regs : Reg → UInt32) (data : Bytes) (reg : Reg) : UInt32 :=
  if reg = 10 then regs 10 + 1 else if reg = 12 then regs 8 + regs 10 else
  if reg = 15 then (data (regs 9 + regs 14)).toUInt32 else if reg = 9 then regs 9 + regs 14 else regs reg

theorem checked_run {pc exit : UInt32} {bytes : List UInt8} (valid : check pc bytes exit = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (source : readable (regs 9 + regs 14) = true)
    (dest : writable (regs 8 + regs 10) = true) :
    RV32Permissions.run fetch readable writable 6 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if regs 10 + 1 = regs 13 then exit else pc + 20, copied regs data⟩,
        put data (regs 8 + regs 10) (data (regs 9 + regs 14))⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, add, noReg, noStore, noStack, load, addr, inc, noAlu, store, branch⟩ := valid
  have target : pc + (16 + (exit - (pc + 16))) = exit := by
    rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  by_cases done : regs 10 + 1 = regs 13 <;>
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, add, noReg, noStore, noStack,
      load, addr, inc, noAlu, store, branch, execute, Op.eval, State.read, State.write,
      UInt32.add_assoc, Load.address, Store.address, source, dest, guard, readByte, RV32Memory.write,
      done, target] <;>
    funext reg <;> by_cases zero : reg = 0 <;> simp [copied, zero, done]

end LeanNative.RV32GatherLoopCopy
