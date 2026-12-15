import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32GatherSelect

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (first second target : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 22 ∧ pc.toNat + 22 < 2^32 ∧
    target.toNat % 2 = 0 ∧ target < pc ∧
    fetchInst code pc = some (.immediate 15 0 second) ∧
    fetchInst code (pc + 4) = some (.branch true 11 10 8) ∧
    fetchInst code (pc + 8) = some (.immediate 15 0 first) ∧
    fetchInst code (pc + 12) = some (.alu .add 9 15 10) ∧
    fetchInst code (pc + 16) = some (.srli 15 9 16) ∧
    fetchInst code (pc + 20) = some (.equality true true 15 0 (target - (pc + 20))))

def offset (first second threshold index : UInt32) :=
  (if threshold < index then second else first) + index

def after (regs : Reg → UInt32) (first second : UInt32) (reg : Reg) :=
  if reg = 15 then 0 else if reg = 9 then offset first second (regs 11) (regs 10) else regs reg

theorem checked_run {pc bytes first second target} (valid : check pc bytes first second target = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (bound : (offset first second (regs 11) (regs 10)).toNat < 65536) :
    RV32Permissions.run fetch readable writable (if regs 11 < regs 10 then 5 else 6) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨target, after regs first second⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, upper, choose, lower, add, shift, back⟩ := valid
  have dest : pc + (20 + (target - (pc + 20))) = target := by
    rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  have zero : offset first second (regs 11) (regs 10) >>> (16 : UInt32) = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt bound
  by_cases side : regs 11 < regs 10 <;>
    simp [offset, side] at zero <;>
    simp [side, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, upper, choose,
      lower, add, shift, back, execute, Op.eval, State.read, State.write, UInt32.add_assoc,
      show UInt32.ofNat (16 : Fin 32).val = 16 by rfl, zero, dest] <;>
    funext reg <;> by_cases hit : reg = 15 <;> by_cases tmp : reg = 9 <;>
      simp [hit, tmp, after, offset, side]

end LeanNative.RV32GatherSelect
