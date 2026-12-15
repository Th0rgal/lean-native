import LeanNative.Semantics.RV32PairWindow

set_option autoImplicit false

namespace LeanNative.RV32PairPrologue

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32PairIndex

def exitOffset (isXor : Bool) : UInt32 := if isXor then 0xe8 else 0xd8

def check (pc base : UInt32) (bytes : List UInt8) (isXor : Bool) : Bool :=
  let code := image pc bytes
  let last := exitOffset isXor
  decide (fetchInst code pc = some (.alu .or 17 15 16) ∧
    fetchInst code (pc + 4) = some (.equality false true 17 0 (last - 4)) ∧
    fetchInst code (pc + 8) = some (.immediate 17 0 base) ∧
    fetchInst code (pc + 12) = some (.immediate 17 17 0) ∧
    fetchInst code (pc + 16) = some (.equality false false 10 17 (last - 12)) ∧
    fetchInst code (pc + last) = some (.jalr 0 1 0))

def prepared (regs : Reg → UInt32) (value : UInt32) (reg : Reg) : UInt32 :=
  if reg = 17 then value else regs reg

variable {pc base : UInt32} {bytes : List UInt8} {isXor : Bool} {fetch : Fetch}
  {regs : Reg → UInt32} {read write : Writable}

theorem finish (checked : check pc base bytes isXor = true) (loaded : Loaded fetch pc bytes)
    (data : Bytes) :
    RV32Permissions.run fetch read write 1 ⟨⟨pc + exitOffset isXor, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, data⟩ := by
  have ret := (of_decide_eq_true checked).2.2.2.2.2
  exact (RV32Permissions.run_loaded loaded (RV32Permissions.return_run regs data (.inl ret))).1

theorem empty (checked : check pc base bytes isXor = true) (loaded : Loaded fetch pc bytes)
    (zero : value (regs 15) (regs 16) = 0) (data : Bytes) :
    RV32Permissions.run fetch read write 3 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, prepared regs 0⟩, data⟩ := by
  obtain ⟨first, branch, _, _, _, ret⟩ := of_decide_eq_true checked
  have test := (zero_test ..).mpr zero
  apply (RV32Permissions.run_loaded loaded _).1
  cases isXor <;> simp [exitOffset] at branch ret <;>
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, first, branch, ret,
      execute, State.write, State.read, test, UInt32.add_assoc]
  all_goals funext reg; by_cases hit : reg = 17 <;> simp [prepared, hit]

theorem nonempty (checked : check pc base bytes isXor = true) (loaded : Loaded fetch pc bytes)
    (positive : 0 < value (regs 15) (regs 16)) (data : Bytes) :
    RV32Permissions.run fetch read write 5 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if regs 10 = base then pc + 20 else pc + (exitOffset isXor + 4),
        prepared regs base⟩, data⟩ := by
  obtain ⟨first, branch, load, move, guard, _⟩ := of_decide_eq_true checked
  have test : Op.or.eval (regs 15) (regs 16) ≠ 0 := fun eq => (Nat.ne_of_gt positive) ((zero_test ..).mp eq)
  apply (RV32Permissions.run_loaded loaded _).1
  cases isXor <;> by_cases same : regs 10 = base <;>
    simp [exitOffset] at branch guard <;>
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, first, branch, load, move,
      guard, execute, State.write, State.read, test, UInt32.add_assoc, same, exitOffset]
  all_goals funext reg; by_cases hit : reg = 17 <;> simp [prepared, hit]

theorem first_window (checked : check pc base bytes isXor = true)
    (windows : RV32PairWindow.checkImage pc bytes isXor = true) (loaded : Loaded fetch pc bytes)
    (pointer : regs 10 = base) (positive : 0 < value (regs 15) (regs 16))
    (src : value (regs 13) (regs 14) + value (regs 15) (regs 16) ≤ 65536)
    (dst : value (regs 11) (regs 12) + value (regs 15) (regs 16) ≤ 65536)
    (fits : base.toNat + 65536 ≤ 2^32) (data : Bytes) :
    RV32Permissions.run fetch read write 22 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 88, RV32PairWindow.after (prepared regs base) isXor false⟩, data⟩ := by
  have entry := nonempty (read := read) (write := write) checked loaded positive data
  rw [ite_eq_left pointer] at entry
  have window := RV32PairWindow.loaded_run (regs := prepared regs base) windows loaded
    positive src dst fits false data read write
  rw [show 22 = 5 + 17 from rfl, RV32Permissions.run_append entry]
  simpa [RV32PairWindow.offset, UInt32.add_assoc] using window

end LeanNative.RV32PairPrologue
