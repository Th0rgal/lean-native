import LeanNative.Semantics.RV32CopyLoaded

set_option autoImplicit false

namespace LeanNative.RV32ReadLoaded

open RV32Leaf RV32Memory RV32Scalar

def check (fetch : Fetch) (pc : UInt32) (op : Load) : Bool :=
  decide (fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
    loadAt fetch pc = some op)

theorem step_loaded {fetch : Fetch} {pc : UInt32} {bytes : List UInt8} {start : Machine}
    {op : Load} {readable writable : Writable} (mapped : Loaded fetch pc bytes)
    (checked : check (image pc bytes) start.cpu.pc op = true)
    (access : readable (op.address start.cpu) = true) :
    RV32Permissions.step fetch readable writable start = some (readByte start op) := by
  obtain ⟨reg, store, stack, load⟩ := of_decide_eq_true checked
  obtain ⟨sameReg, sameStore, sameStack, sameLoad⟩ := RV32CopyRange.decoders_loaded mapped (.inl ⟨op, load⟩)
  simp [RV32Permissions.step, RV32Leaf.step, sameReg, sameStore, sameStack, sameLoad, reg, store,
    stack, load, access, guard]

end LeanNative.RV32ReadLoaded
