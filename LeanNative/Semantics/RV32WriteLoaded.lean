import LeanNative.Semantics.RV32CopyLoaded

set_option autoImplicit false

namespace LeanNative.RV32WriteLoaded

open RV32Leaf RV32Memory RV32Scalar

def check (fetch : Fetch) (pc : UInt32) (op : Store) : Bool :=
  decide (fetchInst fetch pc = none ∧ storeAt fetch pc = some op)

theorem step_loaded {fetch : Fetch} {pc : UInt32} {bytes : List UInt8} {start : Machine}
    {op : Store} {readable writable : Writable} (mapped : Loaded fetch pc bytes)
    (checked : check (image pc bytes) start.cpu.pc op = true)
    (access : writable (op.address start.cpu) = true) :
    RV32Permissions.step fetch readable writable start = some (write start op) := by
  obtain ⟨reg, store⟩ := of_decide_eq_true checked
  obtain ⟨sameReg, sameStore, _⟩ := RV32CopyRange.decoders_loaded mapped (.inr ⟨op, store⟩)
  simp [RV32Permissions.step, RV32Leaf.step, sameReg, sameStore, reg, store, access, guard]

end LeanNative.RV32WriteLoaded
