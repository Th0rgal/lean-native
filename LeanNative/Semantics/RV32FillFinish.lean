import LeanNative.Semantics.RV32MemoryLoaded
import LeanNative.Semantics.RV32WriteLoaded

set_option autoImplicit false

namespace LeanNative.RV32FillFinish

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (base offset : UInt32) (marker : UInt8) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 18 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    fetchInst code pc = some (.immediate 10 0 base) ∧
    fetchInst code (pc + 4) = some (.li 11 marker.toUInt32) ∧
    fetchInst code (pc + 10) = some (.immediate 10 0 base) ∧
    fetchInst code (pc + 14) = some (.immediate 10 10 0)) &&
    RV32WriteLoaded.check code (pc + 6) ⟨10, 11, offset⟩

def after (regs : Reg → UInt32) (base : UInt32) (marker : UInt8) (reg : Reg) : UInt32 :=
  if reg = 10 then base else if reg = 11 then marker.toUInt32 else regs reg

theorem checked_run {pc bytes base offset marker}
    (checked : check pc bytes base offset marker = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (access : writable (base + offset) = true) :
    RV32Permissions.run fetch readable writable 5 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 18, after regs base marker⟩, put data (base + offset) marker⟩ := by
  simp only [check, Bool.and_eq_true, RV32WriteLoaded.check, decide_eq_true_eq] at checked
  obtain ⟨⟨_, _, _, lui, li, reload, mv⟩, scalar, store⟩ := checked
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, lui, li, scalar, store,
    reload, mv, execute, State.read, State.write, UInt32.add_assoc, write, Store.address,
    access, guard]
  funext reg
  by_cases out : reg = 10
  · subst reg; rfl
  by_cases tmp : reg = 11
  · subst reg; rfl
  simp [after, out, tmp]

end LeanNative.RV32FillFinish
