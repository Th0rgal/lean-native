import LeanNative.Semantics.RV32Permissions
import LeanNative.Semantics.RV32ScalarLoaded

set_option autoImplicit false

namespace LeanNative.RV32AffineInit

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (base last : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 14 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    base.toNat % 4096 = 0 ∧
    fetchInst code pc = some (.li 9 0) ∧
    fetchInst code (pc + 2) = some (.immediate 11 0 base) ∧
    fetchInst code (pc + 6) = some (.immediate 11 11 0) ∧
    fetchInst code (pc + 10) = some (.immediate 17 0 last))

def after (regs : Reg → UInt32) (base last : UInt32) (reg : Reg) : UInt32 :=
  if reg = 17 then last else if reg = 11 then base else if reg = 9 then 0 else regs reg

theorem checked_run {pc base last : UInt32} {bytes : List UInt8} {fetch : Fetch}
    (valid : check pc bytes base last = true) (loaded : Loaded fetch pc bytes)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 4 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 14, after regs base last⟩, data⟩ := by
  obtain ⟨_, _, _, _, clear, upper, move, limit⟩ := of_decide_eq_true valid
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, UInt32.add_assoc, fetch_loaded loaded clear, fetch_loaded loaded upper,
    fetch_loaded loaded move, fetch_loaded loaded limit]
  funext reg
  by_cases zero : reg = 0
  · subst reg; rfl
  by_cases target : reg = 11 <;> simp [after, zero, target]

end LeanNative.RV32AffineInit
