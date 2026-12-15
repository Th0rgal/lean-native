import LeanNative.Semantics.RV32WriteRun
import LeanNative.Semantics.RV32ReadLoaded
import LeanNative.Semantics.RV32WriteLoaded

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory

private def xorReversed (pc : UInt32) (bytes : List UInt8) : Bool :=
  decide (fetchInst (image pc bytes) (pc + 32) = some (.alu .xor 11 14 16))

def bodyCheck (pc : UInt32) (bytes : List UInt8) (isXor : Bool) : Bool :=
  let code := image pc bytes
  decide (fetchInst code (pc + 12) = some (.alu .add 14 12 11)) &&
  RV32ReadLoaded.check code (pc + 16) ⟨14, 14, 0⟩ &&
  if isXor then
    decide (fetchInst code (pc + 20) = some (.alu .add 15 13 11)) &&
    RV32ReadLoaded.check code (pc + 24) ⟨15, 16, 0⟩ &&
    decide (fetchInst code (pc + 28) = some (.immediate 17 11 0xffffffff) ∧
      fetchInst code (pc + 32) = some (.alu .xor 11
        (if xorReversed pc bytes then 14 else 16) (if xorReversed pc bytes then 16 else 14))) &&
    RV32WriteLoaded.check code (pc + 36) ⟨15, 11, 0⟩ &&
    decide (fetchInst code (pc + 40) = some (.immediate 11 17 0) ∧
      fetchInst code (pc + 44) = some (.equality false false 17 0 0xffffffe0))
  else
    decide (fetchInst code (pc + 20) = some (.immediate 15 11 0xffffffff) ∧
      fetchInst code (pc + 24) = some (.alu .add 11 13 11)) &&
    RV32WriteLoaded.check code (pc + 28) ⟨11, 14, 0⟩ &&
    decide (fetchInst code (pc + 32) = some (.immediate 11 15 0) ∧
      fetchInst code (pc + 36) = some (.equality false false 15 0 0xffffffe8))

theorem iteration {pc : UInt32} {bytes : List UInt8} {isXor : Bool}
    (checked : bodyCheck pc bytes isXor = true) : BodyStep pc bytes isXor := by
  intro regs data readable writable readSrc writeDst readDst
  cases isXor <;>
    simp [bodyCheck, RV32ReadLoaded.check, RV32WriteLoaded.check] at checked <;>
    simp at readDst
  case' true =>
    cases order : xorReversed pc bytes <;> simp [order] at checked
  all_goals
    obtain ⟨initial, middle, move, back⟩ := checked
    simp [*, bodySteps, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      execute, State.read, State.write, readByte, write, Load.address, Store.address,
      Op.eval, guard, UInt32.add_assoc, headPC, exitOffset, combine, UInt32.sub_eq_add_neg,
      show -(1 : UInt32) = 0xffffffff by rfl, UInt8.xor_comm]
    refine ⟨_, ⟨?_, rfl⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · split <;> rfl
    intro reg keep
    have ne (index : Reg) (temp : temporary index = true) : reg ≠ index := by
      intro same
      rw [same, temp] at keep
      contradiction
    simp [ne 11 (by decide), ne 14 (by decide), ne 15 (by decide)]
    try simp [ne 16 (by decide), ne 17 (by decide)]

end LeanNative.RV32WriteLoop
