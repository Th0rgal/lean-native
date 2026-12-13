import LeanNative.Semantics.RV32CopyRange
import LeanNative.Semantics.RV32Scalar

set_option autoImplicit false

namespace LeanNative.RV32ByteCopy

open RV32Memory RV32Scalar

private def pair : List UInt8 := [0x03, 0xc6, 0x05, 0, 0x23, 0, 0xc5, 0]

theorem decode_pair : inferPair (image 0 pair) 0 = some (⟨11, 12, 0⟩, ⟨10, 12, 0⟩) := by
  decide +kernel

theorem reject_pair :
    inferPair (image 0 (pair.set 6 0xb5)) 0 = none ∧
    inferPair (image 0 ((pair.set 1 0xc0).set 6 0x05)) 0 = none ∧
    inferPair (image 0 (pair.take 7)) 0 = none ∧
    inferPair (image 1 pair) 1 = none := by decide +kernel

theorem alias_pair (regs : RV32Leaf.Reg → UInt32) (data : Bytes) (allowed : Writable) :
    let start : Machine := ⟨⟨0, regs⟩, data⟩
    let target := (data (regs 11)).toUInt32
    RV32Memory.run (image 0 (pair.set 6 0xc6)) allowed 2 start =
      if allowed (regs 11) && allowed target then some (result start 12 (regs 11) target) else none := by
  have decoded : inferPair (image 0 (pair.set 6 0xc6)) 0 = some (⟨11, 12, 0⟩, ⟨12, 12, 0⟩) := by
    decide +kernel
  simpa [destination, readByte, Store.address, Load.address, RV32Leaf.State.write,
    RV32Leaf.State.read] using infer_correct allowed ⟨⟨0, regs⟩, data⟩ decoded

private def sample : Machine :=
  ⟨⟨0, fun reg => if reg = 11 then 0x100 else 0x200⟩, fun address => if address = 0x100 then 0x42 else 0⟩

theorem asymmetric_access :
    let fetch := image 0 pair
    let readOnly := fun address : UInt32 => address == 0x100
    let writeOnly := fun address : UInt32 => address == 0x200
    (RV32Permissions.run fetch readOnly writeOnly 2 sample).map
      (fun state => (state.cpu.pc, state.data 0x200)) = some (8, 0x42) ∧
    (RV32Permissions.run fetch writeOnly writeOnly 2 sample).isNone = true ∧
    (RV32Permissions.run fetch readOnly readOnly 2 sample).isNone = true ∧
    (RV32Permissions.run fetch readOnly readOnly 1 sample).map
      (fun state => (state.cpu.pc, state.cpu.read 12)) = some (4, 0x42) := by decide +kernel

end LeanNative.RV32ByteCopy

namespace LeanNative.RV32CopyRange

open RV32Scalar

private def copyTwo : List UInt8 := [0x03, 0xc6, 0x05, 0, 0x23, 0, 0xc5, 0,
  0x83, 0xc5, 0x15, 0, 0xa3, 0, 0xb5, 0, 0x67, 0x80, 0, 0]

theorem copy_two_checked : checkCopy (image 0x20000 copyTwo) 0x20000 2 = true := by decide +kernel

theorem copy_mutants :
    checkCopy (image 0 (copyTwo.set 10 5)) 0 2 = false ∧
    checkCopy (image 0 (copyTwo.set 12 0x23)) 0 2 = false ∧
    checkCopy (image 0 (copyTwo.set 17 0)) 0 2 = false ∧
    checkCopy (image 0 ((copyTwo.set 0 0x83).set 1 0xc5 |>.set 6 0xb5)) 0 2 = false ∧
    checkCopy (image 0 (copyTwo.take 19)) 0 2 = false := by decide +kernel

theorem range_edges : Bounds 0xfffffffe 0 2 ∧ ¬Bounds 0 1 2 ∧ ¬Bounds 0 0xffffffff 2 := by
  refine ⟨⟨by decide, by decide, by decide⟩, fun overlap => ?_, fun wrap => ?_⟩
  · exact (by decide : ¬(UInt32.toNat 0 + 2 ≤ UInt32.toNat 1 ∨ UInt32.toNat 1 + 2 ≤ UInt32.toNat 0)) overlap.disjoint
  · exact (by decide : ¬(UInt32.toNat 0xffffffff + 2 ≤ 2 ^ 32)) wrap.dstEnd

end LeanNative.RV32CopyRange
