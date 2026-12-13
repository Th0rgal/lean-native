import LeanNative.Semantics.RV32ByteCopy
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

end LeanNative.RV32ByteCopy
