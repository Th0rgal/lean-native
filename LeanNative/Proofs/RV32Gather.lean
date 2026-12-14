import LeanNative.Semantics.RV32Gather

set_option autoImplicit false

namespace LeanNative.RV32Gather

private def sample : List UInt8 := [0x03, 0x46, 0x35, 0x00, 0x23, 0x80, 0xc5, 0,
  0x03, 0x46, 0x15, 0x00, 0xa3, 0x80, 0xc5, 0]

private def offsets (index : Nat) := 3 - 2 * index

theorem reversed_pair : checkImage 2 sample 10 11 offsets 2 = true := by decide +kernel

theorem last_use :
    checkImage 2 ((sample.set 9 0x45).set 14 0xa5) 10 11 offsets 2 = true ∧
    checkImage 2 ((sample.set 1 0x45).set 6 0xa5) 10 11 offsets 2 = false := by decide +kernel

theorem reject_mutants :
    checkImage 2 (sample.set 10 0x25) 10 11 offsets 2 = false ∧
    checkImage 2 (sample.set 12 0x23) 10 11 offsets 2 = false ∧
    checkImage 2 sample 10 11 (fun index => 2^32 + offsets index) 2 = false ∧
    checkImage 2 (sample.take 15) 10 11 offsets 2 = false ∧
    checkImage 0xfffffff0 sample 10 11 offsets 2 = false ∧
    checkImage 2 [] 10 11 offsets 0 = false := by decide +kernel

end LeanNative.RV32Gather
