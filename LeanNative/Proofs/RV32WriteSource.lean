import LeanNative.Semantics.RV32WriteSource
import LeanNative.Tests.RV32WriteLoop

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

macro "rv32_write_recurrence" fn:ident : tactic => `(tactic| (
  constructor
  · intro dst src hd hs
    rw [$fn:ident]
    rfl
  · intro dst count src hd hs nonzero insideD insideS
    rw [$fn:ident, dite_eq_right nonzero]
    first | rfl | (simp only [update, combine, UInt8.xor_comm]; rfl)
))

theorem copy_recurrence : Recurrence copyBytes false := by rv32_write_recurrence copyBytes

theorem xor_recurrence : Recurrence xorBytes true := by rv32_write_recurrence xorBytes

theorem xor_comm_recurrence : Recurrence xorBytesComm true := by rv32_write_recurrence xorBytesComm

end LeanNative.RV32WriteLoop
