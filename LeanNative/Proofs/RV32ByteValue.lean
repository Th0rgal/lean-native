import LeanNative.Semantics.RV32BytePath
import LeanNative.Tests.RV32ByteValue

set_option autoImplicit false

namespace LeanNative.RV32ByteValue

open RV32ByteStream RV32Scalar

private def probe (bytes : List UInt8) := do
  let (pc, trace) ← RV32BytePath.scan (image 0 bytes) (fun _ => true) (fun _ => false) 5
    (0, ⟨fun _ => none, fun _ => none⟩)
  return (pc, trace.read 8)

private def expected : Value :=
  let high := Value.shift true (.byte 1) 8
  .binary .xor (.binary .or (.byte 0) high) high

theorem accepts_compact_shift_or : probe compactShiftOr = some (16, some expected) := by
  decide +kernel

theorem accepts_compact_xor : probe compactXor = some (18, some expected) := by
  decide +kernel

theorem accepts_right_shifts : probe rightShifts = some (18, some
    (.binary .xor (.shift false (.shift false (.byte 0) 1) 2) (.literal 255))) := by
  decide +kernel

theorem rejects_unknown_sources :
    (probe (compactShiftOr.set 9 0x05)).isNone = true ∧
    (probe (compactShiftOr.set 10 0x49)).isNone = true ∧
    (probe (compactXor.set 16 0x29)).isNone = true := by
  decide +kernel

end LeanNative.RV32ByteValue
