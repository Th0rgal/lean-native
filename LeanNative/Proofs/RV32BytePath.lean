import LeanNative.Semantics.RV32BytePath

set_option autoImplicit false

namespace LeanNative.RV32BytePath

open RV32Leaf RV32Scalar RV32Memory RV32ByteStream

private def allow : Writable := fun _ => true

private def check (bytes : List UInt8) (fuel : Nat) (readable writable : Writable) :=
  RV32BytePath.scan (image 0 bytes) readable writable fuel (0, ⟨fun _ => none, fun _ => none⟩)

private def setup : List UInt8 := [0xa1, 0x40, 0x33, 0x81, 0x10, 0x00]

private def path (kind : UInt8) : List UInt8 :=
  setup ++ [0x63, kind, 0x20, 0x00, 0x11, 0xa0, 0x00, 0x00,
    0x83, 0x41, 0x01, 0x00, 0xa3, 0x00, 0x31, 0x00]

private def result (kind : UInt8) (fuel : Nat) := do
  let (pc, trace) ← check (path kind) fuel (fun loc => decide (loc = 16)) (fun loc => decide (loc = 17))
  return (pc, trace.mem 17)

theorem accepts_taken :
    result 0xe4 3 = some (14, none) ∧
    result 0xe4 5 = some (22, some (.byte 16)) := by decide +kernel

theorem accepts_fallthrough_jump :
    result 0xf4 3 = some (10, none) ∧
    result 0xf4 4 = some (14, none) ∧
    result 0xf4 6 = some (22, some (.byte 16)) := by decide +kernel

theorem accepts_backward_jump :
    (check [0xa1, 0x40, 0xfd, 0xbf] 2 allow allow).map (fun point => (point.1, point.2.read 1)) =
      some (0, some (.literal 8)) := by decide +kernel

theorem rejects_symbolic_branch :
    (check ((path 0xe4).take 18 ++ [0x63, 0xe4, 0x21, 0x00]) 5 allow allow).isNone = true ∧
    (check ((path 0xe4).take 18 ++ [0x63, 0xe4, 0x30, 0x00]) 5 allow allow).isNone = true := by decide +kernel

theorem rejects_permissions :
    (check (path 0xe4) 4 (fun loc => decide (loc ≠ 16)) allow).isNone = true ∧
    (check (path 0xf4) 6 allow (fun loc => decide (loc ≠ 17))).isNone = true := by decide +kernel

theorem rejects_unknown_operands :
    (check (setup.set 4 0x30) 2 allow allow).isNone = true ∧
    (check (setup.set 4 0x11) 2 allow allow).isNone = true ∧
    (check ((path 0xe4).set 8 0x30) 3 allow allow).isNone = true ∧
    (check ((path 0xe4).set 8 0x21) 3 allow allow).isNone = true := by decide +kernel

end LeanNative.RV32BytePath
