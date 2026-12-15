import LeanNative.Semantics.RV32ByteStream

set_option autoImplicit false

namespace LeanNative.RV32ByteStream

open RV32Leaf RV32Scalar RV32Memory

private def emptyTrace : Trace := ⟨fun _ => none, fun _ => none⟩

private def copy : List UInt8 :=
  [0x93, 0x00, 0x00, 0x01, 0x03, 0xc1, 0x00, 0x00, 0xa3, 0x80, 0x20, 0x00]

private def check (bytes : List UInt8) (fuel : Nat) (readable writable : Writable) :=
  scan (image 0 bytes) readable writable fuel 0 emptyTrace

private def allow : Writable := fun _ => true

theorem accepts_copy :
    (check copy 3 (fun loc => decide (loc = 16)) (fun loc => decide (loc = 17)) >>= fun trace => trace.mem 17) =
      some (.byte 16) := by decide +kernel

theorem accepts_disjoint_reload :
    (check (copy ++ [0x83, 0xc1, 0x00, 0x00]) 4 allow allow >>= fun trace => trace.read 3) =
      some (.byte 16) := by decide +kernel

theorem rejects_read_after_write :
    (check (copy ++ [0x83, 0xc1, 0x10, 0x00]) 4 allow allow).isNone = true := by decide +kernel

theorem rejects_permissions :
    (check copy 2 (fun loc => decide (loc ≠ 16)) allow).isNone = true ∧
    (check copy 3 allow (fun loc => decide (loc ≠ 17))).isNone = true := by decide +kernel

theorem rejects_unknown_bases :
    (check (copy.drop 4) 1 allow allow).isNone = true ∧
    (check (copy.set 10 0x21) 3 allow allow).isNone = true ∧
    (check ((copy.set 9 0x00).set 10 0x21) 3 allow allow).isNone = true := by decide +kernel

theorem rejects_unknown_source :
    (check (copy.set 10 0x30) 3 allow allow).isNone = true := by decide +kernel

theorem rejects_nonconstant_arithmetic :
    (check (copy ++ [0x93, 0x01, 0x11, 0x00]) 4 allow allow).isNone = true := by decide +kernel

theorem rejects_truncated_store :
    (check (copy.take 11) 3 allow allow).isNone = true := by decide +kernel

end LeanNative.RV32ByteStream
