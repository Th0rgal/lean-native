import LeanNative.Semantics.RV32RoleGuard

set_option autoImplicit false

namespace LeanNative.RV32RoleGuard

private def backward : List UInt8 := [
  0xb7, 0x32, 3, 0, 0x93, 0x82, 2, 0, 0x63, 0x10, 0x55, 2,
  0x37, 0x55, 5, 0, 0x13, 5, 5, 0, 0x63, 0x9a, 0xa5, 0,
  0x32, 0x85, 0xb6, 0x85, 0x3a, 0x86, 0xbe, 0x86, 0x42, 0x87, 0xc6, 0x87,
  0x6f, 0xf0, 0xbf, 0xfd, 0, 0]

theorem backward_entry : checkEntry 2 backward 0x33000 0x55000 0 = true := by decide +kernel

theorem backward_rejections :
    checkEntry 2 backward 0x55000 0x33000 0 = false ∧
    checkEntry 2 backward 0x33000 0x55000 4 = false ∧
    checkEntry 2 (backward.set 36 0xef) 0x33000 0x55000 0 = false ∧
    checkEntry 2 (backward.set 40 1) 0x33000 0x55000 0 = false ∧
    checkEntry 2 (backward.take 41) 0x33000 0x55000 0 = false ∧
    checkEntry 0xffffffde backward 0x33000 0x55000 0xffffffdc = false := by decide +kernel

end LeanNative.RV32RoleGuard
