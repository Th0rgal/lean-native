import LeanNative.Semantics.RV32LiteralStores

set_option autoImplicit false

namespace LeanNative.RV32LiteralStores

private def fixture : List UInt8 :=
  [0x37, 0x05, 0x04, 0x00, 0x93, 0x0c, 0x05, 0x00,
   0x23, 0x83, 0x0c, 0x28, 0x13, 0x08, 0x80, 0x02, 0x23, 0x83, 0x0c, 0x29]

private def writes : List Effect := [(0x40286, 0), (0x40286, 40)]

theorem accepts_overwrite : check 0x2082 fixture 5 writes [(2, none), (16, some 40)] = true ∧
    lookup writes 0x40286 = some 40 ∧ lookup writes 0x40285 = none := by decide +kernel

theorem rejects_unresolved :
    check 0x2082 (fixture.drop 4) 4 writes [] = false ∧
    check 0x2082 (fixture.set 18 0x1c) 5 writes [] = false ∧
    check 0x2082 (fixture.set 12 0x63) 5 writes [] = false := by decide +kernel

theorem rejects_wrong_summary :
    check 0x2082 fixture 5 writes.reverse [] = false ∧
    check 0x2082 fixture 5 writes [(16, none)] = false ∧
    check 0x2082 fixture 5 writes [(2, some 0)] = false ∧
    check 0x2082 fixture 4 [(0x40286, 0)] [] = false ∧
    check 0x2082 (fixture.take 19) 5 writes [] = false := by decide +kernel

end LeanNative.RV32LiteralStores
