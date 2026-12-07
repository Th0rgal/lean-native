namespace LeanNative.Spec

def riscvDivU64Spec (lhs rhs : UInt64) : UInt64 := if rhs == 0 then 0xffffffffffffffff else lhs / rhs
def riscvRemU64Spec (lhs rhs : UInt64) : UInt64 := if rhs == 0 then lhs else lhs % rhs

/-- Total LNIR0 unsigned 64-bit division specification (`x / 0 = 0`, matching Lean `UInt64.div`). -/
def lnirUdiv64Spec (lhs rhs : UInt64) : UInt64 :=
  if rhs == 0 then 0 else lhs / rhs

/-- Total LNIR0 unsigned 64-bit remainder specification (`x % 0 = x`, matching Lean `UInt64.mod`). -/
def lnirUrem64Spec (lhs rhs : UInt64) : UInt64 :=
  if rhs == 0 then lhs else lhs % rhs

/-- Masked 64-bit shift specification (`amt &&& 63`), eliminating LLVM overshift poison. -/
def lnirShl64Spec (lhs rhs : UInt64) : UInt64 :=
  lhs <<< (rhs &&& 63)

def lnirLshr64Spec (lhs rhs : UInt64) : UInt64 :=
  lhs >>> (rhs &&& 63)

end LeanNative.Spec
