import LeanNative.Semantics.RV32FoldBytes
import LeanNative.Tests.RV32FoldBytes

set_option autoImplicit false

namespace LeanNative.RV32FoldBytes

macro "rv32_fold_bytes" fn:ident : tactic => `(tactic| (
  apply validate
  · decide +kernel
  · decide +kernel
  constructor
  · intro acc src fits
    rw [$fn:ident]
    rfl
  · intro acc count src fits nonzero inside
    rw [$fn:ident, dite_eq_right nonzero]
    first
    | rfl
    | dsimp only
      first | rw [UInt32.add_comm _ acc] | rw [UInt32.mul_comm _ acc]
      try rfl
))

end LeanNative.RV32FoldBytes
