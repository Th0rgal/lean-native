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
    rfl
))

end LeanNative.RV32FoldBytes
