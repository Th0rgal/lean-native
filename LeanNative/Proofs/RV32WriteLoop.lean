import LeanNative.Semantics.RV32WritePrefix
import LeanNative.Semantics.RV32WriteArena
import LeanNative.Proofs.RV32WriteSource

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

macro "rv32_write_loop" fn:ident : tactic => `(tactic| (
  apply source_correct
  · decide +kernel
  rv32_write_recurrence $fn:ident
))

end LeanNative.RV32WriteLoop
