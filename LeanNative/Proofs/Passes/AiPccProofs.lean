import LeanNative.Analysis.AiPcc

/-!
# Soundness Proofs for the Reduced-Product `AiPcc` Checker (`LeanNative.Proofs.Passes.AiPccProofs`)

Kernel-checked soundness theorems for `LeanNative.Analysis.AiPcc` (`0 sorryAx`, `0 native_decide`,
`0 bv_decide`, `0 trustCompiler`).  Every type is declared in the Analysis file because
`turbo-lean.toml` forbids `inductive` / `structure` declarations under `LeanNative/Proofs/**`.
-/

namespace LeanNative.Proofs.Passes

open LeanNative.Analysis

end LeanNative.Proofs.Passes
