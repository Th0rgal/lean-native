import Wave3Dogfood.ReceiptGate
import Wave3Dogfood.SdfLayout

/-!
# Axiom audit and receipt gate of the `SdfLayout` dogfood kernel (`Wave3Dogfood.AuditSdfLayout`)

Imports the standalone benchmark file `benchmarks/Wave3Dogfood/SdfLayout.lean` unchanged and runs
`#verify_lean_native_axioms for` on the `@[csimp]` theorems registered for it in
`LeanNative.Proofs.dogfoodCsimpTheorems`, then `#verify_wave3_receipt` on its recorded
measurement. Built only by the opt-in `Wave3Dogfood` lake library.
-/

#verify_lean_native_axioms for Wave3Dogfood.SdfLayout

#verify_wave3_receipt Wave3Dogfood.SdfLayout
