import Wave3Dogfood.ReceiptGate
import Wave3Dogfood.JsonTape

/-!
# Axiom audit and receipt gate of the `JsonTape` dogfood kernel (`Wave3Dogfood.AuditJsonTape`)

Imports the standalone benchmark file `benchmarks/Wave3Dogfood/JsonTape.lean` unchanged and runs
`#verify_lean_native_axioms for` on the `@[csimp]` theorems registered for it in
`LeanNative.Proofs.dogfoodCsimpTheorems`, then `#verify_wave3_receipt` on its recorded
measurement. Built only by the opt-in `Wave3Dogfood` lake library.
-/

#verify_lean_native_axioms for Wave3Dogfood.JsonTape

#verify_wave3_receipt Wave3Dogfood.JsonTape
