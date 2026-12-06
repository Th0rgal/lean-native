# Contributing to `lean-native`

Every change to `lean-native` must preserve the kernel-verified boundary: **zero `sorryAx`**, **zero `native_decide`**, **zero `Lean.trustCompiler`**, and **zero shadow/stub semantics**.

## Proof & Contract Hygiene

1. **Plain idiomatic Lean 4**: Write specifications directly as ordinary `def`, `structure`, `inductive`, and `theorem` declarations over domain types. Do not introduce ceremonial wrapper frameworks or `autoImplicit` bindings (`lakefile.lean` sets `autoImplicit := false`).
2. **In-kernel axiom audit**: Register every new top-level soundness or refinement theorem in [`LeanNative/Proofs/AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) and update its exact `#guard auditedTheoremNames.length == ...` check. `#verify_lean_native_axioms` verifies that every audited theorem uses only `{propext, Quot.sound, Classical.choice}` and contains zero forbidden axioms.
3. **Anti-shadowing gate**: Never declare `inductive` types or shadow namespaces (`ConLeche`, `TurboLean`, `LCNF`, `LeanMLIR`, `LNSym`) inside `LeanNative/Proofs/**`, and never copy or call `LeanNative.Semantics.eval*` from target evaluators. Verify locally with:
   ```bash
   lake env lean --run scripts/check_shadow_semantics.lean
   ```
4. **Update Spec Cards**: Any PR changing a top-level contract, lowering boundary, or certificate checker must update or add a Human Spec Card under [`SPEC_CARDS/`](SPEC_CARDS/README.md) documenting the exact `Proved`, `Mutant-refuted`, `Unchecked / TCB`, and `Outside scope` boundaries.

## How to Add an LCNF → LNIR Coverage Rule

1. **Implement the lowering rule** in `LeanNative/IR/RealLCNFBridge.lean` (or the appropriate `LeanNative/IR/BridgeHelpers/*` / `LeanNative/Runtime/*` module), keeping unsupported cases **fail-closed** (`Except.error`).
2. **Prove semantic refinement** in `LeanNative/Proofs/RealLCNFBridge/` or `LeanNative/Proofs/H3/` connecting `evalRealLCNFCode` / `evalRealLCNFDecl` to `LeanNative.Semantics.evalCode`, with:
   - a reachable non-vacuous positive witness theorem, and
   - at least one two-sided negative/mutant theorem showing a concrete broken variant is rejected or falsified.
3. **Register theorems** in `LeanNative/Proofs/AxiomAudit.lean`.
4. **Add deterministic tests** under `LeanNative/Tests/` and import the test module in `LeanNativeTests.lean`.
5. **Update the coverage ratchet** (`scripts/lcnf_coverage.py` + `scripts/lcnf_coverage_results.json` + `benchmarks/h1_coverage_ratchet.json`) and verify:
   ```bash
   python3 scripts/lcnf_coverage.py --check
   ```
   Remember: a rule counts toward `proved` only once its refinement theorem is kernel-checked and registered in `AxiomAudit.lean`; lowered rules without an end-to-end proof remain honestly classified as `lowered_unproved`.

## How to Add a Certified Rewrite Plugin

### Tier 1: Generic `CodeRewriteCert` Rule

1. Add a constructor to `CodeRule` and a pure deterministic rewriter (`LNIRCode → Option LNIRCode`) in [`LeanNative/Transform/CodeRewriteCert.lean`](LeanNative/Transform/CodeRewriteCert.lean).
2. Prove full semantic preservation (`evalCode ... c' = evalCode ... c` or `HeapRcEquiv`-preserving refinement) in [`LeanNative/Proofs/H3/CodeRewriteCertSoundness.lean`](LeanNative/Proofs/H3/CodeRewriteCertSoundness.lean), wrap it as a `VerifiedCodeRule`, and register it in `verifiedCodeRules`.
3. Add both a non-vacuous positive witness theorem and negative mutant tests (e.g., invalid path, OOB rule index, unsafe alias/side-effect mutation) proving the checker rejects unsound proposals.
4. Register the new soundness theorem in `LeanNative/Proofs/AxiomAudit.lean`.

### Tier 2: Per-Function Equivalence Plugin

1. Implement your external proposer/plugin under `plugins/` or `sdk/accelerator-template/` communicating over the segregated plugin interface (`LeanNative/Transform/Plugins.lean`).
2. Emit either a replayable `CodeRewriteCert`/`RewriteCert` or a per-function equivalence proof/SymbolicTV witness checked under Law 1 (`LeanNative/Proofs/SymbolicTV.lean`, `LeanNative/Proofs/CertChecker.lean`).
3. Verify adversarial rejection:
   ```bash
   ./.lake/build/bin/lean-native-core plugins --canonical-benchmark --test-adversarial --json
   ```

## Local Verification Checklist Before Opening a PR

```bash
# Memory-bounded build (keep concurrency bounded by available RAM)
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake build LeanNativeTests ShadowFixtures

# Core CLI & BackendMode self-tests
./.lake/build/bin/lean-native-core self-test
./.lake/build/bin/lean-native-core backend-plan --canonical-benchmark --backend=hybrid

# Anti-shadowing, coverage ratchet, and formal bridge sync checks
lake env lean --run scripts/check_shadow_semantics.lean
python3 scripts/lcnf_coverage.py --check
python3 scripts/check_lean_mlir_bridge_sync.py
python3 scripts/check_lnsym_bridge_sync.py
python3 scripts/check_sail_riscv_bridge_sync.py
python3 scripts/emitter_mutants.py --unit-tests
```
