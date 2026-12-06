# Spec Card: Two-Tier Proof-Carrying Optimization Plugins

### Spec Card: `LeanNative.Proofs.H3.CodeRewriteCertSoundness` & `LeanNative.Proofs.RewriteCert` (`Th0rgal/lean-native@0141b309fe15`, `LeanNative/Transform/CodeRewriteCert.lean`, `LeanNative/Proofs/H3/CodeRewriteCertSoundness.lean`, `LeanNative/Proofs/RewriteCert.lean`, `LeanNative/Proofs/SymbolicTV.lean`, `LeanNative/Transform/Plugins.lean`)

- **Intent & violation harm (1 sentence):** Untrusted optimization proposers and external plugins can only alter compiled LNIR code when their output is either deterministically reproduced by replaying kernel-proved rewrite rules (`CodeRewriteCert` / `RewriteCert`) or accepted by the Law 1 Symbolic Translation Validation and cost gate; breaking this allows an adversarial or buggy optimizer plugin to silently alter program semantics.

- **Requirement mapping:**
  - `R1 (Tier 1 per-rule semantic preservation)` -> `incMerge_sound` (`LeanNative/Proofs/H3/CodeRewriteCertSoundness.lean:355`), `immElide_sound` (`:775`), `ctorProjFwd_sound` (`:1812`), and `LeanNative.Proofs.H3.RcPairCancelSoundness`.
  - `R2 (Tier 1 path-addressed certificate replay & fail-closed proposal check)` -> `applyAtPath_sound` (`:1910`), `replayCodeCert_sound` (`:1971`), `checkCodeProposal_sound` (`:2026`), `codeRewriteCertPassWith_sound` (`:2038`), `runCodeRewriteCertCatalog_sound` (`:2054`), and expression-level `replayCert_sound` / `applyRewriteCertCode_sound` (`LeanNative/Proofs/RewriteCert.lean:61,121`).
  - `R3 (Tier 2 per-function SymbolicTV & segregated plugin gate)` -> `LeanNative/Proofs/SymbolicTVSoundness.lean`, `LeanNative/Proofs/SymbolicTVCodeSoundness.lean`, `LeanNative/Proofs/SymbolicTVRefinesSoundness.lean`, `LeanNative/Proofs/CertChecker.lean`, and `LeanNative/Transform/Plugins.lean`.

- **Reachable positive trace:**
  - Tier 1 witnesses: `incMerge_nonvacuous_witness` (`:2072`), `immElide_nonvacuous_witness` (`:2080`), and `ctorProjFwd_nonvacuous_witness` (`:2095`) exhibit concrete `LNIRCode` programs strictly transformed by each rule and accepted by `checkCodeProposal`.
  - Tier 2 witness: `lean-native-core plugins --canonical-benchmark --test-adversarial --json` accepts semantics-preserving plugin transforms and rejects adversarial semantics-breaking plugins.

- **Epistemic boundary:**
  - **Proved (`kernel-checked`):**
    - Any `proposed` program accepted by `checkCodeProposal verifiedCodeRules src proposed cert` or `runCodeRewriteCertCatalog` preserves `LNIRCode` operational semantics (`evalCode`) relative to `src`; rejected proposals return `src` unchanged.
    - Expression rewrite certificates (`replayCert_sound`) and bounded SymbolicTV passes preserve scalar/code evaluation semantics over admitted LNIR forms, audited with `0 sorryAx` / `0 native_decide` / `0 trustCompiler` in `AxiomAudit.lean`.
  - **Counterexample / mutant-refuted:**
    - Five in-kernel negative mutant theorems (`LeanNative/Proofs/H3/CodeRewriteCertSoundness.lean:2110-2170`):
      - `m1_oob_rule_and_bad_path_rejected` (out-of-bounds rule index and invalid AST path),
      - `m2_incMerge_diff_var_rejected` (merging `incRef` on distinct variables),
      - `m3_ctorProjFwd_oob_and_oset_rejected` (out-of-bounds constructor projection or mutating `oset` invalidation),
      - `m4_immElide_boxScalar_u64_and_call_rejected` (eliding RC on heap-boxed `UInt64` or call results),
      - `m5_tampered_target_proposal_rejected` (valid certificate paired with a tampered target AST).
    - Adversarial plugin injection suite (`--test-adversarial` in `LeanNative/Transform/Plugins.lean`) and `LeanNative/Tests/H3CodeRewriteCertTests.lean`.
  - **Unchecked (caller obligations & TCB):**
    - External proposer search heuristics, JSON/JSONL stdio transport framing for external plugins, and empirical hardware timing measurements used to rank accepted cost-improving candidates.
    - Downstream LLVM/clang backend codegen after LNIR optimization (separately validated by `lean-mlir-bridge`, `run_llvm_lli_diff.py`, `run_alive2_tv.py`, and `emitter_mutants.py`).
  - **Outside scope:**
    - Optimality or convergence guarantees for untrusted proposers/superoptimizers (a proposer that times out or emits invalid certificates simply produces no rewrite).
    - Cross-module interprocedural whole-program rewrites outside the submitted `LNIRCode` / `LNIRDecl` unit.
