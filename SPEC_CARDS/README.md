# `lean-native` Specification Cards

Human Specification Cards document each top-level formal contract in `lean-native` so reviewers can audit guarantees, assumptions, and blind spots without reading tactic scripts.

Every card follows four review criteria:
1. **Simplicity**: Observable contracts stated in plain idiomatic Lean 4 over domain types, without implementation mirroring or wrapper boilerplate.
2. **No overlap**: Logical clause independence, mutually exclusive outcome branches, and honest modeling of disjoint vs. shared state.
3. **Scoped completeness**: Completeness is always stated strictly relative to modeled operations, admitted inputs, and explicit TCB boundaries — never claimed automatically.
4. **Minimal human review time**: Every card pins its covered files, maps domain requirements to exact Lean declarations, exhibits a reachable positive trace, and partitions claims across four epistemic buckets: **Proved (`kernel-checked`)**, **Counterexample / mutant-refuted**, **Unchecked (caller obligations & TCB)**, and **Outside scope**.

## Index

| Spec Card | Contract Scope | Primary Proof Modules |
| :--- | :--- | :--- |
| [`LCNF_TO_LNIR.md`](LCNF_TO_LNIR.md) | Real LCNF → LNIR lowering soundness (`lowerRealLCNFDecl_sound`, `lowerRealLCNFDecl_soundF`, `lowerRealLCNFDecl_soundR_base`), H1 locked spec, and `--backend=lnir\|lake-llvm\|hybrid` dispatch invariants | `LeanNative/Proofs/RealLCNFBridgeProofs.lean`, `LeanNative/Proofs/LowerCalls.lean`, `LeanNative/Proofs/LowerRec.lean`, `LeanNative/SpecLocked.lean`, `LeanNative/Driver/BackendMode.lean` |
| [`CERTIFIED_OPT_PLUGINS.md`](CERTIFIED_OPT_PLUGINS.md) | Two-tier proof-carrying optimization plugin architecture (Tier 1 `CodeRewriteCert` / `RewriteCert` replay + Tier 2 per-function equivalence & SymbolicTV gate) | `LeanNative/Proofs/H3/CodeRewriteCertSoundness.lean`, `LeanNative/Proofs/RewriteCert.lean`, `LeanNative/Proofs/SymbolicTV.lean` |
