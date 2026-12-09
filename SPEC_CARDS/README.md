# `lean-native` Specification Cards

Human Specification Cards document each top-level formal contract in `lean-native` so a human reviewer can audit guarantees, assumptions, and blind spots in minutes without reading tactic scripts.

Every card follows four review criteria:
1. **Simplicity**: Observable contracts stated in plain idiomatic Lean 4 over domain types, without implementation mirroring or ceremonial wrapper frameworks.
2. **No overlap**: Logical clause independence, mutually exclusive outcome branches, and honest modeling of disjoint vs. aliased heap state.
3. **Scoped completeness**: Completeness is always stated strictly relative to modeled operations, admitted inputs, and [`TRUSTED.md`](../TRUSTED.md) boundaries — never claimed automatically.
4. **Minimal human review time**: Every card pins its covered files, maps domain requirements to exact Lean declarations, exhibits a reachable positive trace, and partitions claims across four epistemic buckets: **Proved (`kernel-checked`)**, **Counterexample / mutant-refuted**, **Unchecked (caller obligations & TCB)**, and **Outside scope**.

## Index

| Spec Card | Contract Scope | Primary Modules |
| :--- | :--- | :--- |
| [`WAVE1_COMPILER_COVERAGE.md`](WAVE1_COMPILER_COVERAGE.md) | Wave 1 coverage contracts over `Heap`/`OmniEval`: tag-245 closures, post-`expandResetReuse` exclusive stores, heap-backed slices, `lcVoid` erasure and `EST` bind, each with positive witnesses and refuted mutants | `LeanNative/Semantics/Wave1Specs.lean` |
| [`WAVE2_SIMD_GPU.md`](WAVE2_SIMD_GPU.md) | Wave 2 lowering contracts: portable `Vec128`/`Vec256` lane operations against scalar `evalPrimOp` (lanewise ALU, masked shifts, extract/insert, shuffle, reduce, packing), data-parallel `map`/stencil kernels over `Heap`/`OmniEval` in every lane order, and barrier epochs, each with positive witnesses and refuted mutants | `LeanNative/Semantics/Wave2Specs.lean` |
| [`WAVE1B_LNIR0_OMNIEVAL.md`](WAVE1B_LNIR0_OMNIEVAL.md) | Clean-room `LNIR0` ANF IR, ~110-LOC `OmniEval` big-step omni-semantics, `ValTree` observational `RefinesOn` + zero-rollback `RefinesOn.guard_intro`, `lnir_wp`, 1-to-1 `LCNFIngest`, verified `LLVMLower`, and closed `RuntimeAbi` | `LeanNative/IR/{LNIR0,LCNFIngest}.lean`, `LeanNative/Semantics/{HeapAndPrim,OmniEval,Equiv}.lean`, `LeanNative/Backend/{RuntimeAbi,LLVMLower}.lean`, `LeanNative/Proofs/{WP,IngestAndLoweringProofs,AxiomAudit}.lean` |
| [`WAVE2B_PASSES_EQUIV_OPTIMIZE.md`](WAVE2B_PASSES_EQUIV_OPTIMIZE.md) | 4 verified default passes (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`), Two-Mode Equivalence (`CutpointSim` + Disposable Spec `Phi` `equiv_of_disposable_spec`), two-sided `aliasedReuseMutant`, `VeIR` leaf LLVM validator, `--backend=hybrid` graduation, and offline `lean-native optimize` loop | `LeanNative/Transform/*.lean`, `LeanNative/Proofs/Equivalence/*.lean`, `LeanNative/Proofs/Passes/*.lean`, `LeanNative/Backend/VeIRValidator.lean`, `LeanNative/Driver/Optimize.lean` |
