# Spec Card: LCNF → LNIR Lowering & Backend Interoperability

### Spec Card: `LeanNative.Proofs.lowerRealLCNFDecl_sound` & `LeanNative.Driver.planBackendDispatch` (`LeanNative/IR/RealLCNFBridge.lean`, `LeanNative/Proofs/RealLCNFBridgeProofs.lean`, `LeanNative/Proofs/LowerCalls.lean`, `LeanNative/Proofs/LowerRec.lean`, `LeanNative/SpecLocked.lean`, `LeanNative/Driver/BackendMode.lean`)

- **Intent & violation harm (1 sentence):** Any Lean 4 LCNF declaration admitted by the verified lowering subset evaluates to the same observable return value and heap state in LNIR as under `RealLCNFSemantics`, while unsupported declarations fail closed under `--backend=lnir` or route explicitly to stock Lake/LLVM under `--backend=hybrid` without inflating `proved_decls` or `fully_proved_closure`; breaking this causes silent miscompilation or dishonest verification accounting.

- **Requirement mapping:**
  - `R1 (Forward simulation of lowered LCNF code & declarations)` -> `LeanNative.Proofs.lowerRealLCNFCode_sound` (`LeanNative/Proofs/RealLCNFBridgeProofs.lean:484`), `LeanNative.Proofs.lowerRealLCNFDecl_sound` (`LeanNative/Proofs/RealLCNFBridgeProofs.lean:526`), `LeanNative.Proofs.lowerRealLCNFDecl_sound_rt` (`LeanNative/Proofs/RealLCNFBridgeProofs.lean:563`), `LeanNative.Proofs.lowerRealLCNFDecl_soundF` (`LeanNative/Proofs/LowerCalls.lean`), `LeanNative.Proofs.lowerRealLCNFDecl_soundR_base` (`LeanNative/Proofs/LowerRec.lean`).
  - `R2 (Frozen H1 specification lock)` -> in-kernel `Expr`-hash gate in `LeanNative/SpecLocked.lean` (hash-pinned on `lowerRealLCNFDecl_sound` at every `lake build`) and SHA-256 pinned in `scripts/lcnf_coverage.py`.
  - `R3 (Fail-closed lnir mode & honest lake-llvm / hybrid receipt partition)` -> `LeanNative.Driver.planBackendDispatch` (`LeanNative/Driver/BackendMode.lean`), `LeanNative.Driver.lnir_mode_zero_fallback`, `LeanNative.Driver.lakeLlvm_mode_never_fully_proved`, `LeanNative.Driver.hybrid_mode_partition_counts`.
  - `R4 (Disjoint hybrid native/stock classification)` -> `LeanNative.Driver.HybridFallback.classifyHybridDecl` (`LeanNative/Driver/HybridFallback.lean:123`) & `LeanNative.Proofs.H3.HybridFallbackBridge`.

- **Reachable positive trace:**
  - Lowering: `LeanNative/Proofs/LowerRefines.lean` (15 executable `#guard` pins over the real lowering, elaborated on every build) and `LeanNative/Tests/RealLCNFCallTests.lean` / `LeanNative/Tests/RealLCNFRecTests.lean` evaluate concrete LCNF declarations and verify exact agreement with the lowered LNIR code.
  - Backend dispatch: `LeanNative.Tests.BackendModeTests` (`LeanNative/Tests/BackendModeTests.lean`) exercises `sampleHybridMod` (`[inc_u64, call_ext]`) across all 3 modes: `.lnir` fails closed, `.lakeLlvm` routes both to `fallback_decls` with `fully_proved_closure = false`, and `.hybrid` compiles `inc_u64` natively while routing `call_ext` to `fallback_decls`.

- **Epistemic boundary:**
  - **Proved (`kernel-checked`):**
    - Forward semantic refinement from `RealLCNFSemantics` (`evalRealLCNFDecl` / `evalRealLCNFCode` / `evalRealLCNFDeclF` / `evalRealLCNFDeclR`) to `LeanNative.Semantics.evalCode` / `evalCodeF` / `evalCodeR` for the proved LCNF subset (`lowerRealLCNFDecl_sound`, `lowerRealLCNFDecl_sound_rt`, `lowerRealLCNFDecl_soundF`, `lowerRealLCNFDecl_soundR_base`), with `0 sorryAx`, `0 native_decide`, `0 trustCompiler` verified by `#verify_lean_native_axioms`.
    - Exact backend-mode partition laws (`lnir_mode_zero_fallback`, `lakeLlvm_mode_never_fully_proved`, `hybrid_mode_partition_counts`) and disjoint `HybridClass` classification.
  - **Counterexample / mutant-refuted:**
    - H1 lowering mutant pins (`LeanNative/Proofs/LowerRefines.lean`, 15 `#guard` pins enforced by `scripts/lcnf_coverage.py --check`) and call/recursion semantic guards (`LeanNative/Tests/RealLCNFCallTests.lean`, `LeanNative/Tests/RealLCNFRecTests.lean`).
    - CLI & trust-boundary negatives verified by `LeanNative/Tests/BackendModeTests.lean`, `scripts/test_p0_trust_boundary.py`, and `scripts/test_scalar_frontend.py`.
    - Tier C1/C2/C4 differential fuzzing + ASan/UBSan/TSan runtime checks (`scripts/run_conformance_suite.py`, `scripts/run_heapobj_abi_sanitizers.py`).
  - **Unchecked (caller obligations & TCB):**
    - Lean 4's elaborator and compiler front-end producing `Lean.Compiler.LCNF.Decl` from `.lean` source (`Lean.Elab.runFrontend`).
    - Correspondence between `RealLCNFSemantics` (Lean-internal operational model of LCNF) and Lean 4's stock C emitter (`Lean.Compiler.LCNF.emitC`) outside differential tests.
    - External C/LLVM toolchain (`clang`, `opt`, `objcopy`, `nm`, `libleanshared`) and `runtime/lean_native_rt.c` (validated via `scripts/h3_runtime_sig_check.py` and sanitizer suites, not proved in Lean).
  - **Outside scope:**
    - Declarations classified as `lowered_unproved` (explicitly tracked separately from `proved` by `scripts/lcnf_coverage.py --check`) or `stock_linked` / `fallback_decls`.
    - OS kernel scheduling, memory allocator internals, and multi-threaded weak-memory hardware behavior outside the modeled heap/RC operational semantics.
