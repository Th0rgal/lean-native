<!-- active-globs: LeanNative/IR/**, LeanNative/Backend/** -->
# `lean-native` Live Roadmap & Non-Overlapping Contribution Targets

_Formally Verified Optimizing Compiler & Autonomous Optimization Research Platform_

> Program architecture & strategic workstreams (`G1`–`G9`, `M0`–`M5`): [`docs/ROADMAP_V4.md`](docs/ROADMAP_V4.md) · Historical v3 wave record: [`docs/ROADMAP_V3.md`](docs/ROADMAP_V3.md) · Compiler architecture: [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · Verification boundaries: [`docs/VERIFICATION.md`](docs/VERIFICATION.md) · Benchmark methodology: [`docs/BENCHMARKING.md`](docs/BENCHMARKING.md) · Agent & contributor guide: [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md) · Governance: [`docs/GOVERNANCE.md`](docs/GOVERNANCE.md).

This root `ROADMAP.md` is the **live dispatch & collision-avoidance board** read automatically by [`.github/workflows/triage.yml`](.github/workflows/triage.yml). It separates **what is actively in flight** (so contributors and autonomous agents do not collide with ongoing core/target waves) from **disjoint, self-contained targets that are ready to claim right now** (see [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md)).

---

## 1. Active Core & Target Tracks (`warn:active-overlap` — Coordinate Before Touching)

PRs touching the `active-globs` declared on line 1 (`LeanNative/IR/**`, `LeanNative/Backend/**`) are automatically labeled `warn:active-overlap` by `.github/workflows/triage.yml` and held from fast-track auto-merge.

Baseline on `main`: `15c3f5c5` (following Waves T0–T6 [#265](https://github.com/lfglabs-dev/lean-native/pull/265)–[#273](https://github.com/lfglabs-dev/lean-native/pull/273), Wave 0 [#274](https://github.com/lfglabs-dev/lean-native/pull/274), and Wave Next-1 `Lachesis` PTX weak-memory bridge [#275](https://github.com/lfglabs-dev/lean-native/pull/275)).

| Active Track | Workstream | Reserved Path Globs | Current Scope & Closure Gate |
| :--- | :---: | :--- | :--- |
| **Wave Next-2: AMDGPU + `.hsaco` ELF64 TV** | `G3` | `LeanNative/AMDGPU/**`, `LeanNative/Backend/LLVMAst/**`, `scripts/check_amdgpu_isa_sync.py` | `CallingConv.amdgpu_kernel`, `addrspace(1,3,4,5)`, `GPUOpen` RDNA2 (`gfx1036`) / CDNA3 (`gfx942`) ISA semantics, pure-kernel `.hsaco` ELF64 translation validation (`0` Clang TCB on covered kernels). |
| **Wave Next-3: Perceus `.mono <-> .impure` TV & 8-Byte `<lean/lean.h>` Shims** | `G1` | `LeanNative/Semantics/{MonoEval,PerceusCert}.lean`, `LeanNative/Proofs/Lowering/{Obj*,PerceusCertProofs}.lean`, `LeanNative/Proofs/Continuity/{ObjInterproc,RuntimeShimLLVMProofs}.lean` | Pure tree `MonoEval`, `PerceusCert` ownership/reuse validator, 8-byte `lean_object` header reconciliation, `SLICE_INSTANCES['heap']` promotion to `L3`. |
| **Wave Next-4: Closures (`pap`/`lean_apply`), `lean4lean` & Multi-ISA CFG TV** | `G1`, `G3` | `LeanNative/Semantics/{Wave4ClosureSpecs,MultiIsaReloc}.lean`, `LeanNative/Proofs/Continuity/{ClosureApplyProofs,MultiIsaCFGTV}.lean`, `verification/lean4lean-bridge/**` | First-class partial applications, `lean4lean` kernel/erasure bridge, symbolic relocation + multi-block conditional CFG ELF TV across `X86Machine`, `Arm64`, and `RV32`. |
| **Wave Next-5: Binary `SPIR-V`, Tensor Tiles & `@[gpu_kernel]` DSL** | `G3` | `LeanNative/SPIRV/**`, `LeanNative/GPU/**`, `verification/spirv-grammar/**`, `scripts/check_spirv_grammar_sync.py` | Khronos `SPIR-V` binary `.spv` codec & SIMT evaluator, exact-int Hopper/CDNA3 tile contracts, lowered-artifact cross-backend `@[gpu_kernel]` execution proofs. |
| **M1 Foundation: Registry, Observatory & Benchmark Lab** | `G4`, `G5`, `G9` | `registry/**`, `observatory/**`, `benchmarks/lab/**` | Versioned JSON schemas & validator, reproducible verification observatory, and `N >= 11` interleaved A/A + A/B benchmark laboratory. |

### Recently Integrated Milestones (`main` @ `15c3f5c5`)

- **Zero `bv_decide` & TCB Ratchet ([#265](https://github.com/lfglabs-dev/lean-native/pull/265), `2c4c713a`)**: Eliminated all 16 `bv_decide` axioms (`0 bv_decide` across the repository) and locked monotonic `TRUST_RATCHET` enforcement.
- **Call-Site ABI Extension Attributes ([#266](https://github.com/lfglabs-dev/lean-native/pull/266), `483cd319`)**: Preserves explicit `zeroext`/`signext` across `LLVMAst` pretty-printing, parsing, roundtrip, and lowering continuity.
- **Zero-`EmitC` Native Driver ([#267](https://github.com/lfglabs-dev/lean-native/pull/267), `d61b4f76`)**: Standalone `--backend=lnir` executable compilation without `EmitC` C codegen on covered cones.
- **Impure `LCNFEval -> EmitContinuity` Composition ([#268](https://github.com/lfglabs-dev/lean-native/pull/268), `fbaf0e1b`, superseding draft [#228](https://github.com/lfglabs-dev/lean-native/pull/228))**: Composes `LCNFEval` and `ingest_sound_final` directly with `EmitContinuity` (`lcnf_pipeline_emit_llvm_sim_fn`, `inc64_lcnf_emitted_end_to_end`, `del_lcnf_rejected_both`).
- **First-Order Kernel `Lean.Expr -> x86-64` Continuity ([#269](https://github.com/lfglabs-dev/lean-native/pull/269), `5dcfaa6d`)**: Proves pure-kernel `ExprDenote` agreement with ingested `LNIR0` and decoded `x86-64` bytes on `SipRound`.
- **`x86-64` & Official Sail `RV32IMAC` ELF Translation Validation ([#270](https://github.com/lfglabs-dev/lean-native/pull/270) `b4aa7df5`, [#272](https://github.com/lfglabs-dev/lean-native/pull/272) `ffe1a2c8`)**: Pure-kernel variable-length `x86-64` CFG/call-relocation validator and `LNIR0 -> RISC-V LLVM -> Sail RV32IMAC` ELF `FirstExit` bridge.
- **Interprocedural `ObjPipe` `ByteMem` & Parsed `<lean/lean.h>` Shims ([#273](https://github.com/lfglabs-dev/lean-native/pull/273), `0473b43b`)**: Proves `pipeline_lower_sim_fn_obj_calls_mem` and `sipRoundV1Boxed_emitted_llvm_bytemem_correct` over parsed core runtime shim LLVM IR.
- **Native `lfglabs-dev` CI Runners ([#274](https://github.com/lfglabs-dev/lean-native/pull/274), `d6a2a875`)**: Unblocked `Tier-0 Blocking` and `turbo-lean audit-spec` on `lfglabs-dev/lean-native`.
- **`Lachesis` PTX Weak-Memory Bridge ([#275](https://github.com/lfglabs-dev/lean-native/pull/275), `15c3f5c5`)**: Pins `builtin-pb/Lachesis` (`52a52d78`) and proves pure-kernel `Exchange.Safe`, `Realizable Exchange`, `SerialRealizable Exchange`, `¬DropBar.Safe`, and `drf_cta_serial_equivalence` (40 bridged theorems, `0 native_decide`).

---

## 2. Disjoint Open Targets (Ready for Independent Contributors & Autonomous Agents)

Each target below owns a **non-overlapping file footprint** outside in-flight wave reservations. Keep PRs single-target, under `+400` net non-doc LOC (`<= 12` non-doc files), and note that `[audit_spec.path_rules."LeanNative/Proofs/**"]` in [`turbo-lean.toml`](turbo-lean.toml) forbids new `inductive` types inside `LeanNative/Proofs/**` (place executable checkers/rewrites in `LeanNative/Transform/**`, `LeanNative/Analysis/**`, or `LeanNative/Certs/**`, and their soundness theorems in `LeanNative/Proofs/**`).

Machine-readable task definitions, semantic contracts, and prioritization metadata live in `registry/tasks/` (see [`docs/OPTIMIZATION_RESEARCH.md`](docs/OPTIMIZATION_RESEARCH.md)).

### Track A — Verified Optimizations, Checkers, Benchmarks & Observatory (`tier:mechanical-only`)

These targets sit outside `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml) (any companion `AxiomAudit.lean` registration lands as a minimal 1-file Track B follow-up or coordinated integration commit):

| Target ID | Workstream | Allowed Disjoint Footprint | Deliverable, Semantic Contract & Acceptance Gate |
| :--- | :---: | :--- | :--- |
| **`LN-G8-01`** | `G2`, `G8` | `LeanNative/Transform/{CongruenceDag,DagLand}.lean`, `LeanNative/Proofs/Passes/{CongruenceDagProofs,DagLandProofs}.lean`, `LeanNative/Tests/Wave4DagOptTests.lean` | Extend `DagLand.produce` / `CongruenceDag` with verified `i64` algebraic/bitwise rules (`sub_self`, `sub_zero`, `or_zero`, `or_idem`, `mul_one`, `shl_zero`/`lshr_zero`, or associative constant folding) preserving `landDagModule_refinesOn` (`0 sorry`, `0 bv_decide`), paired with a mutant refutation and `N >= 11` benchmark comparison via `benchmarks/lab/run_bench.py`. |
| **`LN-G8-02`** | `G2`, `G8` | `LeanNative/Backend/LLVMAst/PP.lean`, `LeanNative/Proofs/LLVMAst/PPFusionProofs.lean`, `LeanNative/Tests/PPFusionTests.lean` | Replace quadratic `String.append` concatenation in `LLVMAst.ppModule` with an accumulator-fused emitter proved definitionally/extensionally equal (`ppModuleFused_eq_ppModule`, preserving `ppModule_roundtrip` and zero `twins`), plus `N >= 11` multi-function module-printing throughput receipt (`>= 2x A/A`). |
| **`LN-G2-03`** | `G2` | `LeanNative/Transform/WordPeephole.lean`, `LeanNative/Proofs/Passes/WordPeepholeExtProofs.lean`, `LeanNative/Tests/WordPeepholeExtTests.lean` | Add proven two-step cancellation/reassociation peepholes (`(x + c1) - c1 -> x`, `(x + c1) + c2 -> x + (c1 + c2)`, `x ||| 0 -> x` across all `ScalarTy` widths) with `OmniEval` `RefinesOn` soundness and wrong-mask mutant refutation. |
| **`LN-G3-06`** | `G2`, `G3` | `LeanNative/Certs/F2Simd.lean`, `LeanNative/Proofs/Simd/F2SimdKernelProofs.lean`, `LeanNative/Tests/F2SimdKernelTests.lean` | Certify concrete 128/256-bit `F2Simd` byte-shuffle / carryless-multiply (`clmul`) kernels against scalar `evalPrimOp` reference (`0 bv_decide`) with permuted-lane mutant refutation. |
| **`LN-G4-07`** | `G4` | `benchmarks/workloads/AllocRcBench.lean`, `benchmarks/lab/**` | Add allocation-heavy & Perceus reference-counting stress workloads (tree rebuild vs. in-place reset/reuse, shared-alias fanout, closure map/fold) with `N >= 11` interleaved stock-vs-`lean-native` receipts. |
| **`LN-G6-08`** | `G6` | `site/**` | Static, zero-database HTML/SVG dashboard generator (`python3 site/build_site.py --self-test`) consuming `observatory/evidence/verification_observatory.json`, `benchmarks/lab/results/*.json`, and `registry/**` with explicit revision/environment provenance and visible unverified/unmeasured states. |

### Track B — TCB, Composition & Audit Boundary Hardening (`tier:spec-or-tcb-delta`, requires `## Spec Brief`)

These targets touch `[verify] protected_paths` intentionally and require a concise `## Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`) plus three-model governance review ([`docs/GOVERNANCE.md`](docs/GOVERNANCE.md)):

| Target ID | Workstream | Allowed Disjoint Footprint | Deliverable & Verification Gate |
| :--- | :---: | :--- | :--- |
| **`LN-G1-04`** | `G1` | `LeanNative/Driver/{Main,BuildExe}.lean`, `LeanNative/Proofs/Ingest/IngestCert.lean`, `LeanNative/Tests/IngestCliGateTests.lean` | Enforce `IngestCert.validateDecl` fail-closed during `--backend=lnir` and `--backend=hybrid` native cone selection (closing issue/draft [#171](https://github.com/lfglabs-dev/lean-native/pull/171)) with positive and corrupted-ingest negative CLI tests. |
| **`LN-G1-05`** | `G1`, `G4` | `lakefile.lean`, `benchmarks/Wave3Dogfood/*.lean`, `LeanNative/Proofs/AxiomAudit.lean` | Expose `Wave3Dogfood` `@[csimp]` replacement theorems (`xxh64Slice_csimp`, `scanJsonQuote_csimp`, `indexJsonObject_csimp`, `sdfRoundedRect16_csimp`) to `#verify_lean_native_axioms` without bloating the default `LeanNative` binary. |

---

## 3. Historical Delivered Targets (v3)

[LN-A1 (#17)](https://github.com/lfglabs-dev/lean-native/pull/17), [LN-A2 (#21)](https://github.com/lfglabs-dev/lean-native/pull/21), [LN-A3 (#20)](https://github.com/lfglabs-dev/lean-native/pull/20), [LN-A4 (#16)](https://github.com/lfglabs-dev/lean-native/pull/16), [LN-B2 (#18)](https://github.com/lfglabs-dev/lean-native/pull/18), LN-A5 ([#43](https://github.com/lfglabs-dev/lean-native/pull/43) dogfood `@[csimp]` kernels, [#46](https://github.com/lfglabs-dev/lean-native/pull/46) differential vectors, [#50](https://github.com/lfglabs-dev/lean-native/pull/50) sub-cone landing), LN-B1 ([#47](https://github.com/lfglabs-dev/lean-native/pull/47) `auditCone`), runtime bitcode inlining ([#51](https://github.com/lfglabs-dev/lean-native/pull/51)), Wave 3 Spec Card ([#53](https://github.com/lfglabs-dev/lean-native/pull/53)), and Continuity/Zero-TCB Waves T0–T6 & Next-1 ([#261](https://github.com/lfglabs-dev/lean-native/pull/261)–[#275](https://github.com/lfglabs-dev/lean-native/pull/275)).

## 4. 7-Day Expiring Claims Protocol (No Permanent Locks)

1. **One target per claim**: Open a draft PR (or comment on the tracking issue) naming **one** Target ID from Section 2 and linking your branch.
2. **Automatic 7-day expiry**: Claims expire automatically **7 calendar days** (`UTC`) after the last pushed commit with green or progressing CI so targets never stay permanently locked.
3. **Keep `tier:mechanical-only` PRs pure**: Do not edit `[verify] protected_paths` (`TRUSTED.md`, `AxiomAudit.lean`, `Spec.lean`, `LeanNative/Semantics/**`, `scripts/**`, `.github/**`) inside a Track A PR; open a separate minimal Track B PR with a `## Spec Brief` if a boundary change is needed.

| Target ID | Claimant | Claimed (UTC) | Expires (UTC, +7d) | PR / Branch |
| :--- | :--- | :--- | :--- | :--- |
| *(none active)* | — | — | — | Open a PR to claim a disjoint target in Section 2 |
