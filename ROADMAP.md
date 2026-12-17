<!-- active-globs: LeanNative/IR/**, LeanNative/Backend/** -->
# `lean-native` Live Roadmap & Non-Overlapping Contribution Targets

_Formally Verified Optimizing Compiler & Autonomous Optimization Research Platform_

> Program architecture & strategic workstreams (`G1`–`G10`, `M0`–`M5`): [`docs/ROADMAP_V4.md`](docs/ROADMAP_V4.md) · Historical v3 wave record: [`docs/ROADMAP_V3.md`](docs/ROADMAP_V3.md) · Compiler architecture: [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · Verification boundaries: [`docs/VERIFICATION.md`](docs/VERIFICATION.md) · Benchmark methodology: [`docs/BENCHMARKING.md`](docs/BENCHMARKING.md) · Agent & contributor guide: [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md) · Governance: [`docs/GOVERNANCE.md`](docs/GOVERNANCE.md).

This root `ROADMAP.md` is the **live dispatch & collision-avoidance board** read automatically by [`.github/workflows/triage.yml`](.github/workflows/triage.yml). It separates **what is actively in flight** (so contributors and autonomous agents do not collide with ongoing core/target waves) from **disjoint, self-contained targets that are ready to claim right now** (see [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md)).

---

## 1. Active Core & Target Tracks (Coordinate Before Touching)

PRs touching the `active-globs` declared on line 1 (`LeanNative/IR/**`, `LeanNative/Backend/**`) are automatically labeled `warn:active-overlap` by `.github/workflows/triage.yml` and held from fast-track auto-merge. Additional active reservations below are enforced across `registry/tasks/` by `python3 registry/validate_registry.py` (`ACTIVE_RESERVED_GLOBS`) and by pre-merge governance review.

Baseline on `main`: `44d5b590` (following Waves T0–T6 [#265](https://github.com/lfglabs-dev/lean-native/pull/265)–[#273](https://github.com/lfglabs-dev/lean-native/pull/273), Wave 0 [#274](https://github.com/lfglabs-dev/lean-native/pull/274), Wave Next-1 `Lachesis` PTX weak-memory bridge [#275](https://github.com/lfglabs-dev/lean-native/pull/275), and `v4` program roadmap [#276](https://github.com/lfglabs-dev/lean-native/pull/276)).

| Active Track | Workstream | Reserved Path Globs | Current Scope & Closure Gate |
| :--- | :---: | :--- | :--- |
| **Wave Next-2: AMDGPU + `.hsaco` ELF64 TV** | `G3` | `LeanNative/AMDGPU/**`, `LeanNative/Backend/LLVMAst/**`, `scripts/check_amdgpu_isa_sync.py` | `CallingConv.amdgpu_kernel`, `addrspace(1,3,4,5)`, `GPUOpen` RDNA2 (`gfx1036`) / CDNA3 (`gfx942`) ISA semantics, pure-kernel `.hsaco` ELF64 translation validation (`0` Clang TCB on covered kernels). |
| **Wave Next-3: Perceus `.mono <-> .impure` TV & 8-Byte `<lean/lean.h>` Shims** | `G1` | `LeanNative/Semantics/{MonoEval,PerceusCert}.lean`, `LeanNative/Proofs/Lowering/{Obj*,PerceusCertProofs}.lean`, `LeanNative/Proofs/Continuity/{ObjInterproc,RuntimeShimLLVMProofs}.lean` | Pure tree `MonoEval`, `PerceusCert` ownership/reuse validator, 8-byte `lean_object` header reconciliation, `SLICE_INSTANCES['heap']` promotion to `L3`. |
| **Wave Next-4: Closures (`pap`/`lean_apply`), `lean4lean` & Multi-ISA CFG TV** | `G1`, `G3` | `LeanNative/Semantics/{Wave4ClosureSpecs,MultiIsaReloc}.lean`, `LeanNative/Proofs/Continuity/{ClosureApplyProofs,MultiIsaCFGTV}.lean`, `verification/lean4lean-bridge/**` | First-class partial applications, `lean4lean` kernel/erasure bridge, symbolic relocation + multi-block conditional CFG ELF TV across `X86Machine`, `Arm64`, and `RV32`. |
| **Wave Next-5: Binary `SPIR-V`, Tensor Tiles & `@[gpu_kernel]` DSL** | `G3` | `LeanNative/SPIRV/**`, `LeanNative/GPU/**`, `verification/spirv-grammar/**`, `scripts/check_spirv_grammar_sync.py` | Khronos `SPIR-V` binary `.spv` codec & SIMT evaluator, exact-int Hopper/CDNA3 tile contracts, lowered-artifact cross-backend `@[gpu_kernel]` execution proofs. |
| **M1 Foundation: Observatory & Benchmark Lab** | `G4`, `G5` | `observatory/**`, `benchmarks/lab/**` | Reproducible verification observatory (`observatory/collect_observatory.py`) and `N >= 11` interleaved A/A + A/B benchmark laboratory (`benchmarks/lab/run_bench.py`) consuming `registry/schemas/*.schema.json`. |
| **`G10` Verified Semantic Dataflow & Schedule Synthesis (proposed)** | `G10` | `LeanNative/Dataflow/**`, `LeanNative/Proofs/Dataflow/**`, `LeanNative/Tests/Dataflow*` | Pure Semantic Dataflow IR extraction from unannotated pure kernels, untrusted `Schedule` + `HardwareProfile` checked by kernel-proved `checkScheduleLegal` under `MonoidLaw`/`AssocLaw`/`HomomorphismLaw`, fail-closed sequential `LNIR0` fallback, compiler-owned chunk partitioning, bounded `pthread` pool in `runtime/lean_native_rt.c`, multi-target lowering (`LNIR0`, SIMD, multicore, `@[gpu_kernel]`); `LNIR0.Code` fixed at 13 constructors. See [`ADR-0004`](docs/DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md) and `TASK-G10-001`..`TASK-G10-005`. |

### Recently Integrated Milestones (`main` @ `b0d32bc8`)

- **Merged after `b0d32bc8` (Waves Next-2..5 + M1)**:
  - **AMDGPU + `.hsaco` ELF64 TV ([#278](https://github.com/lfglabs-dev/lean-native/pull/278), `44d5b590`)**: `gfx1036` RDNA2 and `gfx942` CDNA3 GPUOpen ISA semantics and pure-kernel `.hsaco` ELF64 translation validation (`TASK-G10-005` reuses this anchor).
  - **Perceus `.mono <-> .impure` + 8-Byte `<lean/lean.h>` Shims ([#280](https://github.com/lfglabs-dev/lean-native/pull/280), `bcaa0087`)**: `MonoEval` + `PerceusCert` ownership/reuse validator, 8-byte `lean_object` header reconciliation, `SLICE_INSTANCES['heap'] = 'L3'`.
  - **Closures, `lean4lean` & Multi-ISA CFG TV ([#279](https://github.com/lfglabs-dev/lean-native/pull/279), `dac8937e`)**: `pap`/`lean_apply` proofs, `lean4lean` bridge, symbolic relocation + conditional CFG ELF TV across `X86Machine`/`Arm64`/`RV32`.
  - **Binary `SPIR-V`, Tensor Tiles & `@[gpu_kernel]` DSL ([#283](https://github.com/lfglabs-dev/lean-native/pull/283), `efa609bd`)**: Khronos `.spv` codec/SIMT evaluator, exact-int tile contracts, lowered-artifact cross-backend `@[gpu_kernel]` execution proofs.
  - **Observatory ([#281](https://github.com/lfglabs-dev/lean-native/pull/281), `8a2c03d0`), Benchmark Lab ([#282](https://github.com/lfglabs-dev/lean-native/pull/282), `ef79c7bf`), Static Dashboard ([#285](https://github.com/lfglabs-dev/lean-native/pull/285), `dd402024`)**: `observatory/collect_observatory.py`, `benchmarks/lab/run_bench.py`, and `site/build_site.py` merged and passing `--self-test` on `main`.
- **Zero `bv_decide` & TCB Ratchet ([#265](https://github.com/lfglabs-dev/lean-native/pull/265), `2c4c713a`)**: Eliminated all 16 `bv_decide` axioms (`0 bv_decide` across the repository) and locked monotonic `TRUST_RATCHET` enforcement.
- **Call-Site ABI Extension Attributes ([#266](https://github.com/lfglabs-dev/lean-native/pull/266), `483cd319`)**: Preserves explicit `zeroext`/`signext` across `LLVMAst` pretty-printing, parsing, roundtrip, and lowering continuity.
- **Zero-`EmitC` Native Driver ([#267](https://github.com/lfglabs-dev/lean-native/pull/267), `d61b4f76`)**: Standalone `--backend=lnir` executable compilation without `EmitC` C codegen on covered cones.
- **Impure `LCNFEval -> EmitContinuity` Composition ([#268](https://github.com/lfglabs-dev/lean-native/pull/268), `fbaf0e1b`, superseding draft [#228](https://github.com/lfglabs-dev/lean-native/pull/228))**: Composes `LCNFEval` and `ingest_sound_final` directly with `EmitContinuity` (`lcnf_pipeline_emit_llvm_sim_fn`, `inc64_lcnf_emitted_end_to_end`, `del_lcnf_rejected_both`).
- **First-Order Kernel `Lean.Expr -> x86-64` Continuity ([#269](https://github.com/lfglabs-dev/lean-native/pull/269), `5dcfaa6d`)**: Proves pure-kernel `ExprDenote` agreement with ingested `LNIR0` and decoded `x86-64` bytes on `SipRound`.
- **`x86-64` & Official Sail `RV32IMAC` ELF Translation Validation ([#270](https://github.com/lfglabs-dev/lean-native/pull/270) `b4aa7df5`, [#272](https://github.com/lfglabs-dev/lean-native/pull/272) `ffe1a2c8`)**: Pure-kernel variable-length `x86-64` CFG/call-relocation validator and `LNIR0 -> RISC-V LLVM -> Sail RV32IMAC` ELF `FirstExit` bridge.
- **Interprocedural `ObjPipe` `ByteMem` & Parsed `<lean/lean.h>` Core Shims ([#273](https://github.com/lfglabs-dev/lean-native/pull/273), `0473b43b`)**: Proves `pipeline_lower_sim_fn_obj_calls_mem`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct` (conditional on `ObjShims oracle`, `SLICE_INSTANCES['heap'] = 'L2'` until Wave Next-3 discharges `ObjShims` directly over `parseModule coreRuntimeShimsLL`), and parsed core runtime shim lemmas (`RuntimeShimLLVMProofs`).
- **Native `lfglabs-dev` CI Runners ([#274](https://github.com/lfglabs-dev/lean-native/pull/274), `d6a2a875`)**: Unblocked `Tier-0 Blocking` and `turbo-lean audit-spec` on `lfglabs-dev/lean-native`.
- **`Lachesis` PTX Weak-Memory Bridge ([#275](https://github.com/lfglabs-dev/lean-native/pull/275), `15c3f5c5`)**: Pins `builtin-pb/Lachesis` (`52a52d78`) in standalone `verification/lachesis-bridge/` (`v4.35.0`) and proves pure-kernel `Exchange.Safe`, `Realizable Exchange`, `SerialRealizable Exchange`, `¬DropBar.Safe` on the 2-lane 1-CTA barrier-exchange litmus kernel plus `drf_cta_serial_equivalence` (40 bridged theorems, `0 native_decide`).

---

## 2. Disjoint Open Targets (Ready for Independent Contributors & Autonomous Agents)

Each target below owns a **non-overlapping file footprint** outside in-flight wave reservations. Keep PRs single-target, under `+400` net non-doc LOC (`<= 12` non-doc files), and note that `[audit_spec.path_rules."LeanNative/Proofs/**"]` in [`turbo-lean.toml`](turbo-lean.toml) forbids new `inductive` types inside `LeanNative/Proofs/**` (place executable checkers/rewrites in `LeanNative/Transform/**`, `LeanNative/Analysis/**`, or `LeanNative/Certs/**`, and their soundness theorems in `LeanNative/Proofs/**`).

Machine-readable task definitions, semantic contracts, and prioritization metadata live in `registry/tasks/` (see [`docs/OPTIMIZATION_RESEARCH.md`](docs/OPTIMIZATION_RESEARCH.md)).

### Track A: Disjoint Optimizations, Checkers, Benchmarks & Dashboard (Outside `[verify] protected_paths`)

These targets sit outside all 16 `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml) (note: PRs that add or change Lean `def`/`theorem` signatures still receive a `needs:spec-brief` check from `triage.yml`, so include a concise `### Spec Brief` whenever adding declarations, verify `#print axioms` locally on every new theorem, and register new theorems in `AxiomAudit.lean` via a minimal Track B follow-up or coordinated integration commit):

| Target ID | Workstream | Allowed Disjoint Footprint | Deliverable, Semantic Contract & Acceptance Gate |
| :--- | :---: | :--- | :--- |
| **`LN-G8-01`** | `G2`, `G8` | `LeanNative/Transform/{CongruenceDag,DagLand,DagEmbed}.lean`, `LeanNative/Proofs/Passes/{CongruenceDagProofs,DagLandProofs}.lean`, `LeanNative/Tests/{Wave4DagOptTests,DagLand*}.lean` | Extend `DagLand.produce` / `CongruenceDag` with verified `i64` algebraic/bitwise rules (`sub_self`, `sub_zero`, `or_zero`, `or_idem`, `mul_one`, `shl_zero`/`lshr_zero`, or associative constant folding) preserving `landDagModule_refinesOn` (`0 sorry`, `0 bv_decide`), paired with a mutant refutation and `N >= 11` benchmark comparison. |
| **`LN-G2-03`** | `G2` | `LeanNative/Transform/WordPeephole.lean`, `LeanNative/Proofs/Passes/WordPeephole*.lean`, `LeanNative/Tests/WordPeepholeExtTests.lean` | Add proven two-step `WordFact` cancellation/reassociation peepholes (`(x + c1) - c1 -> x`, `(x + c1) + c2 -> x + (c1 + c2)`, `(x &&& m1) &&& m2 -> x &&& (m1 &&& m2)` across all `ScalarTy` widths) with `OmniEval` `RefinesOn` soundness and wrong-mask mutant refutation. |
| **`LN-G3-06`** | `G2`, `G3` | `LeanNative/Certs/F2Simd.lean`, `LeanNative/Proofs/{Passes/F2SimdProofs,SimdLoweringProofs}.lean`, `LeanNative/Tests/{F2SimdKernelTests,Wave2CoreSimdTests}.lean` | Certify concrete 128/256-bit `F2Simd` byte-shuffle / carryless-multiply (`clmul`) kernels against scalar `evalPrimOp` reference (`0 bv_decide`) with permuted-lane mutant refutation. |
| **`LN-G4-07`** | `G4` | `benchmarks/workloads/AllocRcBench.lean`, `LeanNative/Tests/AllocRcBenchTests.lean` | Add allocation-heavy & Perceus reference-counting stress workloads (tree rebuild vs. in-place reset/reuse, shared-alias fanout, closure map/fold) with deterministic `<work_units> <error_count> <digest_u64>` stdout and `N >= 11` interleaved stock-vs-`lean-native` receipts. |
| **`LN-G5-08`** | `G5` | `verification/continuity/{hot_cone_coverage,test_hot_cone_coverage}.py` | Report execution-weighted hot-cone verification coverage per workload (`TASK-G5-008`), separating passed executable checks, kernel-checked theorems with discharged premises, external assumptions, and open obligations without summing stage percentages. |
| **`LN-G10-01`** (`TASK-G10-001`) | `G10` | `LeanNative/Dataflow/**`, `LeanNative/Proofs/Dataflow/**`, `LeanNative/Tests/DataflowExtract*` | Extract a pure **Semantic Dataflow IR** (`LeanNative.Dataflow`) from unannotated pure Lean `Expr` / `MonoCode` / `LNIR0` `jp`-loops before sequentialization and prove `LeanNative.Dataflow.extract_refines : extract code = some df -> OmniEval code a = OmniEval (reify df) a` (`0 sorry`, `0 bv_decide`, `LNIR0.Code` fixed at 13 constructors). Fail-closed `none` on impure or effectful bodies; no schedule is in scope. See [`ADR-0004`](docs/DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md). |
| **`LN-G6-09`** | `G6` | `site/**` | Static, zero-database HTML/SVG dashboard generator (`python3 site/build_site.py --self-test`, `TASK-G6-009`) consuming `observatory/evidence/verification_observatory.json` *(once M1 `observatory/` merges)*, `benchmarks/lab/results/*.json` *(once M1 `benchmarks/lab/` merges)*, and `registry/**` with explicit revision/environment provenance and visible unverified/unmeasured states. |

#### Queued Behind Active Wave Next-2 (`warn:active-overlap` on `LeanNative/Backend/**`)

| Target ID | Workstream | Allowed Disjoint Footprint | Deliverable, Dependency & Acceptance Gate |
| :--- | :---: | :--- | :--- |
| **`LN-G8-02`** *(queued: `status = blocked` until Wave Next-2 merges)* | `G2`, `G8` | `LeanNative/Backend/LLVMAst/PP.lean`, `LeanNative/Proofs/LLVMAst/ModuleRoundtripProofs.lean`, `LeanNative/Tests/{PPFusionTests,LLVMAstRoundtrip*}.lean` | Fuse per-instruction string building in `LLVMAst.PP.ppModule` (`PP.lean:430`) into an O(N) accumulator pass in place (or via a proved `@[csimp]` equation with zero `Twins` findings), preserving `ppModule_roundtrip` and identical output text, plus `N >= 11` multi-function module-printing throughput receipt (`>= 2x A/A`). Opens for claim immediately after Wave Next-2 releases `LeanNative/Backend/LLVMAst/**`. |

#### Queued Behind `G10` Dataflow Reservation (`LeanNative/Dataflow/**` until `LN-G10-01` lands)

| Target ID | Workstream | Allowed Disjoint Footprint | Deliverable, Dependency & Acceptance Gate |
| :--- | :---: | :--- | :--- |
| **`LN-G10-02`** (`TASK-G10-002`, `status = blocked`) | `G10` | `LeanNative/Dataflow/Schedule*.lean`, `LeanNative/Proofs/Dataflow/ScheduleProofs.lean`, `LeanNative/Tests/DataflowSchedule*` | Untrusted `Schedule` + `HardwareProfile` witness checked by kernel-proved `checkScheduleLegal` through `CertifiedGate.withFallback`, with `eval_schedule` and explicit `MonoidLaw`/`AssocLaw`/`HomomorphismLaw` facts; non-associative `UInt64.sub` and `Float.add` (without `ApproxContract`) rejected by mutant-refuted witnesses. |
| **`LN-G10-03`** (`TASK-G10-003`, `status = blocked`) | `G10` | `runtime/lean_native_rt.c`, `LeanNative/Driver/Parallel*.lean`, `LeanNative/Tests/ParallelPool*`, `docs/VERIFICATION.md` | Compiler-owned chunk partitioning, bounded POSIX `pthread` worker pool that never spawns nested pools, release/acquire result publication, shared-heap exclusion at chunk boundaries, and the documented runtime TCB entry. |
| **`LN-G10-04`** (`TASK-G10-004`, `status = blocked`) | `G10` | `LeanNative/Dataflow/Lower*.lean`, `LeanNative/Proofs/Dataflow/LowerProofs.lean`, `LeanNative/Tests/DataflowLower*` | Lower one legal schedule to sequential `LNIR0`, multicore CPU dispatch, and portable SIMD via `SimdChoose.chooseLanes`/`SimdChoose.expectedPayoff` and `F2Simd`; `LNIR0.Code` stays at 13 constructors. |
| **`LN-G10-05`** (`TASK-G10-005`, `status = blocked`) | `G10` | `LeanNative/Dataflow/Gpu*.lean`, `LeanNative/Proofs/Dataflow/GpuProofs.lean`, `LeanNative/Tests/DataflowGpu*` | Select a GPU `@[gpu_kernel]` target only after `checkScheduleLegal` accepts the schedule; reuse merged CUDA/AMDGPU/SPIR-V anchors, require no hand-written `@[gpu_kernel]` map for admitted pure kernels, and emit no GPU artifact on rejection or unprofitability. |

### Track B: TCB, Composition & Audit Boundary Hardening (`tier:spec-or-tcb-delta`, requires `### Spec Brief`)

These targets touch `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml) intentionally and require a concise `### Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`) plus three-model governance review ([`docs/GOVERNANCE.md`](docs/GOVERNANCE.md)):

| Target ID | Workstream | Allowed Disjoint Footprint | Deliverable & Verification Gate |
| :--- | :---: | :--- | :--- |
| **`LN-G1-04`** | `G1` | `LeanNative/IR/IngestValidate.lean`, `LeanNative/Driver/{Main,BuildExe}.lean`, `LeanNative/Proofs/Ingest/IngestCert.lean`, `LeanNative/Tests/{IngestCliGateTests,ContinuitySliceTests}.lean`, `TRUSTED.md` | Expose a Core-importable syntactic ingest validator (`LeanNative/IR/IngestValidate.lean`, proved equal to `IngestCert.validateDecl` without violating `TrustedGate` Core-vs-Proofs layering) and enforce it fail-closed in `Main.lean`/`BuildExe.lean` (updating `TRUSTED.md` line-count locks only; `0` new trusted files) with positive and corrupted-ingest negative CLI tests. |
| **`LN-G1-05`** | `G1`, `G4` | `lakefile.lean`, `benchmarks/Wave3Dogfood/{*.lean,README.md,receipts.json}`, `LeanNative/Proofs/AxiomAudit.lean` | Expose `Wave3Dogfood` `@[csimp]` replacement theorems (`xxh64Slice_csimp`, `scanJsonQuote_csimp`, `indexJsonObject_csimp`, `sdfRoundedRect16_csimp`) to `#verify_lean_native_axioms` without bloating the default `LeanNative` binary. |

---

## 3. Historical Delivered Targets (v3)

[LN-A1 (#17)](https://github.com/lfglabs-dev/lean-native/pull/17), [LN-A2 (#21)](https://github.com/lfglabs-dev/lean-native/pull/21), [LN-A3 (#20)](https://github.com/lfglabs-dev/lean-native/pull/20), [LN-A4 (#16)](https://github.com/lfglabs-dev/lean-native/pull/16), [LN-B2 (#18)](https://github.com/lfglabs-dev/lean-native/pull/18), LN-A5 ([#43](https://github.com/lfglabs-dev/lean-native/pull/43) dogfood `@[csimp]` kernels, [#46](https://github.com/lfglabs-dev/lean-native/pull/46) differential vectors, [#50](https://github.com/lfglabs-dev/lean-native/pull/50) sub-cone landing), LN-B1 ([#47](https://github.com/lfglabs-dev/lean-native/pull/47) `auditCone`), runtime bitcode inlining ([#51](https://github.com/lfglabs-dev/lean-native/pull/51)), Wave 3 Spec Card ([#53](https://github.com/lfglabs-dev/lean-native/pull/53)), and Continuity/Zero-TCB Waves T0–T6 & Next-1 ([#261](https://github.com/lfglabs-dev/lean-native/pull/261)–[#275](https://github.com/lfglabs-dev/lean-native/pull/275)).

## 4. 7-Day Expiring Claims Protocol (No Permanent Locks)

1. **One target per claim**: Open a draft PR (or comment on the tracking issue) naming **one** Target ID from Section 2 and linking your branch.
2. **Automatic 7-day expiry**: Claims expire automatically **7 calendar days** (`UTC`) after the last pushed commit with green or progressing CI so targets never stay permanently locked.
3. **Keep Track A PRs outside `protected_paths`**: Do not edit any path listed under `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml) (`lines 41-58`, plus any `*.c`, `*.h`, or `*.sh` file) inside a Track A PR; open a separate minimal Track B PR with a `### Spec Brief` if a protected boundary change is needed.

| Target ID | Claimant | Claimed (UTC) | Expires (UTC, +7d) | PR / Branch |
| :--- | :--- | :--- | :--- | :--- |
| *(none active)* | n/a | n/a | n/a | Open a PR to claim a disjoint target in Section 2 |
