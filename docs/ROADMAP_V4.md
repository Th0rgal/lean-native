# `lean-native` v4 Program Roadmap

_Open, Formally Verified Optimizing Compiler & Autonomous Optimization Research Platform_

- **Baseline revision**: `main` @ `58b2d21ff7429a3f9a74e2c79b4436c46e22ecb4` (post-[#286](https://github.com/lfglabs-dev/lean-native/pull/286) `8cf845a4`, [#289](https://github.com/lfglabs-dev/lean-native/pull/289) `baca9c1b`, and [#290](https://github.com/lfglabs-dev/lean-native/pull/290) `58b2d21f`)
- **North-Star Thesis**: *In a world of infinite intelligence, the fastest programs will be written in pure mathematics. Compilers will discover parallelism, allocate it onto your hardware, and formally prove equivalence. Going lower-level is the wrong direction — write the mathematics in Lean 4.*
- **Live dispatch & path-reservation board**: [`../ROADMAP.md`](../ROADMAP.md)
- **Prior wave history (`v3`)**: [`ROADMAP_V3.md`](ROADMAP_V3.md)
- **Semantic dataflow decision**: [`DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md`](DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md)

---

## 1. Mission & Fundamental Principle

`lean-native` is evolving from an alternative code generator for Lean 4 (`v4.36.0`) into six reinforcing capabilities:

1. **Production-quality optimizing compiler** for real Lean 4 programs (`--backend=lnir|hybrid|lake-llvm`).
2. **Explicit, independently checkable semantic guarantees** progressively composed from kernel `Lean.Expr` / `LCNF` through `LNIR0` and `LLVMAst` down to executed CPU, MCU, and GPU artifacts.
3. **Heterogeneous compilation platform** across `x86-64`, `AArch64`, `RISC-V`, `LLVM`, `NVIDIA CUDA PTX`, `AMDGPU`, `Apple Metal`, `SPIR-V`, `StableHLO (TPU)`, and freestanding embedded targets.
4. **Verified optimization research laboratory** for discovering, proving, measuring, and integrating new compiler optimizations, including semantic dataflow extraction and hardware-aware schedule synthesis (`G10`).
5. **Open contribution platform** where independent human developers and autonomous AI agents can safely improve isolated components against frozen contracts.
6. **Public observatory** of reproducible compiler performance, verification coverage, trust assumptions, and open research opportunities.

Every contribution is governed by one foundational separation of concerns:

> **Untrusted discovery. Independently checked correctness. Reproducible performance. Governed integration.**

An optimization candidate may originate from an AI agent, a human developer, an e-graph search engine, a profiler, or superoptimization. **Its origin never enters the mathematical trust base.** Promotion requires independent Lean 4 kernel verification (`0 sorryAx`, `0 native_decide`, `0 trustCompiler`, `0 bv_decide`, `0` custom axioms) or a kernel-proved certificate checker with a fail-closed fallback (`CertifiedGate.withFallback`), reproducible statistical gain (`N >= 11` interleaved A/A and A/B trials beating `2x` A/A noise with `error_count = 0` and matching output digests), and multi-family independent governance review ([`GOVERNANCE.md`](GOVERNANCE.md)).

---

## 2. Current Demonstrated Capabilities vs. Long-Term Ambitions

We maintain a strict boundary between what is **demonstrated on `main` today** and what remains **open or planned**:

| Capability Area | Demonstrated on `main` | Long-Term Program Ambition (`v4`) |
| :--- | :--- | :--- |
| **Frontend & Ingest** | 1-to-1 `.impure` `LCNFIngest` (`0 partial`), syntactic `IngestCert` uniqueness, `LCNFEval -> OmniEval -> EmitContinuity` on `inc64`, first-order `Lean.Expr` (`ExprDenote`) continuity on `SipRound` ([#268](https://github.com/lfglabs-dev/lean-native/pull/268), [#269](https://github.com/lfglabs-dev/lean-native/pull/269)). | General `lean4lean`-anchored `Expr -> .mono -> .impure` erasure & Perceus RC/closure verification across higher-order Lean programs; fail-closed CLI `IngestCert` gate. |
| **Core IR & Default Passes** | 13-constructor `LNIR0.Code`, ~110-LOC `OmniEval`, 4 verified passes (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`), `AiPcc` reduced-product join-point PCC, `CongruenceDag` + `DagLand` e-graph landing (`0 bv_decide`, [#265](https://github.com/lfglabs-dev/lean-native/pull/265)). | Extensible multi-mechanism optimization framework (richer `CongruenceDag` rules, loop/allocation/RC optimizations, specialization, pass-ordering search) driven by real workload bottlenecks. |
| **Heap, Closures & Runtime** | Interprocedural `ObjPipe` `ByteMem` (`HeapMemS`) simulation and 8-byte `<lean/lean.h>` object-shim reconciliation (`sipRoundV1Boxed_emitted_llvm_bytemem_correct` at `L3`, `SLICE_INSTANCES['heap'] = 'L3'`, [#273](https://github.com/lfglabs-dev/lean-native/pull/273), [#280](https://github.com/lfglabs-dev/lean-native/pull/280)), parsed `<lean/lean.h>` core scalar/exclusivity/field LLVM IR shims (`RuntimeShimLLVMProofs`), closure `pap`/`lean_apply` and `lean4lean` bridge proofs ([#279](https://github.com/lfglabs-dev/lean-native/pull/279)), Wave 1 closure/slice contracts (`Wave1Specs.lean`). | Linked `libleanshared` allocator and recursive `lean_del_object` execution continuity, higher-order program composition, and real allocation-heavy workload composition. |
| **CPU & MCU Artifacts** | Lossless `LLVMAst` `ppModule_roundtrip` + O(N) `@[csimp] ppModule_eq_fast` accumulator fusion (`1.161x`, [#286](https://github.com/lfglabs-dev/lean-native/pull/286)), `zeroext`/`signext` call-site continuity ([#266](https://github.com/lfglabs-dev/lean-native/pull/266)), zero-`EmitC` `--backend=lnir` builds ([#267](https://github.com/lfglabs-dev/lean-native/pull/267)), variable-length `x86-64` ELF TV ([#270](https://github.com/lfglabs-dev/lean-native/pull/270)), Official Sail `RV32IMAC` ELF `FirstExit` bridge ([#272](https://github.com/lfglabs-dev/lean-native/pull/272)), multi-ISA symbolic relocation + conditional CFG ELF TV across `X86Machine`/`Arm64`/`RV32` ([#279](https://github.com/lfglabs-dev/lean-native/pull/279)), external `lean-mlir` / `LNSym` / `sail-riscv` bridges, and `G10` `LeanNative.Dataflow` Vertical Slices 1 & 2 (`checkedSound`, `UserMonoid` `AffineU64`, `prefixScan`, `treeReduce`, `parTasks`, `matmulTiled_eq_ref`, `lowerGPUSound`, [#288](https://github.com/lfglabs-dev/lean-native/pull/288), [#289](https://github.com/lfglabs-dev/lean-native/pull/289)). | Multi-ISA lowering with progressively shrinking reliance on `clang -O2/-O3`; compiler-integrated `ExprDenote`/`OmniEval` dataflow extraction and `runtime/lean_native_rt.c` multicore/SIMD schedules (`TASK-G10-001`..`005`). |
| **GPU & Accelerators** | Merged opt-in targets: `CUDA` PTX 8.0 AST/SIMT evaluator + `Lachesis` weak-memory barrier safety bridge ([#275](https://github.com/lfglabs-dev/lean-native/pull/275)) + `ptxas` CI smoke; `AMDGPU` (`gfx1036` RDNA2 / `gfx942` CDNA3) GPUOpen ISA semantics and `.hsaco` ELF64 translation validation ([#278](https://github.com/lfglabs-dev/lean-native/pull/278)); `Metal` 3.0 AST/evaluator + Apple-GPU smoke; binary `SPIR-V 1.5` codec/evaluator, exact-int tile contracts and lowered `@[gpu_kernel]` execution proofs ([#283](https://github.com/lfglabs-dev/lean-native/pull/283)); `TPU` StableHLO AST/evaluator. | Broader multi-vendor lowering, hardware execution receipts, and automatic `Dataflow -> @[gpu_kernel]` dispatch (`TASK-G10-005`). |
| **Benchmarking & Discovery** | `lean-native optimize` (`FastCheck` + `N >= 11` A/A & A/B `benchmarkGate`), `benchmarks/lab/run_bench.py` reproducible benchmark laboratory + baseline suite ([#282](https://github.com/lfglabs-dev/lean-native/pull/282)), `observatory/collect_observatory.py` proof observatory + G3 capability matrix ([#281](https://github.com/lfglabs-dev/lean-native/pull/281)), static zero-database `site/` dashboard ([#285](https://github.com/lfglabs-dev/lean-native/pull/285)), and 3 `Wave3Dogfood` `@[csimp]` kernels (`1.98x`, `1.38x`, `1.61x`). | Autonomous untrusted-discovery -> verified-promotion loops, algorithmic/schedule search space, and data-parallel multicore/multi-target evaluation protocols (`G10`). |

---

## 3. M0 Transition Matrix (Existing Commitments -> v4 Workstreams)

All prior and merged workstreams map cleanly into `G1`–`G10` without discarding existing acceptance gates:

| Existing Workstream / Artifact | Status at Transition | Mapped v4 Workstream | Explicit Closure Criteria |
| :--- | :--- | :---: | :--- |
| **Waves T0–T6 (`#265`–`#273`)** | **Merged** (`0473b43b`) | `G1`, `G3`, `G5` | Closed on `main`; locked by `verification/continuity/report.py --require-l3` and `AxiomAudit.lean`. |
| **Wave 0: `lfglabs-dev` CI Slugs (`#274`)** | **Merged** (`d6a2a875`) | `G7` | Closed on `main`; `Tier-0 Blocking` and `audit-spec` run natively on `lfglabs-dev/lean-native`. |
| **Wave Next-1: `Lachesis` PTX Bridge (`#275`)** | **Merged** (`15c3f5c5`) | `G3` | Closed on `main`; 40 bridged theorems (2-lane CTA `Exchange`/`DropBar` + `drf_cta_serial_equivalence`), `check_lachesis_bridge_sync.py` enforced in `roadmap-conformance.yml`. |
| **Wave Next-2: `AMDGPU` + `.hsaco` ELF64 TV (`#278`)** | **Merged** (`44d5b590`) | `G3` | Closed on `main`; `LeanNativeAMDGPU` builds, `gfx1036` & `gfx942` `.hsaco` ELF64 TV + negative mutants in `pureKernelTheorems`, offline `check_amdgpu_isa_sync.py`. |
| **Wave Next-3: Perceus `.mono <-> .impure` + 8-Byte `lean.h` (`#280`)** | **Merged** (`bcaa0087`) | `G1` | Closed on `main`; `MonoEval` + `PerceusCert` + mutants, 8-byte `lean_object` header across `Obj*.lean` & parsed `coreRuntimeShimsLL`, `SLICE_INSTANCES['heap'] == 'L3'`. |
| **Wave Next-4: Closures, `lean4lean` & Multi-ISA CFG TV (`#279`)** | **Merged** (`dac8937e`) | `G1`, `G3` | Closed on `main`; `pap`/`lean_apply` proofs, offline `check_lean4lean_bridge_sync.py`, `MultiIsaCFGTV` across `X86Machine`/`Arm64`/`RV32` + relocation/branch mutants. |
| **Wave Next-5: Binary `SPIR-V`, Tiles & `@[gpu_kernel]` (`#283`)** | **Merged** (`efa609bd`) | `G3` | Closed on `main`; offline `check_spirv_grammar_sync.py`, `.spv` codec roundtrip + SIMT witness, exact-int tiles, non-vacuous lowered-artifact `@[gpu_kernel]` execution + backend mutants. |
| **LN-G8-01: Certified `i64` Algebraic/Bitwise Rules (`#284`)** | **Merged** (`e6feb614`) | `G2`, `G8` | Closed on `main`; `CongruenceDag`/`DagLand` `i64` rewrite rules with `landDagModule_refinesOn` (`0 bv_decide`) and `N >= 11` benchmark receipt. |
| **M1: Observatory (`#281`), Benchmark Lab (`#282`), Static Dashboard (`#285`)** | **Merged** (`8a2c03d0`, `ef79c7bf`, `dd402024`) | `G4`, `G5`, `G6` | Closed on `main`; `collect_observatory.py`, `benchmarks/lab/run_bench.py`, `site/build_site.py` pass `--self-test` and `--check`. |
| **Branch `refinery/pp-fusion-68c5` (`a9e1037`)** | **Merged (`#286`)** | `G2`, `G8`, `G9` | Closed on `main` (`8cf845a4`): `LN-G8-02` (`TASK-G8-002`, `CAND-G8-002` promoted) landed `ppModuleFast`, `@[csimp] ppModule_eq_fast`, `ppModuleFast_roundtrip`, synced `LeanMLIRBridge`, and `N = 11` promotion receipt (`BENCH-COMPILER-PPMODULE-001`). |
| **`G10` Vertical Slices 1 & 2 (`#287`, `#288`, `#289`)** | **Merged** | `G2`, `G3`, `G8`, `G10` | `ADR-0004` (`c6191cc`), Slice 1 (`4ceb837`), and Slice 2 (`#289`) landed 29 pure-kernel `LeanNative.Dataflow` theorems and standalone multicore receipts; compiler-integrated extraction & pool wiring tracked in `TASK-G10-001`..`005`. |
| **Branch `refinery/veir-bridge-68c5` (`413dbe8`)** | **Preserved** | `G1`, `G2` | Audit against current `LLVMAst.Eval` (`#266` 7-field `.call`) and integrate if non-overlapping and premises connect to production lowering. |
| **Draft PR `#228` (`prover/trackC-lcnf-semantics`)** | **Superseded** | `G1` | Core `LCNFEval -> EmitContinuity` deliverable landed in `#268` (`fbaf0e1b`); remaining CLI validator wiring tracked as `LN-G1-04`. |
| **Draft PR `#171` (`ingest-validator-wiring`)** | **Tracked** | `G1`, `G7` | Graduated to open Track B target `LN-G1-04` (`TASK-G1-004`). |

---

## 4. Ten Strategic Workstreams (`G1`–`G10`)

```mermaid
flowchart TD
    G1["G1: Verified Compiler Core & Semantic Composition"]
    G2["G2: Extensible Verified Optimization Framework"]
    G3["G3: Hardware Targets & Executed Artifact Verification"]
    G4["G4: Reproducible Benchmark Laboratory"]
    G5["G5: Proof & Verification Observatory"]
    G6["G6: Public Performance & Verification Dashboard"]
    G7["G7: Open Contribution & Autonomous Agent Framework"]
    G8["G8: Autonomous Optimization Discovery & Evaluation"]
    G9["G9: Optimization Research Registry"]
    G10["G10: Verified Semantic Dataflow, Automatic Parallelization & Hardware-Aware Execution Synthesis"]

    G1 --> G2
    G1 --> G3
    G1 --> G5
    G1 --> G10
    G3 --> G5
    G3 --> G10
    G2 --> G8
    G2 --> G10
    G4 --> G9
    G5 --> G9
    G7 --> G8
    G9 --> G7
    G9 --> G8
    G8 -->|"Verified + Measured Candidates"| G2
    G4 --> G6
    G5 --> G6
    G9 --> G6
    G4 --> G10
    G10 -->|"Scheduled SLICES Measured in Lab"| G4
```

### `G1`: Verified Compiler Core and Semantic Composition
Connect source/frontend semantics (`ExprDenote`, `lean4lean`, `MonoEval`, `LCNFEval`), `LCNFIngest` (`IngestCert`), `LNIR0` `OmniEval`, verified passes (`optimizeModule_modRefinesOn_own`), runtime ABI/heap shims (`RuntimeAbi`, `ObjInterproc`), `LLVMLower` (`ppModule_roundtrip`), and target execution into genuinely composed end-to-end theorems on real executable workloads (starting from `SipRound` and `inc64`, expanding to closures and 8-byte heap allocations). Conditional theorems always state every premise explicitly; theorem count is never treated as semantic coverage.

### `G2`: Extensible Verified Optimization Framework
Provide clean, production-connected extension points supporting multiple sound verification mechanisms:
1. **Statically proved passes** (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`).
2. **Independently checked e-graph / DAG certificates** (`CongruenceDag`, `DagEmbed`, `DagLand`, `CertifiedGate.withFallback`).
3. **Abstract-interpretation PCC** (`AiPcc` reduced-product join-point invariants discharging `RefinesOn.guard_intro`).
4. **Wide-SIMD algebraic/basis certificates** (`F2Simd` unit-basis & $\mathbb{F}_2$-linear checks with `0 bv_decide`).
5. **Reference-proved replacements** (`@[csimp]` equations and compiler internal fusion theorems such as `ppModule` accumulator fusion).
6. **Pass & strategy compositions** (`optimizeModule_modRefinesOn_own`, certified DAG strategy composition [#262](https://github.com/lfglabs-dev/lean-native/pull/262)).
7. **Checked dataflow schedules** (`LeanNative.Dataflow` + exact `checkScheduleLegal` + `CertifiedGate.withFallback` + explicit `MonoidLaw`/`AssocLaw`/`HomomorphismLaw`, Workstream `G10`; Vertical Slices 1 & 2 landed in [#288](https://github.com/lfglabs-dev/lean-native/pull/288) and [#289](https://github.com/lfglabs-dev/lean-native/pull/289)).

### `G3`: Hardware Targets and Executed Artifact Verification
Consolidate CPU (`x86-64`, `AArch64`, `RISC-V`, `LLVM`), GPU (`CUDA PTX`, `AMDGPU .hsaco`, `Apple Metal`, `SPIR-V .spv`), accelerator (`StableHLO TPU`), and freestanding MCU (`thumbv6m`, `thumbv8m.main`, `riscv32imac`) backends. Every target is tracked across 8 explicit assurance dimensions in [`VERIFICATION.md`](VERIFICATION.md) and `observatory/`: implemented lowering, compilation, simulator/interpreter execution, real hardware execution, differential testing, formal semantic evidence, binary/artifact validation, and remaining external assumptions.

### `G4`: Reproducible Benchmark Laboratory
Maintain `benchmarks/lab/` (`run_bench.py`) capturing hardware/OS/toolchain metadata, pinned git SHAs, `N >= 11` interleaved A/A noise controls and A/B comparisons, and separate measurements of compilation time, runtime, peak RSS memory, code size, output digest correctness, and certificate-checking overhead ([`BENCHMARKING.md`](BENCHMARKING.md)). Data-parallel schedules are measured over a worker-count sweep `W = 1..16` and an input-size scaling protocol with automatic sequential fallback on illegal, small, or unprofitable inputs.

### `G5`: Proof and Verification Observatory
Maintain `observatory/` (`collect_observatory.py`) deriving machine-readable (`verification_observatory.json`) and human-readable (`observatory/REPORT.md`) coverage directly from repository code, `AxiomAudit.lean`, `TRUSTED.md`, `SPEC_CARDS/`, `verification/continuity/report.py`, and bridge sync checks, with explicit denominators and visible unsupported/unverified regions ([`VERIFICATION.md`](VERIFICATION.md)).

### `G6`: Public Performance and Verification Dashboard
Generate a static, zero-database, repository-integrated site (`site/`) consuming versioned JSON artifacts from `observatory/`, `benchmarks/lab/results/`, and `registry/` so every displayed claim links directly to a git revision, workload, environment, and reproduction command.

### `G7`: Open Contribution and Autonomous Agent Framework
Publish self-contained, path-isolated tasks (`ROADMAP.md`, `registry/tasks/`, [`AGENT_CONTRIBUTING.md`](AGENT_CONTRIBUTING.md)) with frozen contracts, reference implementations, allowed/prohibited paths, positive/negative test obligations, and reproduction commands, validated end-to-end by independent contributors and autonomous agents working solely from published repository documentation.

### `G8`: Autonomous Optimization Discovery and Evaluation
Run untrusted bottleneck discovery, missed-rewrite analysis, and candidate generation outside the compiler TCB, feeding candidates through `FastCheck` -> pure-kernel proof / `CertifiedGate` check -> independent `benchmarks/lab/` `N >= 11` measurement -> three-model governance review -> production promotion or retained research rejection ([`OPTIMIZATION_RESEARCH.md`](OPTIMIZATION_RESEARCH.md)).

### `G9`: Optimization Research Registry
Maintain `registry/` (`schemas/`, `tasks/`, `workloads/`, `optimizations/`, `candidates/`, `coverage/`, `validate_registry.py`) linking observed performance/verification gaps to prioritized tasks, separating unverified hypotheses from measured results, and preserving both promoted wins and rejected negative results.

### `G10`: Verified Semantic Dataflow, Automatic Parallelization and Hardware-Aware Execution Synthesis
Separate **what** a pure kernel computes (a pure Semantic Dataflow IR `LeanNative.Dataflow` extracted from unannotated pure Lean `Expr`/`MonoCode`/`LNIR0` `jp`-loops before sequentialization), **how it is scheduled** (an untrusted `Schedule` + `HardwareProfile` cost model checked by the kernel-proved `checkScheduleLegal` gate via `CertifiedGate.withFallback`, governed by explicit `MonoidLaw`/`AssocLaw`/`HomomorphismLaw` facts so non-associative operations such as `UInt64.sub` or IEEE-754 `Float.add` reassociation are rejected by exact `checkScheduleLegal`, with approximate legality via `checkApproxScheduleLegal` + `ApproxContract` + `ErrorRel` deferred beyond the initial exact slices), and **how it is executed** (`lean-native`-owned chunk partitioning, a bounded POSIX `pthread` worker pool in `runtime/lean_native_rt.c` preventing nested oversubscription, and multi-target lowering to sequential `LNIR0`, SIMD `F2Simd`/`SimdChoose`, multicore CPU, and `@[gpu_kernel]` backends while keeping `LNIR0.Code` fixed at 13 constructors). See [`ADR-0004`](DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md) and [`OPTIMIZATION_RESEARCH.md`](OPTIMIZATION_RESEARCH.md).

---

## 5. Delivery Milestones (`M0`–`M5`)

| Milestone | Scope | Required Acceptance Evidence |
| :--- | :--- | :--- |
| **`M0`: Transition & Stabilization** | Inventory active workstreams/worktrees, preserve vulnerable work, map commitments, maintain Wave Next-1..5 integration pipeline. | Wave Next-1 (`#275`) merged; Waves Next-2..5 merged (`#278`, `#280`, `#279`, `#283`); transition matrix published. |
| **`M1`: Shared Program Foundation** | Reviewed `ROADMAP.md` + `docs/*.md` + `docs/DECISIONS/`; `registry/` schemas & validator; `observatory/` collector; `benchmarks/lab/` harness & baseline receipts; static `site/` dashboard. | Docs, `registry/`, `observatory/`, `benchmarks/lab/`, and `site/` merged (`#281`, `#282`, `#285`), passing `--self-test` and CI on `main`. |
| **`M2`: First Complete Vertical Slice** | Real workload -> observed bottleneck -> frozen task in `registry/tasks/` -> independent untrusted candidate -> pure-kernel semantic proof -> independent `N >= 11` benchmark -> 3-model governance review -> promotion or documented rejection. | Completed (`#284`, `e6feb614`): `LN-G8-01` (`TASK-G8-001`) merged 9 pure-kernel `i64` rewrite rules + `N = 11` receipt (`CAND-G8-001` retained with honest `BENCH-NUM-HOTPOLY-LNG801-001` fail-closed record). |
| **`M3`: Operational Research Platform** | Multiple optimization families, multiple real workloads, repeatable contributor onboarding from published task specs, and static public dashboard (`site/`). | Completed (`#285` `dd402024`, `#286` `8cf845a4`): second optimization family `LN-G8-02` (`OPT-LLVM-PP-FUSION`, `CAND-G8-002` promoted at `1.161x`) + `site/build_site.py --self-test --check` gated in `roadmap-conformance.yml`. |
| **`M4`: Expanded Verification & Hardware Coverage** | Waves Next-2..5 + `G10` Vertical Slices 1 & 2 integrated into `observatory/` and `registry/`; tighter `TRUST_RATCHET`; stronger source-to-artifact and dataflow schedule verification. | Completed (`#275`, `#278`, `#279`, `#280`, `#283`, `#287`, `#288`, `#289`): all 5 hardware/TCB waves + `G10` Slices 1 & 2 merged with `report.py --require-l3` passing on `main`. |
| **`M5`: Continuous Autonomous Improvement & Staged `Wave v5` Synthesis** | Ongoing bottleneck discovery, transparent registry reprioritization (`CAND-G8-001` retained, `CAND-G8-002` promoted), automated CI `observatory` + `site` drift gates (`#290`), and the staged three-phase `Wave v5` plan (`Stage v5-A`: 7 immediately `open`, pairwise-disjoint registry tasks including `TASK-G1-004`, `TASK-G1-005`, `TASK-G5-008`, `TASK-G10-001`, `TASK-G2-003`, `TASK-G3-006`, and `TASK-G4-007`; `Stage v5-B`: parallel `Dataflow` fan-out across `TASK-G10-002`/`004`/`005` + `Recurrence` once `TASK-G10-001` closes and releases `LeanNative/Dataflow/**`; `Stage v5-C`: serialized Track B `TASK-G10-003` `pthread` pool + `BuildExe`/`AxiomAudit` integration). | Repeatable discovery-to-governance cycle operating cleanly on `main` (`58b2d21f`) with zero TCB expansion, squash-merge-safe `observatory` + `site` CI enforcement, and `Wave v5` staged cleanly with `Stage v5-A` (`7` open tasks) ready for immediate parallel dispatch and `TASK-G10-002..005` explicitly queued behind `TASK-G10-001` ([`../ROADMAP.md`](../ROADMAP.md)). |
