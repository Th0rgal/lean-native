# `lean-native` Verification Architecture, Trust Boundaries & Coverage Model

This document defines what `lean-native` proves in the Lean 4 (`v4.36.0`) kernel, how semantic layers compose, what remains in the Trusted Computing Base (TCB), and how verification coverage is measured without inflation.

---

## 1. Non-Negotiable Soundness Invariants

Every theorem counted toward `lean-native` verification must satisfy:

1. **Pure Lean 4.36.0 Kernel Axioms Only**:
   - **Main compiler & proof audit**: `#verify_lean_native_axioms` in [`LeanNative/Proofs/AxiomAudit.lean`](../LeanNative/Proofs/AxiomAudit.lean) walks both `Lean.collectAxioms` and a direct `ConstantInfo` DAG audit (`AxiomCone.auditCone`, catching `.opaqueInfo`, `isPartial`, and `isUnsafe`) to enforce that every registered theorem in `pureKernelTheorems` depends **only** on Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - **Standalone external bridges**: External pin packages under `verification/{lean-mlir,lnsym,sail-riscv,lachesis}-bridge/` define their own `#verify_*_bridge_axioms` pure-kernel checks (pinned to their upstream Lean toolchains, e.g. `v4.35.0` for `lachesis-bridge`), while Python drift/token/pin gates (`scripts/check_*_bridge_sync.py`) run in `.github/workflows/roadmap-conformance.yml` (blocking on matching paths) and `tier1-bridges` (advisory on unrelated PRs) so upstream research packages never enter the default `LeanNative` build DAG.
   - **Negative test isolation**: Deliberate negative probes (such as `coneProbeAxiom` in `LeanNative/Tests/AxiomConeTests.lean`) live exclusively in `LeanNativeTests`, line-locked in [`TRUSTED.md`](../TRUSTED.md) and isolated from `LeanNative` and `LeanNativeProofs` by `TrustedGate` target layering.
2. **Zero Compiler-Trust Shortcuts**:
   `0 sorry`, `0 admit`, `0 sorryAx`, `0 native_decide` (`0 ofReduceBool`), `0 Lean.trustCompiler`, `0 bv_decide`, and `0` custom `axiom` declarations in core, semantics, and proofs (enforced by `./.lake/build/bin/lean-native lint` and `verification/continuity/report.py`).
3. **Two-Sided Non-Vacuity & Anti-Reward-Hacking**:
   - Every positive contract or lowering theorem is paired with a **reachable positive witness** and at least one **concrete mutant refutation theorem** (`¬ RefinesOn ...` or `¬ Safe ...`).
   - `turbo-lean audit-spec --config turbo-lean.toml LeanNative` rejects conjunct tautologies, definitional lowering tautologies (`spec := impl`), identity stubs, unused-parameter definitions, and size-only parsers.
   - `scripts/check_guard_mutation.py` mutates fail-closed compiler guards one at a time and requires negative tests to kill every mutant.
4. **Line-Locked TCB Accounting**:
   Every C file and every Lean file using `unsafe` (such as `Main.lean`'s frontend initializer hook or negative test fixtures) is line-locked in [`TRUSTED.md`](../TRUSTED.md) and checked by `lean-native lint`.

---

## 2. Semantic Contracts Across the Pipeline

| Layer | Formal Model | Semantic Relation & Scope | Key Theorems / Modules |
| :--- | :--- | :--- | :--- |
| **Stage 1: Kernel `Lean.Expr`** | `ExprDenote` (`ExprToLCNFContinuity.lean`), `lean4lean` bridge *(Wave Next-4)* | Fuel-bounded denotational evaluation of first-order kernel expressions + compile-time `Elab.process` lock against `LCNFIngest` output. | `sipRoundV1_kernel_expr_to_x86_bytes_end_to_end` (+ 10 negative expression/instance mutants). |
| **Stage 2: Pure & Impure `LCNF`** | `MonoEval` + `PerceusCert` *(Wave Next-3)*, `LCNFEval` (`LeanNative/Semantics/LCNFEval.lean`) | Operational evaluation of `.mono` value trees and `.impure` explicit-RC `LCNF`, validated by `IngestCert.validateDecl`. | `ingest_validated_unique`, `ingest_sound_final`, `lcnf_pipeline_emit_llvm_sim_fn`. |
| **Stage 3: `LNIR0` & Passes** | `OmniEval` (~110 LOC) & `ValTree` `RefinesOn` | Big-step omni-semantics: if source terminates under `OmniEval` for postcondition `Q`, optimized code produces an observationally related result satisfying `Q` (under `pipeOwnAdm` & oracle laws). | `optimizeModule_modRefinesOn_own`, `landDagModule_refinesOn`, `AiPccJoinProofs`. |
| **Stage 4: `LLVMAst` Lowering & Emission** | `LLVMAst.Eval` (`execFn`, `ByteMem`, `HeapMemS`), `PP`/`Parse` | Simulation from `LNIR0` `OmniEval` to `LLVMAst.execFn` over parsed `.lnir.ll` text, including `zeroext`/`signext` attributes and parsed `<lean/lean.h>` core runtime shim IR (`sipRoundV1Boxed` currently conditional on `ObjShims oracle` at `L2`; full `parseModule coreRuntimeShimsLL` discharge to `L3` in Wave Next-3). | `pipeline_emit_llvm_sim_fn`, `ppModule_roundtrip`, `pipeline_lower_sim_fn_obj_calls_mem`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`. |
| **Stage 5: Target ISA & GPU Semantics** | `X86Machine`, `Arm64` (`LNSym`), `RV32` (`Official Sail`), `CUDA.Eval` + `Lachesis` (2-lane CTA `Exchange`/`DropBar` + `drf_cta_serial_equivalence`), `AMDGCNMachine` *(Wave Next-2)*, `Metal.Eval`, `SPIRV.Eval` *(Wave Next-5)* | Translation validation & bisimulation from `LLVMAst` / GPU ASTs to decoded machine/ELF/`.spv` execution and CTA barrier-safety models. | `x86_sipRoundV1_llvm_to_elf_bytes_correct`, `RV32EmitSailBridge`, `LachesisBridge` (`exchange_safe`, `exchange_serial`, `drop_unsafe`). |

### Important Scope Boundaries (Never Implicit)
- **Partial-correctness direction**: `OmniEval`-to-`execFn` theorems guarantee that *terminating, non-stuck* source runs satisfy the target postcondition given sufficient fuel; they do **not** claim divergence equivalence on infinite loops.
- **Single-threaded RC domain**: `OmniEval` and `HeapMemS` model single-threaded positive reference counts (`m_rc >= 1`), not concurrent negative `m_rc < 0` atomic transitions.
- **Parallel schedule trust boundary (`G10`, proposed)**: [`ADR-0004`](DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md) keeps every pure-kernel theorem single-threaded and partitions the work into five rows: (1) **compiler-owned pure-kernel obligations (`L2`)**: `chunkBounds` construction (`q = n / W`, `r = n % W`), complete ordered coverage, pairwise disjointness, single `init` application, dependency legality, lowered `@[gpu_kernel]` artifact correspondence, and static pure-scalar admission excluding shared mutable `HeapObj` captures (borrowed `ByteArray` slices are excluded in the initial scalar fragment; any future buffer-backed parallel kernel must retain the backing `ByteArray` via parent-side `lean_inc_ref` before dispatch, pass strictly read-only `const` slice views to workers with zero worker RC calls, and release via parent-side `lean_dec_ref` strictly after `pthread_join` / barrier synchronization); (2) **CPU runtime implementation assumption (`L1` differential testing)**: faithful C execution of compiler-emitted `[lo, hi)` bounds into disjoint per-worker slots, with no C-to-Lean formal refinement; (3) **CPU runtime / OS TCB**: POSIX `pthread` thread creation/join, atomic worker-team reservation (serializing nested calls inline to prevent oversubscription), and release/acquire memory publication; (4) **GPU host-runtime & device-driver TCB (`L1` differential/hardware receipts + TCB)**: host/device buffer allocation, H2D/D2H DMA transfers, launch dimension marshaling, driver/API calls (`cuLaunchKernel`, `hipModuleLaunchKernel`, `vkCmdDispatch`, Metal command buffers), device synchronization, and physical GPU execution remain outside the pure-kernel schedule theorem; (5) fail-closed sequential `LNIR0` fallback. Rows (2), (3), and (4) are documented here and in [`TRUSTED.md`](../TRUSTED.md) as their tasks land; they are never counted as pure-kernel proofs. Only exact schedule legality (`checkScheduleLegal`) is in initial `G10` scope; approximate legality (`checkApproxScheduleLegal` + `ApproxContract` + `ErrorRel`) is deferred. Extraction is contractually the semantic correspondence `extract code = some df -> ValRel env dfEnv -> SourceEval code env = ResultRel (Dataflow.evalPlan df dfEnv)`, not merely a `reify` roundtrip.
- **Premise transparency**: Conditional theorems (`pipeEmitFnOK`, `HInv`, `HeapMemS`, `ObjShims`, `ExtOwnSig`, `DRF`) are always reported with their explicit hypotheses; only concrete workload instantiations that discharge every premise count toward **composed workload coverage**.

---

## 3. Target Hardware Assurance Matrix (`G3`)

For every target backend, `observatory/collect_observatory.py` *(active `M1` Observatory track in `ROADMAP.md` Section 1)* and `registry/coverage/` track **eight distinct assurance dimensions**: simulator pass or instruction-subset membership is never conflated with verified hardware execution:

1. **Implemented lowering**: AST/code emission exists in `LeanNative*`.
2. **Successful compilation**: External assembler/compiler (`clang`, `ptxas`, `metal`, etc.) accepts emitted output.
3. **Simulator / interpreter execution**: Pure Lean operational evaluator executes lowered programs.
4. **Actual hardware execution**: Executed on physical CPU/GPU/MCU hardware with recorded device receipt.
5. **Differential testing**: Multi-input vector comparison (`FastCheck` / host reference vs. target output).
6. **Formal semantic evidence**: Kernel-checked lowering refinement or weak-memory safety theorem.
7. **Binary / artifact validation**: Lossless text/binary parser roundtrip or ELF/`.hsaco`/`.spv` machine-code translation validation.
8. **Remaining external assumptions**: Explicit TCB components still trusted at runtime (e.g., `clang` outside ELF-TV cones, `ptxas`, GPU driver, OS/hardware).

---

## 4. Verification Coverage Denominators (`G5` Non-Inflation Policy)

`observatory/` reports four orthogonal coverage dimensions with explicit denominators and pinned git revisions:

1. **Declaration Eligibility Census (`declaration_census`)**:
   Fraction of declarations in a pinned corpus (e.g., `lean-sys`, `lean-ui`, `SipRound`) accepted by `LCNFIngest` / `backend-plan`. *Measures syntactic/fragment support only, not proof coverage.*
2. **Stage Contract Coverage (`stage_contracts`)**:
   Per-stage (`front`, `lcnf` (`NEVER_VERIFIED_FRONTEND`), `ingest`, `opt`, `cone`, `lower`, `heap`, `attrs`, `print`, `object`) assurance tier (`L0`–`L4` in `verification/continuity/report.py`), listing proved theorems and unresolved premises.
3. **Whole-Module vs. Sub-Cone Closure (`whole_module`)**:
   Whether an executable builds with `--backend=lnir` (`fallback_decls = []`, zero stock `EmitC` fallback) vs. `--backend=hybrid` (`proved_decls` + explained/unexplained `fallback_decls`).
4. **Semantically Composed Workload Coverage (`composed_workloads`)**:
   End-to-end workloads (such as scalar `sipRoundV1` and `inc64`) where a single kernel-checked theorem chain connects the source representation all the way to parsed emitted LLVM IR or decoded ISA bytes with **all intermediate premises discharged** on the concrete program (whereas conditional theorems such as `sipRoundV1Boxed_emitted_llvm_bytemem_correct`, which retains an `ObjShims oracle` hypothesis until Wave Next-3 lands, are classified explicitly as conditional `L2` rather than unconditional end-to-end closure).

> **Strict Anti-Inflation Rule**: Never add or average percentages across compiler stages to estimate end-to-end verification, and never use file count, theorem count, or proof LOC as the primary metric of semantic coverage.

---

## Explicitly Open Verification Obligations

The following obligations are recorded as open and are not claimed as verified on `main`:

- **Divergence equivalence and stuck/failing runs**: `OmniEval`-to-`execFn` and pass-soundness theorems assume a terminating, non-stuck source evaluation; preservation on diverging, stuck, or failing runs remains open.
- **Parallel execution (`G10`, Slice 1 `#288` landed, compiler integration active)**: Vertical Slice 1 ([#288](https://github.com/lfglabs-dev/lean-native/pull/288), `4ceb837`) proved pure-kernel `checkedSound` (`ScheduleSoundness.lean`, 15 theorems) for `parChunked` reductions over `LeanNative.Dataflow`, while `ExprDenote`/`OmniEval` extraction correspondence (`TASK-G10-001`), the `pthread` worker pool and OS memory-model assumptions, GPU host-runtime launch/transfers/sync, and multi-target compiler-pipeline lowering remain outside pure-kernel proofs as tracked in [`registry/coverage/COV-G10-SCHEDULE.json`](../registry/coverage/COV-G10-SCHEDULE.json).
- **Stage gaps**: `front` and `lcnf` remain `L0` for general Lean source, and stock `EmitC` / `clang -O3` outside ELF-validated cones remain trusted per [`TRUSTED.md`](../TRUSTED.md).

---

## 5. Reproduction Commands

```bash
# 1. Continuity & L3/L4 TCB ratchet check (offline, <2s)
python3 -B verification/continuity/test_report.py
python3 -B verification/continuity/report.py --require-l3

# 2. External ABI & formal bridge pin synchronization
python3 scripts/check_runtime_abi_sync.py --self-test && python3 scripts/check_runtime_abi_sync.py
python3 scripts/check_lean_mlir_bridge_sync.py --self-test && python3 scripts/check_lean_mlir_bridge_sync.py
python3 scripts/check_lnsym_bridge_sync.py --self-test && python3 scripts/check_lnsym_bridge_sync.py
python3 scripts/check_sail_riscv_bridge_sync.py --self-test && python3 scripts/check_sail_riscv_bridge_sync.py
python3 scripts/check_lachesis_bridge_sync.py --self-test && python3 scripts/check_lachesis_bridge_sync.py

# 3. Kernel build, AxiomAudit + ConstantInfo cone walk, linter, and anti-vacuity spec audit
LEAN_NUM_THREADS=2 lake build LeanNative lean-native LeanNativeProofs LeanNativeTests
./.lake/build/bin/lean-native lint
turbo-lean audit-spec --config turbo-lean.toml --no-daemon --no-telemetry LeanNative
```
