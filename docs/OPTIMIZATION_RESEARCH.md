# Autonomous Optimization Discovery, Evaluation & Registry Lifecycle (`G8`, `G9`, `G10`)

`lean-native` separates **creative optimization discovery** (untrusted) from **mathematical verification, empirical measurement, and governed promotion** (trusted/audited).

---

## 1. The Seven-Stage Optimization Lifecycle

Every candidate optimization traverses seven explicit stages:

```mermaid
flowchart LR
    S1["1. Observed Bottleneck\nProfiler / IR Diff / Census"]
    S2["2. Frozen Research Task\nregistry/tasks/TASK-*.json"]
    S3["3. Untrusted Candidate\nAgent / Human / Search"]
    S4["4. Independent Semantic Check\nFastCheck + Kernel Proof / Gate"]
    S5["5. Independent Benchmark\nN >= 11 A/A + A/B >= 2x Noise"]
    S6["6. Governance Quorum\n3-Model Review + CI Gates"]
    S7A["7a. Production Promotion\nMerged & Enabled"]
    S7B["7b. Retained Research Result\nRejected / Documented in Registry"]

    S1 --> S2 --> S3 --> S4 --> S5 --> S6
    S4 -->|"Fails FastCheck or Proof"| S7B
    S5 -->|"Gain < 2x A/A Noise"| S7B
    S6 -->|"Approved & Worth Complexity"| S7A
    S6 -->|"Correct but Low ROI"| S7B
```

### Stage Invariants
1. **No Self-Approval**: A candidate generator cannot edit its frozen semantic contract, weaken `AxiomAudit.lean`, relax `benchmarkGate`, or modify `turbo-lean.toml` acceptance thresholds. For `G10` schedules, the generator may only emit a `Schedule` + `HardwareProfile` witness; it cannot edit the `checkScheduleLegal` checker, the dataflow law instances, or the runtime chunk bounds.
2. **Fast Refutation Before Expensive Proof (`FastCheck`)**: Scalar/cone candidates run `<1 ms` SplitMix64 + boundary + polytope differential sampling (`./.lake/build/bin/lean-native fast-check`) before spending benchmark or kernel-proof compute.
3. **Separate Correctness from Profitability**:
   - **Fast + Unproved**: Never promoted as verified.
   - **Proved + Unprofitable (`ab_gain_permille < 2 * aa_spread_permille`)**: Recorded honestly in `registry/candidates/` as `rejected_retained` (preserving negative research knowledge without adding dead complexity to the default pass pipeline).
   - **Proved + Reproducibly Profitable + Maintainable**: Promoted to production after passing CI and governance review, always behind a total fallback (`CertifiedGate.withFallback` or total pass proof).

---

## 2. Supported Optimization Families (`G2`)

| Family | Verification Mechanism | Production Entry Point | Example |
| :--- | :--- | :--- | :--- |
| **`egraph_dag`** | `CongruenceDag` two-polarity (`eqExact`/`refines`) $O(\|E\|)$ trace checker + `landDagModule_refinesOn` (`0 bv_decide`) | `LeanNative/Transform/DagLand.lean` | `add_zero`, `band_idem`, `xor_self`, `xor_cancel`, `CtxFact` `band_lowmask` / `shift_mask_elim` (`LN-G8-01`). |
| **`static_pass`** | Static `OmniEval` `RefinesOn` theorem composed into `optimizeModuleCore` | `LeanNative/Transform/{InlineCases,UnboxScalarTuple,PerceusReuse,WordPeephole}.lean` | Power-of-two mul/div/rem strength reduction, Perceus safe slot reuse (`LN-G2-03`). |
| **`aipcc_guard`** | Reduced-product `Tnum x WrappedInterval x StridedCong` WTO post-fixpoint checker + `RefinesOn.guard_intro` | `LeanNative/Analysis/{AiPcc,AiPccJoin}.lean` | Redundant loop guard and shift-mask elimination across `jp`/`jmp`. |
| **`simd_f2`** | Unit-basis & $\mathbb{F}_2$-linear / bilinear evaluation (`0 bv_decide`) | `LeanNative/Certs/F2Simd.lean` | Wide 128/256-bit byte permutes and carryless multiplies (`LN-G3-06`). |
| **`csimp_replacement`** | Pure-kernel function equality `@fRef = @fOpt` (`only [propext, Classical.choice, Quot.sound]`) | `@[csimp]` or internal compiler helper fusion | `xxh64Slice_csimp` (`1.98x`), `JsonTape` SWAR (`1.38x`), `sdfRoundedRect16_csimp` (`1.61x`), `LLVMAst.PP` fusion (`LN-G8-02`). |
| **`dataflow_schedule`** *(proposed, `G10`)* | Untrusted `Schedule` + `HardwareProfile` checked by kernel-proved **exact** `checkScheduleLegal` (`checkScheduleLegal df facts sched = true -> Dataflow.execute df facts sched = Dataflow.evalPlan df`) under explicit `MonoidLaw`/`AssocLaw`/`HomomorphismLaw` facts, wired through `CertifiedGate.withFallback` ([`ADR-0004`](DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md)) | `LeanNative/Dataflow/**` (planned, `TASK-G10-001`/`TASK-G10-002`) | Chunked parallel reduction of an associative `UInt64` monoid (ordered contiguous chunks need `AssocLaw` only; unordered or strided combines need a commutativity fact). IEEE-754 `Float.add` reassociation, `UInt64.sub`, and associative-but-noncommutative unordered combines are rejected and fall back to sequential `LNIR0`. Approximate legality (`checkApproxScheduleLegal` + `ApproxContract` + `ErrorRel` with an approximate-digest benchmark contract) is deferred beyond the initial exact slices. |

### Schedule Search Space (`G10`, proposed)

Schedule synthesis is a second, orthogonal search space beside algebraic rewrite discovery. An untrusted planner proposes a `Schedule` (chunk partition, task order, tile shape, target backend, worker count `W`) plus a `HardwareProfile` cost model witness for a dataflow extracted from an unannotated pure kernel. The search is only as broad as the declared laws allow:

- **What is searched**: decomposition shape (`fold`/`map`/`scan`/`reduce` regions), chunk count and chunk granularity, per-target vector lane width (`SimdChoose.chooseLanes` over `HardwareProfile`), worker count `W = 1..16`, and target selection (sequential `LNIR0`, portable SIMD via `F2Simd`/`SimdChoose`, multicore CPU chunks, `@[gpu_kernel]`).
- **What gates acceptance**: the kernel-proved **exact** `checkScheduleLegal` gate (`checkScheduleLegal df facts sched = true -> Dataflow.execute df facts sched = Dataflow.evalPlan df`), which only accepts reorderings justified by explicit `MonoidLaw`/`AssocLaw`/`HomomorphismLaw` facts and is compatible with exact-digest benchmark promotion. Associativity `(a * b) * c = a * (b * c)` is sufficient for ordered contiguous chunk reductions (`parChunked` / `treeReduce` with an index-ordered slot combine, e.g. 2x2 matrix multiplication mod `2^64`); commutativity is required only for unordered or strided accumulation. Operations without such a fact (`UInt64.sub`, IEEE-754 `Float.add`, mutable/non-associative folds) are rejected. A future **approximate** legality gate (`checkApproxScheduleLegal df approxContract sched = true -> ErrorRel approxContract (executeApprox df sched) (evalPlan df)`) with an explicit `ApproxContract` error bound and its own approximate-digest benchmark contract is deferred beyond the initial exact `G10` slices; no approximate schedule may be promoted under an exact-digest gate.
- **What is never searched**: the meaning of a kernel. Schedule selection cannot change `Dataflow.evalPlan`; a rejected, illegal, or unprofitable schedule falls back to the unchanged sequential `LNIR0` and adds no TCB.
- **What is measured**: each accepted schedule enters the same seven-stage lifecycle and `N >= 11` interleaved benchmark protocol, sweeping `W = 1..16` and input size, and recording the automatic sequential fallback threshold and compile-time cost separately (see [`BENCHMARKING.md`](BENCHMARKING.md)). `TASK-G10-001` is extraction-only and carries no positive `ab_gain_permille` gate; runtime speedup gates belong to the scheduled and parallel tasks `TASK-G10-002`/`TASK-G10-003`.

---

## 3. Transparent Task Prioritization Model (`G9`)

Every optimization (`registry/optimizations/*.json`, `lean-native.optimization.v1`) and candidate (`registry/candidates/*.json`, `lean-native.candidate_record.v1`) separates **unverified hypotheses** (`expected_impact_hypothesis` / `hypothesis_expected_impact`) from **measured results** (`measured_results` referencing `BENCH-*` receipts), while every research task (`registry/tasks/*.json`, `lean-native.research_task.v1`) records only pre-implementation `priority_model` factors (never embedding unverified speedup claims as measurements) and computes a deterministic priority score pinned by `registry/validate_registry.py`:

$$\text{priority\_score} = \text{confidence\_0\_1} \times \frac{P + F + V + S + M}{5}$$

where each factor is scored on an explicit integer `1..5` scale:
- $P$ (`measured_potential_1_5`): bottleneck share or upper-bound speedup from profiling / IR inspection.
- $F$ (`workload_frequency_1_5`): how broadly the pattern recurs across real Lean workloads.
- $V$ (`verification_tractability_1_5`): availability of an existing pure-kernel proof or certificate mechanism (`5` = plugs directly into `CongruenceDag` / `@eq` / `WordPeephole`).
- $S$ (`implementation_simplicity_1_5`): inverse LOC / architectural surface (`5` = `< 150` LOC in 1–2 disjoint files).
- $M$ (`maintenance_low_burden_1_5`): long-term maintenance cost (`5` = zero new IR constructors, zero TCB delta). `G10` schedule tasks keep `LNIR0.Code` at 13 constructors and price the runtime `pthread` pool and memory-model assumption explicitly.
- $\text{confidence\_0\_1} \in (0.0, 1.0]$: empirical grounding of the bottleneck (`>= 0.8` when backed by a measured baseline profile; `<= 0.5` for unprofiled hypotheses; `0` is rejected so every task records explicit rationale).

---

## 4. Inspecting & Validating the Registry

```bash
# Run schema, path-disjointness, priority-formula, and mutant self-tests
python3 registry/validate_registry.py --self-test

# Validate all committed optimizations, workloads, tasks, and candidate records
python3 registry/validate_registry.py --check-index
```
