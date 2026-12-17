# ADR-0004: Verified Semantic Dataflow, Schedule Synthesis & Mixed Sequential/Parallel Execution

- **Status**: Accepted / Active (Architecture Amendment for Workstream G10; Vertical Slice 1 landed in [#288](https://github.com/lfglabs-dev/lean-native/pull/288) at `4ceb837`; remaining integration tracked under `LN-G10-01`..`LN-G10-05`)
- **Date**: 2026-12-17
- **Context**: `lean-native` currently lowers `Lean.Expr` / `LCNF` / `LNIR0` to `LLVMAst` and then to scalar or portable-vector CPU code, and to opt-in GPU targets only through explicit `@[gpu_kernel]` maps. Every `LNIR0` loop is a `jp`-loop with a single-iteration body and an explicit back-edge `jmp`; the compiler does not reason about what a loop computes independently of the order in which it executes, so it cannot parallelize across cores, split a loop into cache tiles, or switch to a SIMD or GPU schedule without a hand-written lowering. At the same time, the project's non-negotiable discipline is: untrusted discovery, independently kernel-checked correctness (`0 sorry`, `0 bv_decide`, `only [propext, Classical.choice, Quot.sound]`), fail-closed fallback, and a fixed 13-constructor `LNIR0.Code`.

## Decision

### 1. Separate *What* a kernel computes from *How* it is scheduled from *How* it executes (three-way split)

| Layer | Owner | Trusted? | What it owns |
| :--- | :--- | :---: | :--- |
| **What** (pure semantics) | `LeanNative.Dataflow` | Trusted (pure Lean `def`, proved in `LeanNativeProofs`) | A pure **Semantic Dataflow IR** extracted from *unannotated* pure Lean `Expr` / `MonoCode` / `LNIR0` `jp`-loops **before** sequentialization. Nodes are pure computations over scalar/aggregate values; edges are data dependencies; loops become `fold`/`map`/`scan`/`reduce` regions parameterized by *symbolic* algebraic facts, never by a schedule. |
| **How scheduled** | Untrusted producer + `checkScheduleLegal` kernel checker | Producer untrusted; checker trusted | An untrusted planner emits a `Schedule` (chunking, task order, tile shape, target backend, worker count `W`) plus a `HardwareProfile` cost model witness. A small kernel-proved gate `checkScheduleLegal` verifies the witness against the dataflow's dependency graph and declared algebraic facts; it is wired through `CertifiedGate.withFallback`, so a rejected or unprofitable schedule returns the original sequential `LNIR0` unchanged. |
| **How executed** | `lean-native`-owned runtime & backends | Line-locked in [`TRUSTED.md`](../../TRUSTED.md) | Chunk partitioning is owned by the compiler, not the planner. A bounded POSIX `pthread` worker pool in `runtime/lean_native_rt.c` executes independent chunks and **prevents nested oversubscription** (a worker never spawns a nested pool; nested regions serialize on the current worker). Lowering targets sequential `LNIR0`, portable SIMD (`F2Simd` / `SimdChoose`), multicore CPU chunks, and `@[gpu_kernel]` backends from the same verified schedule. `LNIR0.Code` stays **fixed at 13 constructors**. |

The key invariant is that **no legal schedule can change the meaning of a verified kernel**. The dataflow's algebraic facts (`MonoidLaw`, `AssocLaw`, `HomomorphismLaw`) are explicit `Prop`s carrying kernel-checked proofs when they are user-supplied (for example `LeanNative.Dataflow.Law.monoid UInt64.add`), and the schedule checker only trusts those laws. Non-associative operations such as `UInt64.sub` or `Float.add` have no `AssocLaw` instance, so reordering or chunking across them is rejected by exact `checkScheduleLegal`. Any future approximate schedule path must be gated separately by `checkApproxScheduleLegal`, which requires an explicit `ApproxContract` carrying a recorded error bound discharged by a pure-kernel theorem and an approximate-digest benchmark contract; it is deferred beyond the initial exact `G10` slices (see Section 4).

### 2. Extraction is a semantic correspondence, not a `reify` roundtrip

A `LNIR0 -> LNIR0` pass must preserve `OmniEval` evaluation order step by step. A parallel schedule intentionally changes evaluation order, so schedule correctness cannot be a `RefinesOn` theorem over the sequential big-step relation alone. Instead `LeanNative.Dataflow` is planned to provide a *detached* pure semantics (`Dataflow.eval : DF -> Env -> Val`, with `Dataflow.evalPlan df : Result`) and:

- **Extraction semantic correspondence** (`TASK-G10-001`): the admitted source evaluation (`ExprDenote.evalPureExpr` / `OmniEval` under the value-environment relation `ValRel`) is related directly to `Dataflow.evalPlan df`:

  ```text
  extract code = some df ->
    ValRel env dfEnv ->
    SourceEval code env = ResultRel (Dataflow.evalPlan df dfEnv)
  ```

  This is the primary extraction contract. It must hold by induction on the admitted fragment against the dataflow semantics, so any extractor mutant that drops a dependency edge or replicates an `init` seed violates `SourceEval = Dataflow.evalPlan` directly through a concrete `ResultRel` counterexample. A `reify df` roundtrip (`OmniEval (reify df) a` reproducing the source evaluation of the same dataflow) is only a secondary re-embedding lemma: it can at most show that `reify` faithfully renders the extracted plan back into sequential 13-constructor `LNIR0`; it cannot by itself catch an extractor that mis-identifies what the source computes, which is why it is not the extraction theorem.

- **Schedule soundness** (`TASK-G10-002`): the pure-kernel theorem `Dataflow.checkedSound` (equivalently `Dataflow.eval_schedule`) states that `checkScheduleLegal df facts sched = true` implies `Dataflow.execute df facts sched = Dataflow.evalPlan df`. Sequential `LNIR0` remains the default fallback `reify df` when no legal schedule is accepted, so the existing 13-constructor IR and its `OmniEval` theorems are untouched.

### 3. Exact vs Approximate schedule legality, and Associativity vs Commutativity

**Exact schedule legality** is the only legality gate in the initial `G10` scope:

```text
checkScheduleLegal df facts sched = true ->
  Dataflow.execute df facts sched = Dataflow.evalPlan df
```

It is compatible with exact-digest benchmark promotion (`error_count = 0`, identical `work_units` and bit-exact `digest`). IEEE-754 `Float.add` reassociation is **rejected** by `checkScheduleLegal`: floating-point addition is neither exact-associative nor exact-identity under rounding, so there is no `AssocLaw` instance for it and a chunked or reordered float reduction fails the gate and falls back to sequential `LNIR0`.

**Approximate schedule legality** is a separate, deferred contract for future slices:

```text
checkApproxScheduleLegal df approxContract sched = true ->
  ErrorRel approxContract (Dataflow.executeApprox df sched) (Dataflow.evalPlan df)
```

It requires an explicit `ApproxContract` value recording the operation, the rounding/error mode, and a kernel-checked error bound, plus an explicit approximate-digest benchmark contract (a declared tolerance and a differential harness that distinguishes exact and approximate digests). Nothing in the initial exact `G10` slices admits an approximate schedule, and no approximate schedule may be promoted under an exact-digest gate.

**Associativity vs commutativity** are distinct obligations:

- **Associativity** `(a * b) * c = a * (b * c)` (plus an identity for the seed) is sufficient for ordered contiguous chunk reductions such as `parChunked` and `treeReduce`, where each chunk reduces contiguous indices in order and worker slots are combined in index order. For example, 2x2 matrix multiplication modulo `2^64` is associative but not commutative, and a contiguous chunked reduction with an index-ordered slot combine is legal under `AssocLaw` alone.
- **Commutativity** is required only for unordered or strided accumulation, where results from different workers are combined in an unspecified or index-permuted order.

A rejection mutant for this distinction is an associative-but-noncommutative operator scheduled with an unordered or strided combine: the checker rejects the unordered schedule (no `CommLaw` fact), while it accepts the ordered contiguous chunk schedule under `AssocLaw` alone. A second mutant, `Float.add` under exact chunking, is rejected outright by `checkScheduleLegal`.

### 4. Compiler vs Runtime partition, borrowed-buffer lifetime, and GPU host boundary (5 rows)

| Row | Owner | Tier | Obligation |
| :--- | :--- | :---: | :--- |
| **1. Compiler-owned pure-kernel obligations** | `LeanNative.Dataflow` / `checkScheduleLegal` / pure-kernel proofs | `L2` | `chunkBounds` construction (`q = n / W`, `r = n % W` with the first `r` chunks of width `q + 1` and the rest `q`), complete ordered coverage (`chunkCoverage`), pairwise disjointness of chunks, single `init` application (`foldSeed`, `chunkFold`), dependency legality against the dataflow graph, lowered `@[gpu_kernel]` artifact correspondence (`CUDA` PTX, `Metal` MSL, binary `SPIR-V` `.spv`, `AMDGPU` LLVM/`.hsaco`), and static admission excluding shared mutable `HeapObj` captures. **Borrowed-slice & RC lifetime contract**: the initial admitted `G10` fragment operates over pure `UInt64` scalar range computations and **excludes borrowed `ByteArray` or heap-backed slices** (`0` `lean_object*` pointers cross worker boundaries). When read-only buffer-backed kernels are admitted in a later slice, lifetime safety requires an unconditionally balanced four-part rule: (a) **mandatory parent-owned pre-dispatch retention** (`lean_inc_ref` on the backing `ByteArray` allocation on the calling thread *before* worker dispatch), (b) **strictly read-only worker slice views** (`const uint8_t*` / `const uint64_t*` data pointer + byte/element length; workers never touch `m_rc` or invoke Lean RC/allocator shims), (c) **disjoint parent-allocated output slots**, and (d) **matching post-synchronization release** (`lean_dec_ref` on the calling thread strictly *after* `pthread_join` / barrier completion). |
| **2. CPU runtime implementation assumption** | `runtime/lean_native_rt.c` C worker pool | `L1` (differential testing) | Faithful C execution of the compiler-emitted `[lo, hi)` bounds into disjoint per-worker slots (and read-only `const` slice bounds once buffer kernels are admitted), checked by differential testing against the sequential reference. There is **no C-to-Lean formal refinement** of the emitted bounds; the C code is trusted to execute the emitted bounds verbatim. |
| **3. CPU runtime / OS TCB** | POSIX `pthread` + OS scheduler + memory model | TCB (documented) | POSIX `pthread` thread creation and join, atomic worker-team reservation (serializing nested calls inline to prevent oversubscription), and release/acquire memory publication of per-worker slots. These are runtime TCB assumptions documented in [`docs/VERIFICATION.md`](../VERIFICATION.md) and [`TRUSTED.md`](../../TRUSTED.md), never counted as pure-kernel proofs. |
| **4. GPU host-runtime & device-driver TCB** | Host GPU launch runtime + vendor driver/API + physical device | `L1` (differential / hardware receipts) + TCB | When a `checkScheduleLegal`-accepted schedule selects a GPU target (`TASK-G10-005`), pure-kernel `L2` theorems cover **schedule legality and lowered kernel AST/bytecode correspondence only**. Host-side and device-side buffer allocation/lifetime, host-to-device (H2D) and device-to-host (D2H) DMA transfers, launch grid/block marshaling, driver/API calls (`cuLaunchKernel`, `hipModuleLaunchKernel`, `vkCmdDispatch`, Metal command buffers), device synchronization, and physical GPU execution remain **outside the pure-kernel schedule theorem** in the external runtime/driver/hardware TCB and must be evidenced separately by `L1` differential or physical hardware execution receipts. |
| **5. Fallback and default path** | `CertifiedGate.withFallback` + sequential `LNIR0` | unchanged | Any rejected, illegal, or unprofitable schedule returns the unchanged verified sequential `LNIR0` (and emits no parallel or GPU dispatch); the default compilation path is untouched until the `TASK-G10-001` vertical slice lands and passes the `N >= 11` gate. |

### 5. Prior art and what differentiates `lean-native`

| System | Model | Trust model | Difference in `lean-native` `G10` |
| :--- | :--- | :--- | :--- |
| **Halide** | Algorithm / schedule separation in C++ | Unverified schedules; correctness rests on extensive randomized testing | Schedules are **independently kernel-checked** by `checkScheduleLegal`, not merely tested; illegal reorders fail closed to sequential code. |
| **TVM** | Schedule DSL + AutoTVM/Ansor cost models | Untrusted ML search; schedules assumed valid after lowering | Search stays untrusted as in TVM, but every accepted schedule carries a pure-Lean legality proof checked by the kernel and a `CertifiedGate` fallback. |
| **MLIR `linalg`/`scf`** | Structured ops + transformation passes | Compiler passes trusted; verifier checks IR well-formedness only | Verifier checks *schedule legality against algebraic laws*, not just types; proofs are in the Lean 4 kernel rather than compiler invariants. |
| **Futhark** | Purely functional data-parallel language; automatic size-invariant parallelization | Compiler trusted | We extract the dataflow from existing Lean code without a new language, and the extraction plus schedule legality are kernel-proved. |
| **Accelerate** | Embedded array language compiled to GPU/CPU with fusion | Compiler trusted | Same fusion idea, but laws are user-extensible Lean 4 proofs and execution may fall back to verified sequential `LNIR0`. |
| **Tiramisu** | Polyhedral schedules with explicit legality checks | C++ legality tests trusted | Legality is a Lean `Bool` checker with a kernel theorem; polyhedral-style tiling is a first-class schedule kind, not a hard-wired backend. |
| **Legion / StarPU** | Independent runtime task graphs with data-partitioning | Runtime and application trusted | Runtime partitioning stays in `lean_native_rt.c`, but the compiler owns the chunk bounds and the dataflow's disjointness theorem proves chunk independence; nested oversubscription is prevented by construction. |
| **XLA** | HLO + cost-model backend selection | Trusted compiler; numeric equivalence assumed | Backend choice is an untrusted `Schedule` target field that must pass the same kernel legality gate before `@[gpu_kernel]` lowering. |
| **Equality saturation** (egg / `CongruenceDag`) | Untrusted rewrite search + checked trace | Checked trace (`CongruenceDag` today) | We reuse the same untrusted-producer / kernel-checked-witness pattern for *schedules*, extending `CertifiedGate` from rewrites to dataflow execution plans. |
| **CompCert** | Verified sequential C compiler | Full TCB of a Coq proof | We are not a from-scratch verified compiler; we compose a kernel-proved legality checker with fail-closed fallback and keep the runtime pool explicitly TCB-documented. |

**What is unique to `lean-native`**: (a) user-extensible Lean 4 **proof-directed algebraic laws** (`MonoidLaw`, `AssocLaw`, `HomomorphismLaw`) that gate which reorderings are legal; (b) a **kernel-checked schedule legality gate** (`checkScheduleLegal`) wrapped in `CertifiedGate.withFallback` with a small witness budget; (c) **fail-closed sequential fallback** so that a missing law, illegal schedule, tiny input, or unprofitable cost-model witness always yields the unchanged verified sequential `LNIR0`, with zero TCB addition on the default path; and (d) heterogeneous lowering (scalar, SIMD, multicore, GPU) from one verified dataflow while keeping `LNIR0.Code` fixed at 13 constructors.

## Consequences

- `G10` is an **additive** workstream: Vertical Slice 1 ([#288](https://github.com/lfglabs-dev/lean-native/pull/288), `4ceb837`) landed standalone `LeanNative.Dataflow`, `checkedSound` (15 pure-kernel theorems in `AxiomAudit.lean`), and the 81-line `runtime/lean_native_par_rt.c` `sumOfSquares` 1..16-core demonstrator (`4.79x`), while keeping the default `lean-native build-exe` compilation pipeline unchanged until `LN-G10-01`..`LN-G10-05` complete full `ExprDenote`/`OmniEval` extraction correspondence and compiler-driver integration.
- The extraction contract is the semantic correspondence `SourceEval = Dataflow.evalPlan` under `ValRel`/`ResultRel`; the `reify df` roundtrip is a secondary re-embedding lemma only.
- Only exact schedule legality is in initial `G10` scope; approximate legality (`checkApproxScheduleLegal` with `ApproxContract` and `ErrorRel`) is deferred and requires its own approximate-digest benchmark contract.
- Associativity is sufficient for ordered contiguous chunk reductions; commutativity is required only for unordered or strided combines. IEEE-754 `Float.add` reassociation is rejected by `checkScheduleLegal`.
- The POSIX `pthread` worker pool, its release/acquire memory model, atomic worker-team reservation, and the faithful C execution of compiler-emitted bounds are explicitly outside the kernel-checked proof (`L1` differential testing plus documented runtime/OS TCB) and are recorded in [`docs/VERIFICATION.md`](../VERIFICATION.md) and [`TRUSTED.md`](../../TRUSTED.md) when `TASK-G10-003` lands. Borrowed `ByteArray` slices are excluded from the initial pure-scalar fragment and, when admitted in future buffer kernels, require parent-owned pre-dispatch `lean_inc_ref`, strictly read-only `const` worker slice views, and post-join `lean_dec_ref`.
- Likewise, for GPU schedule targets (`TASK-G10-005`), pure-kernel `L2` proofs cover schedule legality and lowered `@[gpu_kernel]` artifact correspondence only; host/device buffer management, H2D/D2H transfers, driver/API launch, device synchronization, and physical GPU execution remain outside the pure-kernel theorem (`L1` differential/hardware receipts plus external driver/hardware TCB).
- `registry/coverage/COV-G10-SCHEDULE.json` records this five-row trust boundary from day one so future progress is never overstated.
