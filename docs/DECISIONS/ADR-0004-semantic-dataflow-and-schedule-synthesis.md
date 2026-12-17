# ADR-0004: Verified Semantic Dataflow, Schedule Synthesis & Mixed Sequential/Parallel Execution

- **Status**: Accepted (proposed contribution track; see [`docs/ROADMAP_V4.md`](../ROADMAP_V4.md) Workstream `G10`)
- **Date**: 2026-12-17
- **Context**: `lean-native` today lowers `Lean.Expr` / `LCNF` / `LNIR0` to `LLVMAst` and then to scalar or portable-vector CPU code, and to opt-in GPU targets only through explicit `@[gpu_kernel]` maps. Every `LNIR0` loop is a `jp`-loop with a single-iteration body and an explicit back-edge `jmp`; the compiler never reasons about what a loop *computes* independently of the order in which it executes, so it cannot parallelize across cores, split a loop into cache tiles, or automatically switch to a SIMD or GPU schedule without a hand-written lowering. At the same time, the project's non-negotiable discipline is: untrusted discovery, independently kernel-checked correctness (`0 sorry`, `0 bv_decide`, `only [propext, Classical.choice, Quot.sound]`), fail-closed fallback, and a fixed 13-constructor `LNIR0.Code`.

## Decision

### 1. Separate *What* a kernel computes from *How* it is scheduled from *How* it executes (three-way split)

| Layer | Owner | Trusted? | What it owns |
| :--- | :--- | :---: | :--- |
| **What** (pure semantics) | `LeanNative.Dataflow` | Trusted (pure Lean `def`, proved in `LeanNativeProofs`) | A pure **Semantic Dataflow IR** extracted from *unannotated* pure Lean `Expr` / `MonoCode` / `LNIR0` `jp`-loops **before** sequentialization. Nodes are pure computations over scalar/aggregate values; edges are data dependencies; loops become `fold`/`map`/`scan`/`reduce` regions parameterized by *symbolic* algebraic facts, never by a schedule. |
| **How scheduled** | Untrusted producer + `checkScheduleLegal` kernel checker | Producer untrusted; checker trusted | An untrusted planner emits a `Schedule` (chunking, task order, tile shape, target backend, worker count `W`) plus a `HardwareProfile` cost model witness. A small kernel-proved gate `checkScheduleLegal` verifies the witness against the dataflow's dependency graph and declared algebraic facts; it is wired through `CertifiedGate.withFallback`, so a rejected or unprofitable schedule returns the original sequential `LNIR0` unchanged. |
| **How executed** | `lean-native`-owned runtime & backends | Line-locked in [`TRUSTED.md`](../../TRUSTED.md) | Chunk partitioning is owned by the compiler, not the planner. A bounded POSIX `pthread` worker pool in `runtime/lean_native_rt.c` executes independent chunks and **prevents nested oversubscription** (a worker never spawns a nested pool; nested regions serialize on the current worker). Lowering targets sequential `LNIR0`, portable SIMD (`F2Simd` / `SimdChoose`), multicore CPU chunks, and `@[gpu_kernel]` backends from the same verified schedule. `LNIR0.Code` stays **fixed at 13 constructors**. |

The key invariant is that **no schedule can change the meaning of a verified kernel**. The dataflow's algebraic facts (`MonoidLaw`, `AssocLaw`, `HomomorphismLaw`) are explicit `Prop`s carrying kernel-checked proofs when they are user-supplied (for example `LeanNative.Dataflow.Law.monoid UInt64.add`), and the schedule checker only trusts those laws. Non-associative operations such as `UInt64.sub` or `Float.add` have no `AssocLaw` instance, so reordering or chunking across them is rejected by `checkScheduleLegal` unless the user supplies an explicit `ApproxContract` whose error bound is recorded in the certificate and discharged by a pure-kernel theorem.

### 2. Why this is a distinct layer rather than a new pass

A `LNIR0 -> LNIR0` pass must preserve `OmniEval` evaluation order step by step. A parallel schedule intentionally changes evaluation order, so its correctness cannot be a `RefinesOn` theorem over the sequential big-step relation alone. Instead `LeanNative.Dataflow` provides a *detached* pure semantics (`Dataflow.eval : DF -> Env -> Val`) with the theorem `Dataflow.eval_schedule : checkScheduleLegal df sched = true -> Dataflow.eval (execute df sched) = Dataflow.eval df` (under the declared laws), and a separate extraction theorem `Dataflow.extract_refines : extract code = some df -> OmniEval code a = OmniEval (reify df) a` connecting the dataflow back to the existing `LNIR0` semantics. Sequential `LNIR0` remains the default fallback `reify df` when no legal schedule is accepted, so the existing 13-constructor IR and its `OmniEval` theorems are untouched.

### 3. Prior art and what differentiates `lean-native`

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

- `G10` is an **additive** workstream: the default compilation path is unchanged until `TASK-G10-001` lands a kernel-proved vertical slice and passes the `N >= 11` benchmark gate.
- The POSIX `pthread` worker pool and its memory model (release/acquire on chunk results, no shared mutable Lean heap objects crossing chunk boundaries) are explicitly outside the kernel-checked proof and documented in [`docs/VERIFICATION.md`](../VERIFICATION.md) as runtime TCB assumptions.
- Float and non-associative operations cannot be parallelized without an explicit `ApproxContract`; reordering them without one is rejected by the checker (mutant-refuted).
- `registry/coverage/COV-G10-SCHEDULE.json` records the trust boundary from day one so future progress is never overstated.
