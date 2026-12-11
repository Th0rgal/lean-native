<p align="center">
  <img src="logo.svg" alt="lean-native" width="96" />
</p>

# `lean-native`

Standalone, formally verified optimizing compiler backend for Lean 4 (`v4.36.0`).

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <b>lean-native</b> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <a href="https://github.com/Th0rgal/lean-ui">lean-ui</a>
</p>

## Where `lean-native` Fits (`Lake` vs. `turbo-lean` vs. `lean-native`)

| Tool | Role | Analogy |
| :--- | :--- | :--- |
| **`lake`** | Lean 4's package manager and build system: reads `lakefile.lean`, resolves dependencies, and invokes `lean`. | `cargo` |
| **[`turbo-lean`](https://github.com/Th0rgal/turbo-lean)** | Parallel build orchestrator, portable `.tlpack` CAS cache, persistent Zygote proof server, and PR/spec gate on top of Lake projects *(not a codegen compiler)*. | `sccache` / Bazel + proof daemon |
| **`lean-native`** *(this repo)* | Optimizing **compiler backend**: compiles and optimizes elaborated Lean `LCNF` down to native CPU binaries or accelerator/MCU targets. | LLVM / GCC backend for Lean 4 |

- **Replaces codegen, not Lake or Lean's elaborator**: `lake` (or `turbo-lean`) and stock `lean` still handle dependencies, type-checking, and elaborating `.lean → LCNF`. `lean-native` replaces Lean's default codegen (`IR → C → clang`) with a verified pipeline (`LCNF → LNIR0 → LLVMAst → clang`) or accelerator/freestanding lowering.
- **Works with both plain `lake` and `turbo-lean`**: Completely standalone — invoke directly on a Lake project (`--backend=lnir|lake-llvm|hybrid`), or plug optionally into `turbo-lean` as an external worker.
- **Zero Lake or Lean toolchain at runtime**: Compiled outputs ship as standalone native binaries or freestanding device/accelerator artifacts with no runtime dependency on Lake or Lean.

## Compilation Pipeline: `LCNF` → `LNIR0` → Targets

1. **What is `LCNF`, and who produces it?**
   `LCNF` (*Lean Compiler Normal Form*, `Lean.Compiler.LCNF`) is produced by the stock Lean 4 compiler (`lean`) after type-checking and erasing all proofs (`Prop`) and types. Every sub-expression is `let`-bound (A-Normal Form) and control flow is explicit (`cases`, join points `jp`/`jmp`). `lean-native` hooks in at `.impure` LCNF — right before Lean's stock C codegen, where boxing and reference counting are already explicit.
2. **Why `LNIR0` sits between `LCNF` and LLVM**:
   `lean-native` ingests `.impure` LCNF 1-to-1 (`0 partial`) into **`LNIR0`**, a clean-room 12-constructor ANF intermediate representation (`scalars`, `HeapObj`, `alloc`/`reuse`, `rcInc`/`rcDec`, `call`, `cases`, scoped `jp`/`jmp`, pre-mutation `guard cond fast refFallback`):
   - **Small, provable semantics**: Proving optimizations sound against `LNIR0`'s ~110-LOC big-step `OmniEval` semantics (`+ lnir_wp`) is vastly simpler than proving passes directly on raw LLVM IR.
   - **Optimize once, lower anywhere**: Passes and kernel-checked rewrite certificates optimize `LNIR0` once, then lower to verified `LLVMAst` (`clang` for CPU/DSP targets) or directly to opt-in accelerator and freestanding ASTs.

```text
Lean 4 source (.lean)
  └─► [stock `lean`]  Lean.Compiler.LCNF (.impure)
        └─► [lean-native]  LNIR0  (12-constructor clean-room ANF IR)
              ├─► Verified default passes (InlineCases, UnboxScalarTuple, PerceusReuse, WordPeephole)
              ├─► Formal proofs (`OmniEval` ~110 LOC + `lnir_wp` + `CutpointSim` + `RefinesOn.guard_intro`)
              ├─► Offline `lean-native optimize` (`@[csimp]` + `certs/` + `<1 ms` `FastCheck` + A/B receipts)
              └─► Target lowering:
                    ├─► Verified `LLVMAst` + `VeIRValidator` ──► clang ──► standalone CPU binary
                    │     (bisimulation bridges: `lean-mlir`, Arm64 `LNSym`, RV64 `sail-riscv-lean`)
                    └─► Opt-in targets: Metal 3.0 / CUDA PTX 8.0 / StableHLO (TPU) / Embedded MCU
```

Key TCB invariants:
- **Line-locked [`TRUSTED.md`](TRUSTED.md)**: `lean-native lint` enforces `0 sorryAx`, `0 native_decide` (`0 ofReduceBool`), `0 Lean.trustCompiler`, `0` replacement `twins`, strict Core layering, and exact line counts for every file in [`TRUSTED.md`](TRUSTED.md).
- **In-kernel axiom audit**: [`LeanNative/Proofs/AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) (`#verify_lean_native_axioms`) audits transitive axioms via `Lean.collectAxioms`.
- **Plain idiomatic Lean 4**: `autoImplicit := false`, zero external specification-wrapper dependencies.

## Modular Lake Targets (`lakefile.lean`)

Building `lean-native` itself uses `turbo-lean` on top of Lake (or stock `lake`). Only the core CPU compiler (`LeanNative` + `lean-native` CLI) is marked `@[default_target]`; the other 6 libraries are opt-in so a default build stays fast and skips proofs or GPU/MCU backends unless explicitly requested (`turbo-lean build LeanNativeMetal`, etc.):

| Target | Default | Purpose |
| :--- | :---: | :--- |
| `LeanNative` & `lean-native` | **Yes** (`@[default_target]`) | Clean CPU compiler core (`LNIR0`, `LCNFIngest`, default passes, `RuntimeAbi`, verified `LLVMLower`, `<1 ms` `FastCheck`, `twins`/`TRUSTED.md` linter, `--backend=lnir\|lake-llvm\|hybrid` linker). |
| `LeanNativeProofs` | Opt-in | `HeapAndPrim`, ~110-LOC `OmniEval`, `ValTree` observational `RefinesOn` & `RefinesOn.guard_intro`, `lnir_wp`, `LLVMAst` roundtrip & lowering proofs, two-sided mutants, and `#verify_lean_native_axioms`. |
| `LeanNativeTests` | Opt-in | Executable unit, `FastCheck`, `LLVMLower` roundtrip, 1-to-1 LCNF ingest, `twins`, and line-locked `TRUSTED.md` regression suite. |
| `LeanNativeMetal` | Opt-in | Apple Metal 3.0 AST, SIMT/memory-model evaluator, and kernel proofs. |
| `LeanNativeCUDA` | Opt-in | NVIDIA CUDA PTX 8.0 AST, SIMT/CTA-order evaluator, and kernel proofs. |
| `LeanNativeTPU` | Opt-in | OpenXLA StableHLO tensor IR, evaluator, and algebraic proofs. |
| `LeanNativeEmbedded` | Opt-in | Freestanding 32-bit MCU target specifications (`thumbv6m`, `thumbv8m.main`, `riscv32imac`). |

## Backend Modes (`--backend=lnir|lake-llvm|hybrid`)

| Mode | Behavior | Failure & Receipt Semantics |
| :--- | :--- | :--- |
| `--backend=lnir` | Verified `LCNF → LNIR0 → LLVMAst` native pipeline (default). | **Fail-closed** if any declaration in the closure falls outside native `LNIR0` (`fallback_decls = []`). |
| `--backend=lake-llvm` | Delegates cleanly to Lean 4's stock C/LLVM backend. | Compiles via stock `emitC` + `clang -O3`; records `proved_decls = []`, `compiled_decls = []`, `fully_proved_closure = false`. |
| `--backend=hybrid` | Compiles supported call-cones via verified `LNIR0 → LLVMAst` and delegates remaining declarations to stock Lake/LLVM via `objcopy --weaken-symbols` (verified by `nm`). | Emits a structured JSON receipt (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`). |

## Quickstart

Requires Lean `v4.36.0` (managed by `elan` via `lean-toolchain`), `clang` (>= 16) + `binutils` (`objcopy`, `nm`), and Python 3.11+.

```bash
# 1. Pre-warm local CAS & .lake/build from the rolling `turbo-lean-cache` Pre-Release, then build
turbo-lean cache pull
turbo-lean build
# (Stock fallback without turbo-lean: `LEAN_NUM_THREADS=2 lake build`)

# 2. Run mechanical TCB, TRUSTED.md line-lock, twins, and layering gates
./.lake/build/bin/lean-native lint

# 3. Run compiler self-tests, FastCheck filter, and verified LLVM emission
./.lake/build/bin/lean-native self-test
./.lake/build/bin/lean-native fast-check
./.lake/build/bin/lean-native emit-llvm

# 4. Run offline `lean-native optimize` (Wave 3 gate: FastCheck -> N >= 11 A/B benchmark -> @[csimp] + certs/).
#    First deletes the six previous-run artifacts (<Stem>Optimized.lean, certs/Certs/<Stem>Cert.lean,
#    certs/Certs.lean, certs/lakefile.lean, certs/lean-toolchain, certs/receipts.json); if any of them is a
#    directory or cannot be inspected, it fails without deleting any. It then fails with no receipts.json on
#    `--runs` < 11, ingestion failure, FastCheck refutation or a benchmark crash. Otherwise it writes a fresh
#    certs/receipts.json and emits certificates (exit 0) only when the benchmark wins (N >= 11, error_count = 0,
#    matching work units and digests, ab_gain_permille > 0 and >= 2 * aa_spread_permille); a gate failure
#    exits 1 with gate_reason in receipts.json, the expected outcome when the optimized build does not win.
./.lake/build/bin/lean-native optimize benchmarks/HotPolyBenchmark.lean --out-dir /tmp/lean-native-opt --runs 11 \
  || jq '{gate_passed, gate_reason, certified_cone_count}' /tmp/lean-native-opt/certs/receipts.json

# 5. Build formal proofs & test suite on demand
turbo-lean build LeanNativeProofs LeanNativeTests
# (Stock fallback: `LEAN_NUM_THREADS=2 lake build LeanNativeProofs LeanNativeTests`)

# 6. Build opt-in accelerator / embedded targets on demand
turbo-lean build LeanNativeMetal LeanNativeCUDA LeanNativeTPU LeanNativeEmbedded

# 7. Verify C runtime ABI & external ISA/IR bridge synchronization
python3 scripts/check_runtime_abi_sync.py
python3 scripts/check_lean_mlir_bridge_sync.py
python3 scripts/check_lnsym_bridge_sync.py
python3 scripts/check_sail_riscv_bridge_sync.py
```

## What is proven / what is trusted

This section states exactly what the Lean kernel has checked about the compiler pipeline, and what is still trusted. Its theorems are registered in the in-kernel axiom audit (`LeanNative/Proofs/AxiomAudit.lean`), which checks that each depends only on `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`, `native_decide` or new axiom. [`TRUSTED.md`](TRUSTED.md) is unchanged by this section.

### The end-to-end theorem (optimizer + LLVM lowering)

`LeanNative.Proofs.Lowering.LowerSim.pipeline_lower_sim` (`LeanNative/Proofs/Lowering/PipeLower.lean`). Hypotheses:

- the oracle hypotheses on the extern-call oracle `ext`: `ExtRename` (address-insensitive), `ExtNorm` (returns normalized words), `ExtOwnSig extSig ext` (respects the declared ownership signature) and `ExternDet` (deterministic);
- the **checked Boolean** `pipeLowerOK extSig m S = true`;
- for the run: admission `pipeOwnAdm`, `ObsClosed roots Q`, `bindParamList`, `ArgsLL`, `ArgsNorm`.

Conclusion. `lowerModuleFrag (optimizeModule m).1 = some ll`, and for every `fn ∈ S` whose source declaration terminates under the `LNIR0` big-step semantics `OmniEval` with postcondition `Q`, the lowered **optimized** function, run by the `LLVMAst` interpreter `execFn` with at least `4097·|topo| + 4096` fuel, returns `lv`. `lv` is related by `ValLL` to some `LNIR0` value `v` with `Q v h`, and the LLVM type matches the declared return type.

- `pipeLowerOK` is one decidable Boolean. It conjoins `pipeOwnOK` on the source module (the optimizer's ownership fragment: `NamesNodup`, `ownClosed` before and after inline/unbox, `ReuseFree` after inlining), `callModOK` on the **optimized** module, and the success of `lowerModuleFrag` on it. It evaluates the actual optimizer, so no property of the optimizer's output is assumed.
- The optimizer half is `LeanNative.Proofs.Passes.InlOwn.optimizeModule_modRefinesOn_own` (`InlComp.lean`): `optimizeModule` (`InlineCases → UnboxScalarTuple → PerceusReuse → WordPeephole`) refines the source per declaration in `S`, for the observation predicate `Q` itself.
- The lowering half is `LeanNative.Proofs.Lowering.LowerSim.lower_sim_call_closed` (`LowerCallMod.lean`): every `OmniEval` run of a declaration of a `callModOK` module is matched by the lowered LLVM function.
- It is a **total-correctness transfer**. If the source run terminates with `Q`, the LLVM run terminates and returns. It says nothing about source runs that diverge or get stuck.
- **Per declaration**: `pipeline_lower_sim_fn` / `pipeline_lower_sim_decl` (`PipeLowerDecl.lean`) give the same guarantee for one declaration `fn`, with the checked Boolean `pipeLowerFnOK extSig m S fn`. The LLVM output is the lowering of the optimized module **restricted to the callee closure of `fn`**.
- **Non-vacuity**: `callWit_end_to_end` and `declWit_end_to_end` run the theorems on concrete modules in which the optimizer changes the code (it inlines `g` into `f`), and show that the lowered optimized `f` returns `i64 6` on `f 3`.

### What the theorem covers today (stated honestly)

- **Whole-module form: 0 of 8 benchmark modules.** No optimized benchmark module is currently inside the lowering fragment, so `pipeLowerOK` is `false` on all eight.
- **Per-declaration form: 9 of 296 benchmark declarations** (Xxh64Slice 1, JsonTape 4, HotPolyBenchmark 2, Wave1.R1 2), measured when `pipeline_lower_sim_fn` landed. Not re-measured since.
- The lowering fragment (`callModOK` modules) is scalar-only and tree-shaped: `ret`, scalar `letLit`/`letOp` (including guarded `udiv`/`urem`), word-literal `cases` without a default arm, and internal calls in a checked call order. It has no heap objects, no `rcInc`/`rcDec`/`alloc`/`reuse`, no `jp`/`jmp`, no runtime-shim calls and no `extern` signatures. Default-arm `cases` is proven separately (`LowerAltsDefault`, `LowerTreeD`) but is not yet part of `callModOK`. Anything else makes `callModOK` or `lowerModuleFrag` fail, which is a `false` Boolean, not an unproven claim.
- So, in the composed theorem, the lowered code never touches the heap or reference counts.

### Object lowering (in progress, not part of the end-to-end theorem)

`LeanNative/Proofs/Lowering/Obj*.lean` builds the simulation of heap objects and reference counts. It is **not yet composed** into `pipeline_lower_sim`. What it contains today:

- the value relation `ValBits`/`HeapMem` between `OmniEval` heaps and LLVM byte memory;
- the oracle hypothesis **`ShimOwn oracle`** (clauses for `lean_native_rt_inc`, `dec`, `alloc_ctor`, `box`, `unbox`), plus `ShimProj` (`ctor_get`) and `ShimAlloc`. `ShimOwn` is a hypothesis on the oracle, never an axiom. `rtOracle_shimOwn : ShimOwn rtOracle` shows that it is satisfiable by a Lean byte-level model of the runtime shims (`rtOracle`). That `rtOracle` agrees with `runtime/*.c` is **trusted**, not proven;
- fragment conditions that are *also* hypotheses of the lemmas: `RcBound h`, `KeysNodup`, the cell count bounded by `decFuel`, and **memory not exhausted** (`σ.nextAlloc + 24 + 8·k < 2^63` for the allocation clause of `ShimAlloc`);
- instruction-level lemmas under `ShimOwn`: `rcInc_instrs_sim`, `rcDec_instrs_sim` and `immLit_instr_sim`.

### Ingest: `LCNF (.impure) → LNIR0` (translation validation, syntactic only)

There is no semantics of LCNF in the repository, so `LCNFIngest` is **not** proven correct against one. Instead, each run is validated (`LeanNative/Proofs/Ingest/IngestCert.lean`, #166):

- `validateDecl src d` compares the ingest output `d` with the declaration that an independent second traversal of the impure LCNF input (`normCode`, written from the documented ingest table) derives;
- `LeanNative.Proofs.Ingest.ingest_validated_unique`: if `lowerImpureDecl src … = .ok d` and `validateDecl src d … = true`, then every declaration that validates against `src` equals `d`.

This certifies that the ingest output is exactly the term of the independent normalizer, **syntactically**. It does not certify what LCNF means, whether the leaf tables shared with ingest (`classifyImpureType?`, `matchScalarPrimOp?`, `returnTypeOfExpr?`, `mangleDeclName`) or the normalizer describe Lean's compiler, or anything outside the supported subset (`return`; `let` of a uint literal or a scalar primitive `fap`; `inc`/`dec`/`del`; `cases`), where validation is `false`. The validator is not part of the end-to-end theorem: the meaning of LCNF is **trusted**.

### Still trusted (outside every theorem above)

- **The model of LLVM**: the Lean interpreter `LLVMAst.Eval` (`execFn`) and the textual printing of `LLVMAst` to `.ll`. That the interpreter agrees with what `clang`/LLVM does with the emitted IR (optimizations, instruction selection, undefined behaviour, target ABI) is trusted. The `lean-mlir`/`LNSym`/`sail-riscv` bridges cover only synchronized slices.
- **clang/LLVM, the assembler and the linker**, including symbol resolution and calling convention at link time.
- **The C runtime and shims** (`runtime/lean_native_rt.c`, `stock.c`, `__lnir_const_*`, the `RuntimeShimAbi` table). The ABI is checked only by `scripts/check_runtime_abi_sync.py`, which is a sync check, not a proof. The end-to-end fragment excludes shim calls, but whole programs still link them.
- **FFI**: `@[extern]` and project FFI functions (`lean-sys`, `lean-ui`) are modeled only through the oracle `ext` and its hypotheses. Their C implementations are trusted.
- **Floats**: `LNIR0` scalars are `i1/i8/i16/i32/i64/usize`. Floating-point values and operations are not modeled.
- **Multithreaded reference counting**: `OmniEval` models single-threaded, positive reference counts (`rc ≥ 1`). Atomic/multithreaded (`m_rc < 0`) transitions are not modeled.
- **The meaning of LCNF** and the stock Lean front end that produces `.impure` LCNF (see the ingest section).
- **The Lean kernel** and the axiom base `propext`, `Classical.choice`, `Quot.sound`.
- **The interpreter in place of the native binary at the top level**: fuel is a lower bound on interpreter steps, not a statement about wall-clock time or the stack size of the compiled binary.

## Specification Cards & Trust Boundary

- [`TRUSTED.md`](TRUSTED.md) — Line-locked manifest of every C file and every Lean file containing `unsafe` or `bv_decide`, checked by `lean-native lint`.
- [`SPEC_CARDS/README.md`](SPEC_CARDS/README.md) — Human Specification Cards indexing epistemic boundaries (`Proved`, `Mutant-refuted`, `Unchecked / TCB`, `Outside scope`).
- [`SPEC_CARDS/WAVE1B_LNIR0_OMNIEVAL.md`](SPEC_CARDS/WAVE1B_LNIR0_OMNIEVAL.md) — `LNIR0`, `OmniEval`, `RefinesOn.guard_intro`, 1-to-1 LCNF ingest, verified `LLVMLower`, and `RuntimeAbi`.
- [`SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`](SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md) — 4 verified default passes, Cutpoint Simulation + Disposable Spec `Phi`, two-sided `aliasedReuseMutant`, `VeIR` validator, `--backend=hybrid`, and offline `lean-native optimize`.
- [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) — Walkthrough of the compiler TCB and external formal bridges.

## The Verity Lean Stack

`lean-native` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)** — an open-source Lean 4 toolchain, runtime, compiler, and verified application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) *(this repo)* | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with `233/233` kernel-checked layout, damage, focus, glyph-atlas, and Shared Verified Widget Kit specifications |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |

<!-- thin-repo-kit:contributing -->
## Contributing

Pull requests are mechanically triaged into `tier:docs-only`, `tier:mechanical-only` (fast-tracked), and `tier:spec-or-tcb-delta` (30-second Spec Brief + `CODEOWNERS` review):

```bash
turbo-lean cache pull && turbo-lean pr-verify
```

[Find available work, see who has claimed it, or request a maintainer decision.](CONTRIBUTING.md#start-here)

## License

MIT — see [`LICENSE`](LICENSE).
