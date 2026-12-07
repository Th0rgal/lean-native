<p align="center">
  <img src="logo.svg" alt="lean-native" width="96" />
</p>

# `lean-native`

Formally verified optimizing compiler backend and proof-carrying optimizer for Lean 4 (`v4.36.0`).

`lean-native` v2 ingests Lean 4 impure LCNF (`Lean.Compiler.LCNF`) 1-to-1 into a clean-room, explicit-ownership ANF intermediate representation (`LNIR0`), reasons about transformations with Charguéraud big-step omni-semantics (`OmniEval`) and weakest-precondition `lnir_wp` automation, and lowers exclusively through the lossless `LLVMAst` pretty-printer/parser (`ppModule_roundtrip`), linking seamlessly with Lean's stock runtime via `--backend=lnir|lake-llvm|hybrid`.

## Modular Lake Targets

| Target | Default | Purpose |
| :--- | :---: | :--- |
| `LeanNative` & `lean-native` | **Yes** (`@[default_target]`) | Clean CPU compiler core (`LNIR0`, `LCNFIngest`, pass pipeline, `RuntimeAbi`, verified `LLVMLower`, `<1 ms` `FastCheck`, `twins`/`TRUSTED.md` linter, `--backend=lnir\|lake-llvm\|hybrid` linker). Zero proof/test/mutant/GPU bloat. |
| `LeanNativeProofs` | Opt-in | `HeapAndPrim`, ~110-LOC `OmniEval` omni-semantics, `ValTree` observational `RefinesOn` & zero-rollback `RefinesOn.guard_intro`, `lnir_wp`, `LLVMAst` roundtrip & lowering proofs, two-sided mutants, and `#verify_lean_native_axioms`. |
| `LeanNativeTests` | Opt-in | Executable unit, `FastCheck`, `LLVMLower` roundtrip, 1-to-1 LCNF ingest, `twins`, and line-locked `TRUSTED.md` regression suite. |
| `LeanNativeMetal` | Opt-in | Apple Metal 3.0 AST, SIMT/memory-model evaluator, and kernel proofs. |
| `LeanNativeCUDA` | Opt-in | NVIDIA CUDA PTX 8.0 AST, SIMT/CTA-order evaluator, and kernel proofs. |
| `LeanNativeTPU` | Opt-in | OpenXLA StableHLO tensor IR, evaluator, and algebraic proofs. |
| `LeanNativeEmbedded` | Opt-in | Freestanding 32-bit MCU target specifications (`thumbv6m`, `thumbv8m.main`, `riscv32imac`). |

## Architecture

```text
Lean 4 Source (.lean)
  └─► Lean.Compiler.LCNF (.impure)
        └─► LeanNative.IR.LCNFIngest (1-to-1 fuel-bounded lowering, 0 partial)
              └─► LeanNative.IR.LNIR0 (12-constructor ANF: scalars, HeapObj, alloc/reuse,
                    │                   rcInc/rcDec, call, native cases, scoped jp/jmp,
                    │                   pre-mutation guard cond fast refFallback)
                    ├─► 4 Verified Default Passes (InlineCases, UnboxScalarTuple, PerceusReuse, WordPeephole)
                    ├─► LeanNativeProofs: OmniEval + lnir_wp + CutpointSim + DisposableSpec Phi + RefinesOn.guard_intro
                    ├─► LeanNative.Backend.FastCheck (<1 ms SplitMix64 + polytope filter)
                    ├─► LeanNative.Driver.Optimize (offline Stage-1 @[csimp] + Stage-2/3 certs/ + 11-run A/B receipts.json)
                    └─► LeanNative.Backend.LLVMLower + VeIRValidator (verified LLVMAst only; 0 string fallback)
                          ├─► opencompl/lean-mlir bisimulation bridge (verification/lean-mlir-bridge)
                          ├─► leanprover/LNSym Arm64 bridge          (verification/lnsym-bridge)
                          └─► opencompl/sail-riscv-lean RV64 bridge  (verification/sail-riscv-bridge)
```

Key architectural invariants:
- **Strict TCB & line-locked [`TRUSTED.md`](TRUSTED.md)**: `lean-native lint` mechanically enforces `0 sorryAx`, `0 native_decide` (`0 ofReduceBool`), `0 Lean.trustCompiler`, `0` replacement `twins` or retained-code comments, strict Core `layering`, and exact line counts for every file in [`TRUSTED.md`](TRUSTED.md).
- **In-kernel axiom audit**: [`LeanNative/Proofs/AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean) (`#verify_lean_native_axioms`) audits transitive axiom dependencies via `Lean.collectAxioms`, separating pure-kernel theorems (`only [propext, Classical.choice, Quot.sound]`) from `bv_decide` LRAT-certificate theorems (`._native.bv_decide.ax_*`).
- **Zero external specification-wrapper or `TurboLean` runtime coupling**: All specifications are plain idiomatic Lean 4 (`autoImplicit := false`). `Th0rgal/turbo-lean` is used strictly as an external CI `audit-spec` validator.

## Backend Interoperability (`--backend=lnir|lake-llvm|hybrid`)

| Mode | Behavior | Failure & Receipt Semantics |
| :--- | :--- | :--- |
| `--backend=lnir` | Verified `LCNF → LNIR0 → LLVMAst` native pipeline (default). | **Fail-closed** if any declaration in the closure falls outside native `LNIR0` (`fallback_decls = []`). |
| `--backend=lake-llvm` | Delegates cleanly to Lean 4's stock C/LLVM backend. | Compiles via stock `emitC` + `clang -O3`; records `proved_decls = []`, `compiled_decls = []`, `fully_proved_closure = false`. |
| `--backend=hybrid` | Compiles transitively closed supported call-cones via verified `LNIR0 → LLVMAst` and delegates remaining declarations to stock Lake/LLVM via `objcopy --weaken-symbols` (`0` `-Wl,--allow-multiple-definition`), verified by `nm`. | Emits a structured JSON receipt (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`). |

## Quickstart

Requires Lean `v4.36.0` (managed automatically by `elan` via `lean-toolchain`), `clang` (>= 16) + `binutils` (`objcopy`, `nm`), and Python 3.11+.

```bash
# 1. Build clean CPU core & CLI executable
LEAN_NUM_THREADS=2 lake build

# 2. Run mechanical TCB, TRUSTED.md line-lock, twins, and layering gates
./.lake/build/bin/lean-native lint

# 3. Run compiler self-tests, FastCheck filter, and verified LLVM emission
./.lake/build/bin/lean-native self-test
./.lake/build/bin/lean-native fast-check
./.lake/build/bin/lean-native emit-llvm

# 4. Run offline `lean-native optimize` (Stage-1 @[csimp] + Stage-2/3 certs/ + 11-run A/B receipts.json)
./.lake/build/bin/lean-native optimize benchmarks/HotPolyBenchmark.lean --out-dir /tmp/lean-native-opt --runs 11

# 5. Build formal proofs (#verify_lean_native_axioms) & test suite
LEAN_NUM_THREADS=2 lake build LeanNativeProofs LeanNativeTests

# 6. Build opt-in accelerator / embedded targets on demand
LEAN_NUM_THREADS=2 lake build LeanNativeMetal LeanNativeCUDA LeanNativeTPU LeanNativeEmbedded

# 7. Verify C runtime ABI & formal external ISA/IR bridge synchronization
python3 scripts/check_runtime_abi_sync.py
python3 scripts/check_lean_mlir_bridge_sync.py
python3 scripts/check_lnsym_bridge_sync.py
python3 scripts/check_sail_riscv_bridge_sync.py
```

## Specification Cards & Trust Boundary

- [`TRUSTED.md`](TRUSTED.md) — Line-locked manifest of every C file and every Lean file containing `unsafe` or `bv_decide`, checked by `lean-native lint`.
- [`SPEC_CARDS/README.md`](SPEC_CARDS/README.md) — Human Specification Cards indexing epistemic boundaries (`Proved`, `Mutant-refuted`, `Unchecked / TCB`, `Outside scope`).
- [`SPEC_CARDS/WAVE1B_LNIR0_OMNIEVAL.md`](SPEC_CARDS/WAVE1B_LNIR0_OMNIEVAL.md) — Spec Card for `LNIR0`, `OmniEval`, `RefinesOn.guard_intro`, 1-to-1 LCNF ingest, verified `LLVMLower`, and `RuntimeAbi`.
- [`SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`](SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md) — Spec Card for the 4 verified default passes, Cutpoint Simulation + Disposable Spec `Phi` (`equiv_of_disposable_spec`), two-sided `aliasedReuseMutant`, `VeIR` leaf LLVM validator, `--backend=hybrid` graduation, and offline `lean-native optimize`.
- [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) — Architectural walkthrough of the compiler TCB and external formal bridges.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — Contributor workflow, proof hygiene, and `lean-native lint` rules.

## Ecosystem & Verified Lean 4 Stack

| Repository | Role in the Verified Lean 4 Stack |
| :--- | :--- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed Lean 4 build accelerator, Zygote proof server, and external `audit-spec` CI validator. |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | This repository: formally verified `LCNF → LNIR0 → LLVMAst` optimizing compiler backend. |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Verified systems primitives for Lean 4 (POSIX, parallel topology, LSM/WAL/CAS storage, zero-copy slices). |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Formally specified UI and layout engine in Lean 4. |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Orchestration and managed compute runtime for multi-agent engineering and formal verification campaigns. |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and specification framework in Lean 4. |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Lean 4 media/codec bindings and verified container/processing pipelines. |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) | Local-first photo library application built on the verified Lean 4 systems and UI stack. |

## License

MIT — see [`LICENSE`](LICENSE).
