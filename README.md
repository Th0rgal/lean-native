<p align="center">
  <img src="logo.svg" alt="lean-native" width="96" />
</p>

# `lean-native`

Formally verified optimizing compiler backend for Lean 4 (`v4.36.0`).

`lean-native` lowers Lean 4 impure LCNF (`Lean.Compiler.LCNF`) into a typed, explicit-ownership intermediate representation (`LNIR`), applies kernel-checked optimizations and symbolic translation validation, and emits target IR for x86_64, arm64, RISC-V, WebAssembly, freestanding 32-bit MCUs, and GPU/TPU accelerators (`LLVM`, `PTX`, `Metal`, `StableHLO`).

## Architecture

```text
Lean 4 Source (.lean)
  └─► Lean.Compiler.LCNF (impure LCNF)
        └─► LeanNative.IR.Bridge / RealLCNFBridge
              └─► LNIR (typed scalar, RC-ADT, slice/region, parFor IR)
                    ├─► Certified Optimization & Translation Validation
                    │     • Tier 1: Generic proof-carrying rewrites (`CodeRewriteCert`, `RewriteCert`)
                    │     • Tier 2: Per-function equivalence & Symbolic TV (`SymbolicTV`, plugin gate)
                    └─► Target-IR & Formal ISA/IR Bridges
                          • LLVM IR      ◄── bisimulation bridge to opencompl/lean-mlir
                          • Arm64 / AArch64 ◄── bisimulation bridge to leanprover/LNSym
                          • RV64IM / Zbc ◄── bisimulation bridge to opencompl/sail-riscv-lean
                          • PTX / Metal / StableHLO GPU & TPU emitters
```

Key architectural invariants:
- **Zero `TurboLean` coupling**: `lean-native` is a standalone Lean 4 package (`leanprover/lean4:v4.36.0`) depending only on `Th0rgal/lean-sys`. `Th0rgal/turbo-lean` is consumed strictly as an external CI audit tool.
- **Anti-shadowing enforcement**: `scripts/check_shadow_semantics.lean` and `turbo-lean.toml` fail closed if any proof or target module defines shadow/stub namespaces (`ConLeche`, `TurboLean`, `LCNF`, `LeanMLIR`, `LNSym`) or duplicates forbidden semantic evaluators (`LeanNative.Semantics.eval*`).
- **In-kernel axiom audit**: `LeanNative/Proofs/AxiomAudit.lean` (`#verify_lean_native_axioms`) audits 2,111 transitive soundness theorems via `Lean.collectAxioms`, enforcing `0 sorryAx`, `0 native_decide`, and `0 Lean.trustCompiler`.

## Backend Interoperability (`--backend=lnir|lake-llvm|hybrid`)

`lean-native` exposes an explicit `--backend` mode across `build-exe` and `backend-plan` (`LeanNative/Driver/BackendMode.lean`):

| Mode | Behavior | Failure & Receipt Semantics |
| :--- | :--- | :--- |
| `--backend=lnir` | Verified `LCNF → LNIR → Target-IR` native pipeline (default). | **Fail-closed** if any declaration in the closure is unsupported natively (`fallback_decls = []`). |
| `--backend=lake-llvm` | Delegates cleanly to Lean 4's stock Lake/LLVM C/LLVM backend. | Compiles via stock `emitC` + clang `-O3`; always records `proved_decls = []`, `compiled_decls = []`, `fully_proved_closure = false`. |
| `--backend=hybrid` | Compiles supported declarations via verified `lnir` and falls back per-declaration to stock Lake/LLVM for unsupported ABI constructs (clean ELF link via `objcopy --weaken-symbols`, zero `-Wl,--allow-multiple-definition`). | Emits a structured JSON receipt (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`). |

Example receipt emitted by `lean-native-core backend-plan --canonical-benchmark --backend=hybrid` or `lean-native build-exe <file.lean> --backend=hybrid --backend-receipt receipt.json`:

```json
{
  "backend": "hybrid",
  "module": "ModMixed",
  "proved_decls": ["addU64"],
  "compiled_decls": ["addU64", "rcHelper"],
  "fallback_decls": ["ioMain"],
  "proved_count": 1,
  "compiled_count": 2,
  "fallback_count": 1,
  "fully_proved_closure": false
}
```

## Two-Tier Proof-Carrying Optimization Plugins

Untrusted optimizers (heuristics, superoptimizers, LLM-generated rewrites, external plugins) never enter the trusted computing base. Every optimization passes through one of two kernel-checked gates:

1. **Tier 1 — Generic `CodeRewriteCert` / `RewriteCert` Replay (`LeanNative/Transform/CodeRewriteCert.lean`, `LeanNative/Proofs/H3/CodeRewriteCertSoundness.lean`)**:
   - Untrusted proposers emit a finite path-addressed rewrite certificate (`CodeRewriteCert`) referencing catalog rules whose soundness is proved once in the Lean kernel (`incMerge_sound`, `immElide_sound`, `ctorProjFwd_sound`, `rcPairCancel_sound`).
   - `checkCodeProposal` replays the certificate deterministically and accepts `proposed` iff replay reproduces `proposed` exactly (`checkCodeProposal_sound`). Any out-of-bounds rule index, invalid path, or tampered output falls back to `src` unchanged.
2. **Tier 2 — Per-Function Equivalence Plugins (`LeanNative/Transform/Plugins.lean`, `LeanNative/Proofs/SymbolicTV.lean`)**:
   - Inspired by per-function proof-carrying compiler plugins (Tacit Research), external plugins may propose arbitrary declaration-level transformations together with a per-function equivalence proof or symbolic translation-validation witness (`SymbolicTV`), gated by Law 1 (semantic refinement + hardware cost non-regression) and audited for `0 sorryAx` / `0 native_decide`.

## `proved` vs `compiled` Metrics

`lean-native` strictly separates what is **kernel-proved** from what is **lowered/compiled** or **stock-linked** (see [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) and [`SPEC_CARDS/`](SPEC_CARDS/README.md)):

- **`proved` (`proved_decls`)**: Declarations lowered through the formally proved LCNF→LNIR subset (`lowerRealLCNFDecl_sound` and H1/H3 bridge theorems) with transitive axiom closure audited by `#verify_lean_native_axioms`.
- **`compiled` (`compiled_decls`)**: All declarations lowered and emitted natively through LNIR (including `lowered_unproved` declarations covered by differential fuzzing, ASan/UBSan/TSan sanitizers, and Alive2/lli checks, but not yet closed by an end-to-end Lean refinement theorem).
- **`fallback` (`fallback_decls` / `stock_linked`)**: Declarations delegated to Lean 4's stock Lake/LLVM backend (including init/closed constants and policy-excluded `unsafe` / meta constructs). Never counted in `proved_decls` or `compiled_decls`.
- **`fully_proved_closure`**: `true` **only** when the compiled closure is non-empty, `fallback_decls = []`, `proved_decls.length == compiled_decls.length`, and the backend is not stock `lake-llvm`.

Coverage ratchets (`scripts/lcnf_coverage.py --check`, `benchmarks/h1_coverage_ratchet.json`) enforce monotonic progress: `proved` counts cannot drop and `lowered_unproved` counts cannot silently rise.

## Quickstart

Requires Lean `v4.36.0` (installed automatically by `elan` from `lean-toolchain`), `clang` (>= 16) / LLVM 18 for native emission tests, and Python 3.11+.

```bash
# 1. Build core libraries and CLI executables (`LeanNativeCore`, `LeanNative`, `lean-native`, `lean-native-core`)
lake build

# 2. Run core compiler self-tests (IR, Spec Laws 1-5, SymbolicTV, FastCheck, LLVM/PTX/Metal)
./.lake/build/bin/lean-native-core self-test

# 3. Inspect backend dispatch plan and structured JSON receipt
./.lake/build/bin/lean-native-core backend-plan --canonical-benchmark --backend=lnir
./.lake/build/bin/lean-native-core backend-plan --canonical-benchmark --backend=lake-llvm
./.lake/build/bin/lean-native-core backend-plan --canonical-benchmark --backend=hybrid

# 4. Run full LeanNative test suite & shadow-semantics gate
lake build LeanNativeTests ShadowFixtures
lake env lean --run scripts/check_shadow_semantics.lean

# 5. Verify LCNF coverage ratchet & formal bridge synchronization
python3 scripts/lcnf_coverage.py --check
python3 scripts/check_lean_mlir_bridge_sync.py
python3 scripts/check_lnsym_bridge_sync.py
python3 scripts/check_sail_riscv_bridge_sync.py
```

## Specification Cards & Documentation

- [`SPEC_CARDS/README.md`](SPEC_CARDS/README.md) — Human Spec Cards indexing epistemic boundaries (`Proved`, `Mutant-refuted`, `Unchecked / TCB`, `Outside scope`).
- [`SPEC_CARDS/LCNF_TO_LNIR.md`](SPEC_CARDS/LCNF_TO_LNIR.md) — Spec Card for LCNF→LNIR lowering & `BackendMode` interoperability.
- [`SPEC_CARDS/CERTIFIED_OPT_PLUGINS.md`](SPEC_CARDS/CERTIFIED_OPT_PLUGINS.md) — Spec Card for Tier 1 `CodeRewriteCert` and Tier 2 per-function equivalence plugins.
- [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) — Explicit TCB boundary across compiler stages and external tools.
- [`docs/H3_RUNTIME_OBJECTS.md`](docs/H3_RUNTIME_OBJECTS.md) & [`docs/HEAPOBJ_CONTRACT.md`](docs/HEAPOBJ_CONTRACT.md) — Heap object ABI and runtime shim contracts (`runtime/lean_native_rt.c`).
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — Guide for adding LCNF/LNIR coverage rules and certified rewrite plugins.

## Ecosystem & Verified Lean 4 Stack

| Repository | Role in the Verified Lean 4 Stack |
| :--- | :--- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed Lean 4 build accelerator, Zygote proof server, and `audit-spec` / kernel gate CLI (used here strictly as a CI audit tool). |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | This repository: formally verified LCNF → LNIR → Target-IR optimizing compiler with LLVM, Arm64, RV64, GPU/TPU backends and certified rewrite plugins. |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Verified systems primitives for Lean 4 (POSIX, parallel waves, LSM/WAL/CAS storage, zero-copy slices). |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Formally specified UI/layout library in Lean 4. |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Orchestration and managed compute runtime for multi-agent engineering and formal verification campaigns. |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and contract specification framework in Lean 4. |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Lean 4 media/codec bindings and verified container/processing pipelines. |
| [`Th0rgal/lean-ledger-bitcoin`](https://github.com/Th0rgal/lean-ledger-bitcoin) | Formally verified embedded Bitcoin application targeting freestanding 32-bit Ledger devices (`thumbv6m`, `thumbv8m.main`, `riscv32imac`). |
| [`Th0rgal/leanvm-xmss-lean4`](https://github.com/Th0rgal/leanvm-xmss-lean4) | Lean 4 specification and verification of XMSS hash-based signatures and LeanVM cryptographic kernels. |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) | Local-first photo library application built on the verified Lean 4 systems and UI stack. |

## License

MIT — see [`LICENSE`](LICENSE).
