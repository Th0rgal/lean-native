# Contributing to `lean-native`

Every change to `lean-native` must preserve the kernel-verified boundary: **zero `sorryAx`**, **zero `native_decide` (`0 ofReduceBool`)**, **zero `Lean.trustCompiler`**, **zero replacement `twins`**, and **exact line-locked [`TRUSTED.md`](TRUSTED.md) accounting**.

## Proof & Contract Hygiene

1. **Plain idiomatic Lean 4**: Write contracts directly as ordinary `def`, `structure`, `inductive`, and `theorem` declarations over domain types (`autoImplicit := false`, zero external specification-wrapper dependencies).
2. **Total definitions by default**: Use structural recursion or explicit fuel parameters (`0 partial` in Core and Semantics). Any file using `bv_decide`, `unsafe`, or C FFI must be justified and line-locked in [`TRUSTED.md`](TRUSTED.md) (`./.lake/build/bin/lean-native lint --fix`).
3. **No `twins`**: When replacing a type, pass, or emitter, delete its predecessor in the same change. Never leave `foo` beside `fooNew`/`fooWith`/`fooTyped` or comments stating replaced code is kept.
4. **Two-sided verification**: Pair every new lowering rule, optimization pass, or guard theorem with both a reachable non-vacuous positive witness and a concrete mutant refutation theorem (`¬ RefinesOn ...`), and register theorems in [`LeanNative/Proofs/AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean).
5. **Human Spec Cards**: Update [`SPEC_CARDS/`](SPEC_CARDS/README.md) whenever a top-level contract, pass, or TCB boundary changes.

## Local Verification Checklist Before Opening a PR

```bash
# 1. Memory-bounded modular builds
LEAN_NUM_THREADS=2 lake build
LEAN_NUM_THREADS=2 lake build LeanNativeProofs LeanNativeTests
LEAN_NUM_THREADS=2 lake build LeanNativeMetal LeanNativeCUDA LeanNativeTPU LeanNativeEmbedded

# 2. Linter, self-tests, and FastCheck
./.lake/build/bin/lean-native lint
./.lake/build/bin/lean-native self-test
./.lake/build/bin/lean-native fast-check

# 3. Runtime ABI, formal bridge sync, and anti-vacuity spec audit
python3 scripts/check_runtime_abi_sync.py --self-test
python3 scripts/check_runtime_abi_sync.py
python3 scripts/check_lean_mlir_bridge_sync.py --self-test
python3 scripts/check_lean_mlir_bridge_sync.py
python3 scripts/check_lnsym_bridge_sync.py --self-test
python3 scripts/check_lnsym_bridge_sync.py
python3 scripts/check_sail_riscv_bridge_sync.py --self-test
python3 scripts/check_sail_riscv_bridge_sync.py
turbo-lean audit-spec --config turbo-lean.toml --no-daemon --no-telemetry LeanNative
```
