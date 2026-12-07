# Trusted Computing Base Architecture (`docs/TRUSTED_BASE.md`)

`lean-native` separates executable compiler mechanics (`LeanNative`), formal verification (`LeanNativeProofs`), regression suites (`LeanNativeTests`), and opt-in hardware backends (`LeanNative{Metal,CUDA,TPU,Embedded}`).

The authoritative, line-locked manifest of every file outside pure total Lean 4 is [`TRUSTED.md`](../TRUSTED.md), enforced on every build by `./.lake/build/bin/lean-native lint`.

## Mechanical Enforcement Gates

1. **Line-Locked [`TRUSTED.md`](../TRUSTED.md) (`LeanNative/Lint/TrustedGate.lean`)**:
   - `no-sorry`: Rejects `sorry`, `admit`, and `sorryAx` everywhere in code.
   - `no-forbidden-tcb`: Rejects `native_decide`, `+native`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, and `debug.skipKernelTC` everywhere in code.
   - `trusted-listed` & `trusted-size`: Every `.c`/`.h` file and every `.lean` file containing `partial`, `unsafe`, `axiom`, `opaque`, `panic!`, `panic`, `unreachable!`, `extern`, `implemented_by`, or `bv_decide` must be listed in [`TRUSTED.md`](../TRUSTED.md) with its exact line count `` `path/to/File`, N lines ``.
   - `layering`: Core `LeanNative` modules are forbidden from importing `LeanNative.Proofs.*`, `LeanNative.Semantics.*`, `LeanNative.Tests.*`, or opt-in targets `LeanNative.{Metal,CUDA,TPU,Embedded}.*`.
2. **`twins` & Comment Hygiene (`LeanNative/Lint/Twins.lean`)**:
   - Rejects coexisting twin declarations (`X` alongside replacement affixes such as `XTyped`, `XSafe`, `XWith`, `XNew`, `XOld`, `X2`, `XM`, `X'`) in the same namespace and comments retaining replaced code.
3. **In-Kernel Axiom Audit (`LeanNative/Proofs/AxiomAudit.lean`)**:
   - `#verify_lean_native_axioms` inspects `Lean.collectAxioms` in the Lean 4 kernel across every registered theorem, partitioning `pureKernelTheorems` (`only [propext, Classical.choice, Quot.sound]`) from `bvDecideTheorems` (`._native.bv_decide.ax_*` LRAT SAT certificates).
4. **C Runtime ABI & External Formal Bridge Gates (`scripts/`)**:
   - `scripts/check_runtime_abi_sync.py`: Verifies every `RuntimeShimAbi` entry in `LeanNative/Backend/RuntimeAbi.lean` against `LEAN_EXPORT` prototypes in `runtime/lean_native_rt.c`.
   - `scripts/check_lean_mlir_bridge_sync.py`: Enforces byte-identical `TargetIR` & `LLVMAst/{Syntax,Eval}` synchronization with `verification/lean-mlir-bridge/` (`opencompl/lean-mlir` bisimulation).
   - `scripts/check_lnsym_bridge_sync.py`: Enforces slice synchronization with `verification/lnsym-bridge/` (`leanprover/LNSym` Arm64 bisimulation).
   - `scripts/check_sail_riscv_bridge_sync.py`: Enforces slice synchronization with `verification/sail-riscv-bridge/` (`opencompl/sail-riscv-lean` RV64IM/Zbc bisimulation).
5. **External Anti-Vacuity Specification Audit (`turbo-lean.toml`)**:
   - `turbo-lean audit-spec` audits all theorem statements across `LeanNative/` for vacuous hypotheses, tautological postconditions, unused-parameter stub definitions, and forbidden `inductive` declarations inside `LeanNative/Proofs/**`.
