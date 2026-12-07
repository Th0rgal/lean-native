# Trusted code

Everything `lean-native` trusts and does not prove in the pure Lean kernel is listed here.
A property of a compiled binary or optimization certificate is only as strong as this list.
Add an entry in the same change that adds trusted code.

Each entry names its files with their exact line counts, which `lean-native lint --fix` writes and
`lean-native lint` checks (rules `trusted-listed` and `trusted-size`), followed by:

- **Does:** what the code does.
- **Trusted:** what a reader takes on trust beyond the Lean 4 kernel.
- **Not tested:** remaining gaps.

`lean-native lint` also enforces `no-sorry` (`0 sorry`, `0 admit`, `0 sorryAx`), `no-forbidden-tcb`
(`0 native_decide`, `0 +native`, `0 ofReduceBool`, `0 ofReduceNat`, `0 trustCompiler`), `twins`
(zero replacement twin declarations or comments retaining replaced code), and `layering`
(executable Core `LeanNative` modules never import proofs, tests, or opt-in GPU/embedded targets).

## Trusted by every Lean program and native build

The Lean 4 (`v4.36.0`) kernel, elaborator, LCNF compiler frontend, and runtime (`lean.h`,
`libleanshared`), `clang` / LLVM (`llc`, `lld`, `objcopy`, `nm`), the operating system, and the
host CPU hardware.

## Native C runtime shim

### `lean.h` ABI forwarding shim

`runtime/lean_native_rt.c`, 105 lines

- **Does:** Exports 39 non-inline C symbols (`lean_native_rt_*`) in 1-to-1 bijection with
  `LeanNative/Backend/RuntimeAbi.lean` forwarding `static inline` helpers from Lean 4's `<lean/lean.h>`
  (scalar boxing/unboxing, reference-count `lean_inc`/`lean_dec`, tagged-scalar-safe exclusivity probe
  `lean_native_rt_is_exclusive_obj`, constructor allocation, Perceus in-place conditional slot reuse
  `lean_native_rt_reuse_or_alloc_ctor`, `uint8`/`uint16`/`uint32`/`uint64` field getters/setters, and
  `Nat`/`Array` primitives) so `LLVMAst` modules emitted by `LeanNative.Backend.LLVMLower` link
  cleanly against Lean's runtime ABI.
- **Trusted:**
  - Each `lean_native_rt_*` C function forwards its `<lean/lean.h>` primitive with identical
    ownership (borrowed `b_lean_obj_arg` vs. consumed `lean_obj_arg` vs. owned `lean_obj_res`)
    and matches the closed signature table in `LeanNative/Backend/RuntimeAbi.lean` (checked in CI
    by `scripts/check_runtime_abi_sync.py`).
  - `lean_native_rt_is_exclusive_obj` checks `!lean_is_scalar(a0) && lean_is_exclusive(a0)` before
    reading `m_rc`, matching `OmniEval`'s `evalPrimOp .isShared` and `evalGuard .isUniqueObj` on
    both heap pointers and tagged scalar immediates.
- **Not tested:** Concurrent multi-threaded `m_rc < 0` (`MT`) atomic reference-count transitions
  inside `OmniEval`, which models single-threaded positive reference counts (`rc ≥ 1`).

## Compiler CLI driver

### Initializer execution for frontend elaboration

`LeanNative/Driver/Main.lean`, 177 lines

- **Does:** Parses CLI commands (`lint`, `self-test`, `backend-plan`, `fast-check`, `emit-llvm`,
  `build-exe`) and invokes `unsafe Lean.enableInitializersExecution` immediately before
  `BuildExe.buildExecutable` runs `Lean.Elab.runFrontend` on user `.lean` modules.
- **Trusted:** `Lean.enableInitializersExecution` is Lean 4's standard driver hook enabling builtin
  parser/elaborator initializers when hosting `Lean.Elab.runFrontend` inside a standalone CLI binary.
  Pure compilation passes (`LCNFIngest`, `Transform.Pipeline`, `LLVMLower`, `FastCheck`, `Lint`) do
  not use `unsafe` or `partial`.
- **Not tested:** Elaborating untrusted third-party metaprograms that execute arbitrary `IO` inside
  `initialize` blocks during compilation.

## Bitvector SAT + LRAT kernel certificates (`bv_decide`)

### `lnir_wp` weakest-precondition automation and lowering bitvector lemmas

`LeanNative/Proofs/WP.lean`, 97 lines\
`LeanNative/Proofs/IngestAndLoweringProofs.lean`, 403 lines

- **Does:** `WP.lean` defines the `lnir_wp` weakest-precondition tactic over `OmniEval` and closes
  fixed-width machine-word goals via `Std.Tactic.BVDecide.bv_decide` (or `omega`).
  `IngestAndLoweringProofs.lean` proves `LLVMLower` roundtrip soundness, runtime-ABI uniqueness,
  shift/division lowering equivalence, 1-to-1 `LCNF -> LNIR0` lowering soundness, and two-sided
  pre-mutation `guard` refinement vs. `forcedTrueGuardMutant` refutation.
- **Trusted:** Lean 4.36's `bv_decide` LRAT certificate checker (`Lean.Elab.Tactic.BVDecide`),
  which checks the SAT solver's unsatisfiability proof in Lean and records a scoped
  `._native.bv_decide.ax_*` kernel axiom (`0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
  `LeanNative/Proofs/AxiomAudit.lean` (`#verify_lean_native_axioms`) separates `pureKernelTheorems`
  (`only [propext, Classical.choice, Quot.sound]`) from `bvDecideTheorems` so `bv_decide` usage
  is explicitly accounted for per theorem.
- **Not tested:** Bitwidths beyond 64 bits (excluded from Core `LNIR0` scalar types by design).

## Not trusted

Checked directly in the pure Lean 4 kernel (`only [propext, Classical.choice, Quot.sound]`):
- `OmniEval` meta-theory (`OmniEval.mono`, `OmniEval.nonempty`, `OmniEval.conj`),
- Observational value-tree refinement (`RefinesOn.refl`, `RefinesOn.trans`, zero-rollback
  `RefinesOn.guard_intro`, `RefinesOn.guard_intro_general`),
- Lossless `LLVMAst` pretty-printer/parser inversion (`ppModule_roundtrip`,
  `lowerModuleChecked_parse_pp`, `lowerDeclChecked_parse_pp`),
- Closed `RuntimeAbi` registry uniqueness and fail-closed validation (`allRuntimeShimAbis_noDup`,
  `validateRuntimeShimCall_sound`, `validateRuntimeShimCall_rejects_bad_arity_and_ret`),
- Two-sided mutant refutation (`forcedTrueGuardMutant_not_refines`),
- External formal bisimulation bridges (`verification/lean-mlir-bridge` against `opencompl/lean-mlir`,
  `verification/lnsym-bridge` against `leanprover/LNSym`, and `verification/sail-riscv-bridge`
  against `opencompl/sail-riscv-lean`).
