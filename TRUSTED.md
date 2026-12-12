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

The impure LCNF source semantics below and its scalar intrinsics state that frontend and runtime as
a reviewed model (Track C Spec Brief §5). Their fidelity to Lean 4.36's `EmitC` and `lean.h` is part
of this entry, not a new trusted component; `DeclInFragment` lists the constructs they exclude:

`LeanNative/Semantics/LCNFEval.lean`, 819 lines\
`LeanNative/Semantics/LCNFPrim.lean`, 196 lines

## Native C runtime shim

### `lean.h` ABI forwarding shim

`runtime/lean_native_rt.c`, 380 lines

- **Does:** Exports 165 non-inline C symbols (`lean_native_rt_*`) in 1-to-1 bijection with
  `LeanNative/Backend/RuntimeAbi.lean` forwarding `static inline` helpers from Lean 4's `<lean/lean.h>`
  (scalar boxing/unboxing, reference-count `lean_inc`/`lean_dec`, tagged-scalar-safe exclusivity probe
  `lean_native_rt_is_exclusive_obj`, constructor allocation, Perceus in-place conditional slot reuse
  `lean_native_rt_reuse_or_alloc_ctor`, `uint8`/`uint16`/`uint32`/`uint64` field getters/setters,
  closures, and `Nat`/`Int`/`String`/`Array`/`ByteArray`/`ST.Ref`/`IO` primitives) so `LLVMAst`
  modules emitted by `LeanNative.Backend.LLVMLower` link cleanly against Lean's runtime ABI. It
  declares the prototypes of 11 `libleanshared` exports that `lean.h` does not declare
  (`lean_byte_array_copy_slice`, `lean_get_stdout`/`stderr`, `lean_io_getenv`, `lean_io_rename`,
  `lean_io_mono_ms_now`/`nanos_now`, `lean_st_ref_ptr_eq`, `lean_string_to_utf8`,
  `lean_string_validate_utf8`, `lean_string_from_utf8_unchecked`). `BuildExe` also compiles it to
  bitcode and links it into `lnir.o` with `-mlink-builtin-bitcode`, so `clang` inlines each shim into
  the native cone as `EmitC` code inlines `lean.h` (no separate `lean_native_rt.o` is linked).
- **Trusted:**
  - Each `lean_native_rt_*` C function forwards its `<lean/lean.h>` primitive unchanged, so
    ownership is the primitive's own (the `b_lean_obj_arg` / `lean_obj_arg` / `lean_obj_res`
    spellings are documentation macros for `lean_object *`), and matches the closed signature table
    in `LeanNative/Backend/RuntimeAbi.lean` (checked in CI by `scripts/check_runtime_abi_sync.py`).
    The Wave 1 shims' slot types were read from each `@[extern]` declaration's impure signature in
    the 4.36 toolchain, the same signature `LCNFIngest` lowers the call site from.
  - The 11 `libleanshared` prototypes match the declarations `EmitC` emits for the same functions
    (world tokens erased).
  - `lean_native_rt_is_exclusive_obj` checks `!lean_is_scalar(a0) && lean_is_exclusive(a0)` before
    reading `m_rc`, matching `OmniEval`'s `evalPrimOp .isShared` and `evalGuard .isUniqueObj` on
    both heap pointers and tagged scalar immediates.
- **Not tested:** Concurrent multi-threaded `m_rc < 0` (`MT`) atomic reference-count transitions
  inside `OmniEval`, which models single-threaded positive reference counts (`rc ≥ 1`).

## Compiler CLI driver

### Initializer execution for frontend elaboration

`LeanNative/Driver/Main.lean`, 240 lines

- **Does:** Parses CLI commands (`lint`, `self-test`, `backend-plan`, `fast-check`, `emit-llvm`,
  `build-exe`, `optimize`, `census`) and invokes `unsafe Lean.enableInitializersExecution`
  immediately before running `Lean.Elab.runFrontend` on user `.lean` modules (again before each
  Wave 1 row program in `self-test`, because every `importModules` clears the flag).
- **Trusted:** `Lean.enableInitializersExecution` is Lean 4's standard driver hook enabling builtin
  parser/elaborator initializers when hosting `Lean.Elab.runFrontend` inside a standalone CLI binary.
  Pure compilation passes (`LCNFIngest`, `InlineCases`, `UnboxScalarTuple`, `PerceusReuse`,
  `WordPeephole`, `LLVMLower`, `VeIRValidator`, `FastCheck`, `Lint`) do not use `unsafe` or `partial`.
- **Not tested:** Elaborating untrusted third-party metaprograms that execute arbitrary `IO` inside
  `initialize` blocks during compilation.

### Nullary constant reads and project FFI calls

`LeanNative/IR/LCNFIngest.lean`, 820 lines\
`LeanNative/Driver/BuildExe.lean`, 399 lines

- **Does:** A call to a nullary non-extern constant becomes a call to `__lnir_const_<sym>`, and
  `BuildExe.constReadWrappers` appends `LEAN_EXPORT <cType> __lnir_const_<sym>(void) { return <expr>; }`
  to `stock.c` for each constant a native declaration reads. An `@[extern]` declared outside the
  toolchain (`Init`/`Std`/`Lean`/`Lake`) is called directly by its C name.
- **Trusted:**
  - `<expr>` is the expression `EmitC.emitLeanFunReference` emits for the constant: the
    `const lean_object*` of a simple ground value, `lean_<ty>_once(&sym, &sym_once, _init_sym)` for a
    closed term, and the global `sym` (set by the module initializer) otherwise.
  - A project FFI function's C signature is its impure signature with erased and world parameters
    dropped, as in the call `EmitC` emits.
- **Not tested:** Executing project FFI calls (`lean-sys`, `lean-ui`): `build-exe` does not link
  project C libraries, so those calls are exercised only by the coverage census.

### Fail-closed extern ingestion regression

`LeanNative/Tests/Wave1CoverageTests.lean`, 194 lines

- **Does:** Declares real `@[extern c inline "…"]`, `@[extern "…"]` and `@[extern inline "…"]`
  probes and asserts at elaboration time that `calleeInfo?` rejects the `c`-backend `inline` and
  `adhoc` entries core's `EmitC` cannot mirror, while `standard`, `opaque` and `none` still lower.
- **Trusted:** The `extern` markers are test fixtures only; no probe is called at runtime.
- **Not tested:** An `@[extern]` (adhoc) declaration in a C-compiled module, which core's own
  `EmitC` refuses to emit (`failed to emit extern application`); the adhoc entry is installed on a
  real declaration with `Lean.externAttr.setParam` and the environment is restored afterwards.

### Cone-audit rejection fixture

`LeanNative/Tests/AxiomConeTests.lean`, 235 lines

- **Does:** Declares a local `axiom coneProbeAxiom` and asserts at elaboration time that
  `auditCone` rejects a theorem reaching it through an instance and an auxiliary definition, and an
  inductive reaching it through its constructor list. A regression smoke test also checks that the
  walk reaches it from the inductive's recursor; this does not isolate the `recInfo.all` edge,
  because the recursor's type already names the inductive.
- **Trusted:** The axiom is a test fixture only. It is not in `pureKernelTheorems` or
  `bvDecideTheorems`, and no shipped or registered declaration depends on it.
- **Not tested:** Nothing beyond the probes above; the fixture is not imported by
  `LeanNative` or `LeanNativeProofs`.

## Bitvector SAT + LRAT kernel certificates (`bv_decide`)

### `lnir_wp`, lowering, Two-Mode Equivalence witnesses, word peepholes, and `VeIR` leaf LLVM proofs

`LeanNative/Proofs/WP.lean`, 97 lines\
`LeanNative/Proofs/IngestAndLoweringProofs.lean`, 405 lines\
`LeanNative/Proofs/Equivalence/CutpointSim.lean`, 196 lines\
`LeanNative/Proofs/Equivalence/DisposableSpec.lean`, 218 lines\
`LeanNative/Proofs/Passes/PassProofsAndMutants.lean`, 692 lines\
`LeanNative/Proofs/VeIRValidatorProofs.lean`, 232 lines

- **Does:**
  - `WP.lean` defines the `lnir_wp` weakest-precondition tactic over `OmniEval`.
  - `IngestAndLoweringProofs.lean` proves `LLVMLower` roundtrip soundness, runtime-ABI uniqueness,
    shift/division/signed-division lowering equivalence, lexical `jp` scoping, 1-to-1 `LCNF -> LNIR0`
    lowering soundness, and two-sided pre-mutation `guard` refinement vs. `forcedTrueGuardMutant` refutation.
  - `CutpointSim.lean` & `DisposableSpec.lean` prove the pure-kernel Cutpoint Simulation and
    Disposable Intermediate Specification `Phi` (`equiv_of_disposable_spec`) harnesses plus concrete
    64-bit `bv_decide` witnesses (`hashConeOpt_refines_parametric`, `diffSquares_equiv_via_phi`).
  - `PassProofsAndMutants.lean` proves pass soundness across `InlineCases`, `UnboxScalarTuple`,
    `PerceusReuse`, `WordPeephole` (`bv_decide` strength-reduction & bitwise identities), composed
    multi-pass `RefinesOn.trans`, and two-sided `aliasedReuseMutant_not_refines`.
  - `VeIRValidatorProofs.lean` proves `VeIRValidator ↔ LLVMAst.stepInstr` instruction agreement,
    symbolic `bv_decide` leaf `LLVMFn` refinement, and `veir_unmaskedShiftMutant_not_refines`.
- **Trusted:** Lean 4.36's `bv_decide` LRAT certificate checker (`Lean.Elab.Tactic.BVDecide`),
  which checks the SAT solver's unsatisfiability proof in Lean and records a scoped
  `._native.bv_decide.ax_*` kernel axiom (`0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
  `LeanNative/Proofs/AxiomAudit.lean` (`#verify_lean_native_axioms`) separates `pureKernelTheorems`
  (`only [propext, Classical.choice, Quot.sound]`, including `equiv_of_disposable_spec`,
  `cutpoint_extern_call_step`, `aliasedReuseMutant_not_refines`, and `veir_unmaskedShiftMutant_not_refines`)
  from `bvDecideTheorems` so `bv_decide` usage is explicitly accounted for per theorem.
- **Not tested:** Bitwidths beyond 64 bits (excluded from Core `LNIR0` scalar types by design).

## Not trusted

Checked directly in the pure Lean 4 kernel (`only [propext, Classical.choice, Quot.sound]`):
- `OmniEval` meta-theory (`OmniEval.mono`, `OmniEval.nonempty`, `OmniEval.conj`),
- Observational value-tree refinement (`RefinesOn.refl`, `RefinesOn.trans`, zero-rollback
  `RefinesOn.guard_intro`, `RefinesOn.guard_intro_general`),
- Two-Mode Equivalence meta-theorems (`refines_of_disposable_spec`, `equiv_of_disposable_spec`,
  `cutpoint_extern_call_step`, `cutpoint_inline_internal_step`),
- Pass & mutant theorems (`inlineAndCasesCtor_refines`, `unbox_box_roundtrip_i64`,
  `unbox_box_roundtrip_i32`, `rcBorrowCancel_refines`, `perceusSafeUpdate_refines`,
  `aliasedReuseMutant_not_refines`),
- `VeIRValidator ↔ LLVMAst` agreement and poison mutant refutation (`veir64_add_agrees_llvmAst`,
  `veir64_xor_agrees_llvmAst`, `veir_unmaskedShiftMutant_not_refines`),
- Lossless `LLVMAst` pretty-printer/parser inversion (`ppModule_roundtrip`,
  `lowerModuleChecked_parse_pp`, `lowerDeclChecked_parse_pp`),
- Closed `RuntimeAbi` registry uniqueness and fail-closed validation (`allRuntimeShimAbis_noDup`,
  `validateRuntimeShimCall_sound`, `validateRuntimeShimCall_rejects_bad_arity_and_ret`),
- Two-sided mutant refutation (`forcedTrueGuardMutant_not_refines`),
- External formal bisimulation bridges (`verification/lean-mlir-bridge` against `opencompl/lean-mlir`,
  `verification/lnsym-bridge` against `leanprover/LNSym`, and `verification/sail-riscv-bridge`
  against `opencompl/sail-riscv-lean`).
