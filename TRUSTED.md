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
  `lean_string_validate_utf8`, `lean_string_from_utf8_unchecked`). `BuildExe` resolves a
  pre-compiled `lean_native_rt.bc` (for `--lto=thin`) or `lean_native_rt.o` (for `--lto=off`) when
  installed in the runtime search path, falling back to compiling `runtime/lean_native_rt.c` to
  bitcode and linking it into `lnir.o` with `-mlink-builtin-bitcode`.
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
  - `clang -O2 -DNDEBUG` lowers `runtime/lean_native_rt.c` faithfully to the LLVM IR whose core
    `box`/`unbox`, `box_uint32`/`unbox_uint32`, `is_scalar`, `is_exclusive_obj` (tagged scalar and
    heap `m_rc` branches), and `ctor_get_uint64`/`ctor_set_uint64` bodies are proved in
    `RuntimeShimLLVMProofs`. `ParsedObjRuntime` models the 8-byte `HeapMemS` header (unconstrained
    `m_cs_sz`), fresh allocation and single-threaded RC fast path. Heap stays L2: C forwarders
    delegate to `libleanshared`; linked allocation and recursive `lean_del_object` remain trusted.
- **Not tested:** Concurrent multi-threaded `m_rc < 0` (`MT`) atomic reference-count transitions
  inside `OmniEval`, which models single-threaded positive reference counts (`rc ≥ 1`).

## Compiler CLI driver

### Initializer execution for frontend elaboration

`LeanNative/Driver/Main.lean`, 451 lines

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

`LeanNative/IR/LCNFIngest.lean`, 823 lines\
`LeanNative/Driver/BuildExe.lean`, 935 lines

- **Does:** A call to a nullary non-extern constant becomes a call to `__lnir_const_<sym>`, and
  `BuildExe.constReadWrappers` appends `LEAN_EXPORT <cType> __lnir_const_<sym>(void) { return <expr>; }`
  to `stock.c` for each constant a native declaration reads. An `@[extern]` declared outside the
  toolchain (`Init`/`Std`/`Lean`/`Lake`) is called directly by its C name. `BuildExe.withImportedOlean`
  also invokes `unsafe Lean.enableInitializersExecution` before `Lean.importModules` when hydrating
  impure LCNF from pre-elaborated `.olean` artifacts (`--from-olean` / `LEAN_NATIVE_USE_PREBUILT_OLEAN=1`).
- **Trusted:**
  - `<expr>` is the expression `EmitC.emitLeanFunReference` emits for the constant: the
    `const lean_object*` of a simple ground value, `lean_<ty>_once(&sym, &sym_once, _init_sym)` for a
    closed term, and the global `sym` (set by the module initializer) otherwise.
  - A project FFI function's C signature is its impure signature with erased and world parameters
    dropped, as in the call `EmitC` emits.
- **Not tested:** Executing project FFI calls (`lean-sys`, `lean-ui`): `build-exe` does not link
  project C libraries, so those calls are exercised only by the coverage census.

### Countdown source eligibility

`LeanNative/Tests/CountdownAttributes.lean`, 63 lines

- **Does** check that the source observer rejects compiler replacements on local declarations
  and a local rewrite of an explicitly referenced imported operation.
- **Trusted** declarations use `implemented_by` and inline `extern` only as test fixtures.
  The tests run during elaboration and never invoke external code.
- **Not tested** here are replacements hidden inside imported definitions and emitted machine code.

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
- **Trusted:** The axiom is a test fixture only. It is not in `pureKernelTheorems`,
  and no shipped or registered declaration depends on it.
- **Not tested:** Nothing beyond the probes above; the fixture is not imported by
  `LeanNative` or `LeanNativeProofs`.

## Not trusted

`benchmarks/g10_progressive.c`, 117 lines

Standalone OpenMP benchmark compiled by `benchmarks/g10_progressive_bench.py`.
Only the measurements rely on GCC, OpenMP and the host clock. The driver checks
native results against serial computations and a Lean affine fixture.

`runtime/lean_native_par_rt.c`, 81 lines

Standalone G10 measurement driver, compiled only by `benchmarks/g10_scaling.py`.
It is not linked into the compiler or its generated executables. Neither the kernel
proofs nor compiler correctness rely on this driver. Its results depend on the host
C compiler, POSIX threads and clock, and are checked against an independent oracle.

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
- Interprocedural `ObjPipe` `ByteMem` (`HeapMemS`) simulation across internal scalar DAG callees and
  parsed `<lean/lean.h>` core runtime shim LLVM IR (`pipeline_lower_sim_fn_obj_calls_mem`,
  `sipRoundV1Boxed_pipeline_bytemem_correct`, `sipRoundV1Boxed_emitted_llvm_bytemem_correct`,
  `coreRuntimeShimsLL_parses`, `unmaskedExclusiveMutantLL_parses`,
  `rt_llvm_box_unbox_uint32_roundtrip`, `rt_llvm_box_unbox_uint64_roundtrip`,
  `rt_llvm_is_exclusive_obj_tagged_scalar_safe`, `rt_llvm_is_exclusive_obj_heap_rc`,
  `rt_llvm_ctor_set_get_uint64_roundtrip`, `rt_llvm_ctor_set_get_uint64_offset_roundtrip`,
  `rt_llvm_is_exclusive_unmasked_mutant_refuted`),
- Two-sided mutant refutation (`forcedTrueGuardMutant_not_refines`),
- External formal bisimulation bridges (`verification/lean-mlir-bridge` against `opencompl/lean-mlir`,
  `verification/lnsym-bridge` against `leanprover/LNSym`, and `verification/sail-riscv-bridge`
  against `opencompl/sail-riscv-lean`).
