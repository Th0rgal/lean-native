# Spec Card — Wave 2B: Verified Default Passes, Two-Mode Equivalence, `VeIR` Leaf LLVM Validator & Offline `optimize`

- **Repository**: `Th0rgal/lean-native`
- **Track**: Wave 2B (`feat/v2-wave2b-passes-equiv-hybrid-optimize`)

## 1. Covered Files & Boundary

- **4 Deterministic Default Passes (`LeanNative/Transform/`)**:
  - `LeanNative/Transform/InlineCases.lean` (Pass 1: DAG call-cone inlining + `cases`-of-`ctor`/`lit`)
  - `LeanNative/Transform/UnboxScalarTuple.lean` (Pass 2: scalar `box`/`unbox` roundtrip & non-escaping flat tuple unboxing)
  - `LeanNative/Transform/PerceusReuse.lean` (Pass 3: RC borrow pair cancellation & `rc == 1` `reuse` fusion)
  - `LeanNative/Transform/WordPeephole.lean` (Pass 4: algebraic, bitwise & power-of-2 strength-reduction peepholes)
  - `LeanNative/Transform/Pipeline.lean` (`defaultPasses` wiring all 4 passes sequentially with `PassStepReceipt` hashes)
- **Two-Mode Equivalence & Pass/Mutant Proofs (`LeanNative/Proofs/`)**:
  - `LeanNative/Proofs/Equivalence/CutpointSim.lean` (Mode 1: `cutpoint_extern_call_step`, `cutpoint_inline_internal_step`, `hashConeOpt_refines_parametric`)
  - `LeanNative/Proofs/Equivalence/DisposableSpec.lean` (Mode 2: `PhiDetObsOn`, `refines_of_disposable_spec`, `equiv_of_disposable_spec`, `diffSquares_equiv_via_phi`)
  - `LeanNative/Proofs/Passes/PassProofsAndMutants.lean` (`inlineAndCasesCtor_refines`, `unbox_box_roundtrip_i64`, `rcBorrowCancel_refines`, `perceusSafeUpdate_refines`, two-sided `aliasedReuseMutant_not_refines`, `peephole_*`, `multiPassPipeline_refines`)
- **Hybrid Graduation, `VeIR` Leaf LLVM Validator & Offline `optimize` Loop**:
  - `LeanNative/IR/LCNFIngest.lean` (`matchRuntimeShimFap?` graduating `Nat`/`Array` `p5_lane4_coverage_and_lto.json` cones through `--backend=hybrid`)
  - `LeanNative/Backend/VeIRValidator.lean` + `LeanNative/Proofs/VeIRValidatorProofs.lean` (`evalVeIRLeafFn`, `VeIRLeafRefines2`, `veir64_add_agrees_llvmAst`, `veir_xorDirect_refines_xorViaArith`, `veir_unmaskedShiftMutant_not_refines`)
  - `LeanNative/Driver/Optimize.lean` (`lean-native optimize`: hot-cone profiler -> `<1 ms` `FastCheck` filter -> Stage-1 `@[csimp]` pure-Lean replacement module + Stage-2/3 `certs/` Lake target with `private theorem` certificates proved by `simp only` over kernel-checked `BitVec` lemmas + 11-run interleaved A/B + A/A control `certs/receipts.json`)

## 2. Plain-Lean Domain Requirements

| Requirement | Lean Declaration | Guarantee |
| :--- | :--- | :--- |
| **Disposable intermediate spec `Phi` (`0` TCB leak)** | `equiv_of_disposable_spec` (`DisposableSpec.lean`) | If `cRef |= Phi` and `cOpt |= Phi` for an observably deterministic `Phi` (`PhiDetObsOn Admitted Phi`) under `ExternSerial` + `ExternDet`, then `EquivOn progRef progOpt Admitted cRef cOpt` holds in both directions — `Phi` does not appear in `EquivOn` and never enters the TCB. |
| **Cutpoint simulation across external calls** | `cutpoint_extern_call_step` (`CutpointSim.lean`) | When `cRef` and `cOpt` reach an external call cutpoint `fn` with equal argument values and heap, refinement holds parametrically over *every* external oracle `prog.extCall`. |
| **Perceus alias safety vs. `aliasedReuseMutant`** | `perceusSafeUpdate_refines`, `aliasedReuseMutant_not_refines` (`PassProofsAndMutants.lean`) | Incrementing a caller-aliased reference before `reuse` preserves every caller root's `ValTree`, whereas omitting the alias `rcInc` (`aliasedReuseMutant`) clobbers caller root `0` in-place and is kernel-refuted (`¬ RefinesOn`). |
| **Sequential pass composition** | `multiPassPipeline_refines` (`PassProofsAndMutants.lean`) | Pass refinements compose directly via `RefinesOn.trans` over quotient `ObsEquiv`. |
| **`VeIR` poison-aware leaf LLVM validation** | `VeIRLeafRefines2`, `veir64_*_agrees_llvmAst` (`VeIRValidatorProofs.lean`) | `evalVeIRLeafFn` models LLVM `poison` (`VeIRWord.poison`) vs. UB (`.ub`) over `BitVec` operations reducible by `bv_decide` and agrees with `LLVMAst.stepInstr` across defined, overshift-to-poison, and poison-operand shifts. |
| **Offline split-certificate `optimize` loop** | `runOptimizePipeline` (`Optimize.lean`) | Runs zero LLMs during builds; filters cones fail-closed via `<1 ms` `FastCheck`; emits C-FFI-free Stage-1 `@[csimp]` pure-Lean modules (`0` compiler deps, expanding internal call cones) and Stage-2/3 `certs/` `private theorem` certificates + 11-run interleaved A/B + A/A `receipts.json` (`beats_control_2x ↔ error_count == 0 ∧ work_units_matched ∧ digests_matched ∧ ab_gain > 0 ∧ ab_gain >= 2 * aa_spread`). |

## 3. Reachable Concrete Positive Traces

1. **Disposable Spec `Phi` Kernel Equivalence**: `diffSquares_equiv_via_phi` proves `(a + b)^2 - (a - b)^2` equivalent to `(a * b) <<< 2` across all `2^128` 64-bit inputs via `equiv_of_disposable_spec`, erasing `diffSquaresPhi` completely from the theorem type.
2. **Parametric Cutpoint Simulation**: `hashConeOpt_refines_parametric` proves pre-call strength reduction (`x + x → x <<< 1`) and post-call algebraic cancellation (`(h + y) - y → h`) around an opaque external call `"ext_hash_u64"` for *all* external oracles `prog`.
3. **4-Pass Composed Pipeline**: `multiPassPipeline_refines` composes `InlineCases` + `UnboxScalarTuple` (`inlineAndCasesCtor_refines`) with `WordPeephole` (`callerCtorCasesOpt_to_peephole`) via `RefinesOn.trans`.
4. **`VeIR` Leaf LLVM TV**: `veir_xorDirect_refines_xorViaArith` proves `(a | b) - (a & b)` refined by `a ^ b` at the `LLVMFn` SSA level across all `2^128` 64-bit inputs.

## 4. Epistemic Partition

### Proved (`kernel-checked`, audited by `#verify_lean_native_axioms`)
- **Pure Lean kernel (`only [propext, Classical.choice, Quot.sound]`)**: `refines_of_disposable_spec`, `equiv_of_disposable_spec`, `cutpoint_extern_call_step`, `cutpoint_inline_internal_step`, `inlineAndCasesCtor_refines`, `unbox_box_roundtrip_i64`, `unboxExec_i64_refines`, `unbox_box_roundtrip_i32`, `rcBorrowCancel_refines`, `perceusSafeUpdate_refines`, `perceusInPlaceExec_refines`, `aliasedReuseMutant_not_refines`, `veir64_add_agrees_llvmAst`, `veir64_xor_agrees_llvmAst`, `veir64_shl_inrange_agrees_llvmAst`, `veir64_shl_overshift_agrees_llvmAst`, `veir64_shl_poison_lhs_agrees_llvmAst`, `veir_unmaskedShiftMutant_not_refines`.
- **Lean kernel + `bv_decide` LRAT certificate (`TRUSTED.md` line-locked)**: `diffSquares_equiv_via_phi`, `hashConeOpt_refines_parametric`, `peephole_mul8_eq_shl3`, `peephole_udiv8_eq_lshr3`, `peephole_urem8_eq_band7`, `peephole_xor_cancel_right`, `peephole_not_not_neg_neg`, `callerCtorCasesOpt_to_peephole`, `multiPassPipeline_refines`, `optimizeModule_fourPass_exec_refines`, `veir_xorDirect_refines_xorViaArith`.

### Counterexample / Mutant-Refuted
- `aliasedReuseMutant_not_refines`: proves `¬ RefinesOn {} {} AdmittedLiveScalarBox perceusSafeUpdateCode aliasedReuseMutant` when caller retains root `0` (`42#64` clobbered in-place to `99#64`).
- `veir_unmaskedShiftMutant_not_refines`: proves `¬ VeIRLeafRefines2 llvmMaskedShiftFn llvmUnmaskedShiftMutantFn` on `(a = 1, b = 64)` where unmasked `shl i64` yields LLVM `poison`.

### Unchecked (Caller Obligations & TCB — listed in [`TRUSTED.md`](../TRUSTED.md))
- Whole-pass universal quantified soundness over arbitrary cyclic `jp`/`jmp` CFGs in `InlineCases.runModule` / `UnboxScalarTuple.runModule` / `PerceusReuse.runModule` / `WordPeephole.runModule`: per-transformation soundness theorems and concrete multi-pass `RefinesOn.trans` witnesses are kernel-proved, while `lean-native optimize` emits per-cone Stage-1 `@[csimp]` and Stage-2/3 `private theorem` proofs for eligible scalar cones that pass the timing gate. The receipt fields `certified` and `certified_cone_count` cover only landed, eligible cones after every selected cone renders, endpoint readback succeeds and stock Lean accepts both generated files. A rendering or elaboration failure aborts the batch and clears the owned artifacts and receipt. Independent untrusted kernel replay requires a separate audit.
- Host OS scheduling jitter during the 11-run interleaved A/B + A/A benchmark (mitigated by rejecting any speedup below `2 ×` the measured A/A control spread).

### Outside Scope
- Interprocedural heap escape analysis across indirect higher-order closure calls (`pap`/`fvar`, which remain delegated to stock Lake/LLVM in `--backend=hybrid`).
