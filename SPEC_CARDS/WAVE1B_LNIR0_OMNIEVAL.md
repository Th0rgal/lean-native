# Spec Card — Wave 1B: Clean-Room `LNIR0`, `OmniEval`, `RefinesOn.guard_intro` & Verified `LLVMLower`

## 1. Covered Files & Boundary

- **Core IR & Ingest**:
  - `LeanNative/IR/Types.lean` (`ScalarTy`, `LNIRType`, `VarId`, `JoinPointId`, `Addr`, `TargetArch`)
  - `LeanNative/IR/LNIR0.lean` (`Lit`, `PrimOp`, `GuardCond`, `Alt`, `Code`, `Decl`, `Module`)
  - `LeanNative/IR/LCNFIngest.lean` (`lowerImpureCode`, `lowerImpureDecl`, `ingestEnvironment`)
- **Semantics & Equivalence**:
  - `LeanNative/Semantics/HeapAndPrim.lean` (`Val`, `HeapObj`, `Heap`, `heapAlloc`, `heapRcInc`, `heapRcDec`, `heapReuse`, `evalPrimOp`, `evalGuard`, `matchCases`)
  - `LeanNative/Semantics/OmniEval.lean` (`ProgEnv`, `OmniEval`)
  - `LeanNative/Semantics/Equiv.lean` (`ValTree`, `denote`, `observe`, `ObsEquiv`, `ObsClosed`, `OmniEval.{mono,nonempty,conj}`, `RefinesOn`, `RefinesOn.{refl,trans,guard_intro,guard_intro_general}`)
- **Verified LLVM Lowering & Runtime ABI**:
  - `LeanNative/Backend/RuntimeAbi.lean` (`RuntimeShimAbi`, `allRuntimeShimAbis`, `validateRuntimeShimCall`)
  - `LeanNative/Backend/LLVMLower.lean` (`lowerDeclChecked`, `lowerModuleChecked`)
- **Proofs & Axiom Audit**:
  - `LeanNative/Proofs/WP.lean` (`lnir_wp`, `xorSwapFirstCode_correct`)
  - `LeanNative/Proofs/IngestAndLoweringProofs.lean`
  - `LeanNative/Proofs/AxiomAudit.lean` (`#verify_lean_native_axioms`)

## 2. Plain-Lean Domain Requirements

| Requirement | Lean Declaration | Guarantee |
| :--- | :--- | :--- |
| **Single-derivation safety + result adequacy** | `inductive OmniEval` (`OmniEval.lean`) | `OmniEval prog env jps h c Q` holds iff `c` cannot get stuck/crash from `(env, jps, h)` and every possible outcome `(v, h')` returns a `valWellFormed h' v` value satisfying `Q v h'`. |
| **Non-vacuity & determinism** | `OmniEval.nonempty`, `OmniEval.conj` (`Equiv.lean`) | Under `ExternSerial` / `ExternDet`, every `OmniEval` derivation witnesses `∃ v h', Q v h'` and merges `Q1` and `Q2` into `Q1 ∧ Q2`. |
| **Address-independent heap equivalence** | `ObsEquiv` (`Equiv.lean`) | `observe roots v1 h1 = observe roots v2 h2` compares the canonical `ValTree` of the return value and the liveness + `ValTree` of every caller-held root in `roots`, quotienting scratch allocation addresses so `RefinesOn.trans` composes sequentially. |
| **Zero-rollback pre-mutation guard** | `RefinesOn.guard_intro` (`Equiv.lean`) | Because `evalGuard cond env h : Option Bool` is pure and read-only, when `(evalGuard cond env h).isSome = true` on `Admitted` inputs, `.guard cond fast ref` falls back to `ref` on `false` with zero state rollback and hands `evalGuard cond env h = some true` to the `fast` refinement obligation. |
| **Dangling-child-safe Perceus `reuse`** | `heapReuse` (`HeapAndPrim.lean`) | Drops `o.objs` from `h.eraseCell a` *before* checking `objs.all (valWellFormed hDropped)` and checks exact scalar-type layout `o.scalars.map Prod.fst == scalars.map Prod.fst`, preventing dangling un-incremented child pointers and self-alias cycles. |
| **Verified-only `LLVMAst` lowering** | `lowerModuleChecked_parse_pp` (`IngestAndLoweringProofs.lean`) | Every `LLVMModule` accepted by `lowerModuleChecked` inverts `LLVMAst.PP.ppModule` identically via `LLVMAst.parseModule` (`0` string-interpolation fallback), with explicit zero-div and shift-mask guards. |
| **Closed runtime ABI** | `allRuntimeShimAbis_noDup`, `validateRuntimeShimCall_sound` | Every `lean_native_rt_*` call emitted by `LLVMLower` is validated against a duplicate-free registry checked in CI against `runtime/lean_native_rt.c`. |

## 3. Reachable Concrete Positive Traces

1. **1-to-1 Impure LCNF Ingest → `OmniEval` + `lnir_wp`**:
   - `sampleImpureAddOneLCNF_lowers_1to1`: `lowerImpureDecl sampleImpureAddOneLCNF "" = .ok loweredInc64Expected` (real `Lean.Compiler.LCNF.Decl .impure` for `UInt64.add x 1`).
   - `loweredInc64_omni_sound`: proves `OmniEval prog [(0, .word .i64 x)] [] h loweredInc64Expected.body (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = h)` for all 64-bit machine words `x`.
2. **Lossless `LNIR0 → LLVMAst` Lowering Witness**:
   - `absDiffSampleDecl_lowered_nonvacuous`: `(lowerDeclChecked absDiffSampleDecl .x86_64).isSome = true`, feeding `lowerDeclChecked_parse_pp`.
3. **Guarded Fast-Path Refinement**:
   - `divOneFastGuardCode_refines`: proves `RefinesOn prog prog AdmittedTwoWords divRefCode divOneFastGuardCode` where `y == 1` bypasses `udiv` and `y ≠ 1` executes `divRefCode` with zero rollback.

## 4. Epistemic Partition

### Proved (`kernel-checked`, audited by `#verify_lean_native_axioms`)
- **Pure Lean kernel (`only [propext, Classical.choice, Quot.sound]`)**: `ExternSerial.empty`, `ExternDet.empty`, `OmniEval.mono`, `OmniEval.nonempty`, `OmniEval.conj`, `RefinesOn.refl`, `RefinesOn.trans`, `RefinesOn.guard_intro`, `RefinesOn.guard_intro_general`, `ppModule_roundtrip`, `lowerModuleChecked_parse_pp`, `lowerDeclChecked_parse_pp`, `absDiffSampleDecl_lowered_nonvacuous`, `allRuntimeShimAbis_noDup`, `validateRuntimeShimCall_sound`, `validateRuntimeShimCall_rejects_bad_arity_and_ret`, `safeDiv64_udiv_eq_lnir`, `safeDiv64_urem_eq_lnir`, `sampleImpureAddOneLCNF_lowers_1to1`, `forcedTrueGuardMutant_not_refines`.
- **Lean kernel + `bv_decide` LRAT certificate (`TRUSTED.md` line-locked)**: `xorSwapFirstCode_correct`, `safeShift64_shl_eq_lnir`, `safeShift64_lshr_eq_lnir`, `loweredInc64_omni_sound`, `divOneFastGuardCode_refines`.

### Counterexample / Mutant-Refuted
- `forcedTrueGuardMutant_not_refines`: proves `¬ RefinesOn {} {} AdmittedTwoWords divRefCode forcedTrueGuardMutant` on concrete witness `(a = 10, b = 2)` where forcing the pre-mutation guard to `.constBool true` returns `10 ≠ 5`.
- `validateRuntimeShimCall_rejects_bad_arity_and_ret`: proves wrong-arity `[.ptr]` and wrong-return `.int .i64` calls to `lean_native_rt_nat_add` fail closed (`= false`).

### Unchecked (Caller Obligations & TCB — listed in [`TRUSTED.md`](../TRUSTED.md))
- Lean 4.36 frontend elaboration (`Lean.Elab.runFrontend`), LCNF generation, `bv_decide` LRAT checker, `runtime/lean_native_rt.c` forwarding to `<lean/lean.h>`, and host `clang` / `objcopy` / linker toolchain.
- Whole-function end-to-end simulation from `OmniEval` across `LLVMLower` CFGs into `LLVMAst.execModule` for arbitrary heap-allocating functions (per-instruction `LLVMAst ↔ opencompl/lean-mlir` bisimulation is proved in `verification/lean-mlir-bridge/`, and division/shift lowering lemmas + lossless `parseModule ∘ ppModule` inversion are proved in `IngestAndLoweringProofs.lean`).

### Outside Scope (Wave 1B)
- Default optimization passes (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`), Cutpoint Simulation + Disposable Intermediate Spec `Phi` harness, `VeIR` leaf LLVM validator, and the offline `lean-native optimize` certificate generator (scheduled for **Wave 2B**).
- Multi-threaded shared-heap `m_rc < 0` atomic RC concurrency and floating-point IEEE-754 NaN payload canonicalization inside Core `LNIR0`.
