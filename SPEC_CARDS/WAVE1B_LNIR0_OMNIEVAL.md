# Spec Card — Wave 1B: Clean-Room `LNIR0`, `OmniEval`, `RefinesOn.guard_intro` & Verified `LLVMLower`

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `main @ e6303dcc40ccef9e04ab05daf7219e1ebb39e380`
- **Track**: Wave 1B (`feat/v2-wave1b-lnir0-omnieval`)

## 1. Covered Files & Boundary

- **Core IR & Ingest**:
  - `LeanNative/IR/Types.lean` (`ScalarTy`, `LNIRType`, `VarId`, `JoinPointId`, `Addr`, 64-bit `TargetArch`)
  - `LeanNative/IR/LNIR0.lean` (`Lit`, `PrimOp`, `GuardCond`, `Alt`, `Code`, `Decl`, `Module`)
  - `LeanNative/IR/LCNFIngest.lean` (`classifyImpureType?`, `lowerImpureCode`, `lowerImpureDecl`, `ingestLocalImpureModule`)
- **Semantics & Equivalence**:
  - `LeanNative/Semantics/HeapAndPrim.lean` (`Val`, `HeapObj`, `Heap`, `JPEntry`, `heapAlloc`, `heapRcInc`, `heapRcDec`, `heapReuse`, `lookupScalarAtByte?`, `evalPrimOp`, `evalGuard`, `matchCases`)
  - `LeanNative/Semantics/OmniEval.lean` (`ProgEnv`, `OmniEval`)
  - `LeanNative/Semantics/Equiv.lean` (`ValTree`, `denote`, `observe`, `ObsEquiv`, `ObsClosed`, `OmniEval.{mono,nonempty,conj}`, `RefinesOn`, `RefinesOn.{refl,trans,guard_intro,guard_intro_general}`)
- **Verified LLVM Lowering & Closed Runtime ABI**:
  - `LeanNative/Backend/RuntimeAbi.lean` (`RuntimeShimAbi`, `allRuntimeShimAbis`, `validateRuntimeShimCall`)
  - `LeanNative/Backend/LLVMLower.lean` (`emitRtCall`, `lowerDeclChecked`, `lowerModuleChecked`)
- **Proofs & Axiom Audit**:
  - `LeanNative/Proofs/WP.lean` (`lnir_wp`, `xorSwapFirstCode_correct`)
  - `LeanNative/Proofs/IngestAndLoweringProofs.lean`
  - `LeanNative/Proofs/AxiomAudit.lean` (`#verify_lean_native_axioms`)

## 2. Plain-Lean Domain Requirements

| Requirement | Lean Declaration | Guarantee |
| :--- | :--- | :--- |
| **Single-derivation safety + termination + adequacy** | `inductive OmniEval` (`OmniEval.lean`) | `OmniEval prog env jps h c Q` holds iff executing `c` from `(env, jps, h)` encounters zero UB, terminates, and every reachable outcome `(v, h')` returns a `valWellFormed h' v` value satisfying `Q v h'`. |
| **Lexical join-point scoping** | `JPEntry` & `OmniEval.{jp,jmp}` | Each join point captures both `capEnv` and `capJps`, preventing dynamic capture by inner shadowed join points while permitting tail-recursive self-jumps (`lexicalJpShadowCode_returns_outer`). |
| **Non-vacuity & determinism** | `OmniEval.nonempty`, `OmniEval.conj` (`Equiv.lean`) | Under `ExternSerial` / `ExternDet`, every `OmniEval` derivation witnesses `∃ v h', Q v h'` and merges `Q1` and `Q2` into `Q1 ∧ Q2`. |
| **Address-independent heap equivalence** | `ObsEquiv` (`Equiv.lean`) | `observe roots v1 h1 = observe roots v2 h2` compares the canonical `ValTree` of the return value and the liveness + `ValTree` of every caller-held root in `roots`, quotienting scratch allocation addresses so `RefinesOn.trans` composes sequentially. |
| **Zero-rollback pre-mutation guard** | `RefinesOn.guard_intro` (`Equiv.lean`) | Because `evalGuard cond env h : Option Bool` is pure and read-only, when `(evalGuard cond env h).isSome = true` on `Admitted` inputs, `.guard cond fast ref` falls back to `ref` on `false` with zero state rollback and hands `evalGuard cond env h = some true` to the `fast` refinement obligation. |
| **Dangling-child-safe Perceus `reuse`** | `heapReuse` (`HeapAndPrim.lean`) & `lean_native_rt_reuse_or_alloc_ctor` | Drops `o.objs` from `h.eraseCell a` *before* checking `objs.all (valWellFormed hDropped)` and exact layout when `rc == 1` (reusing `slot` in place in C when exclusive and size-compatible), and delegates shared `rc > 1` slots to `heapRcDec` + `heapAlloc`. |
| **Verified-only `LLVMAst` lowering** | `lowerModuleChecked_parse_pp` (`IngestAndLoweringProofs.lean`) | Every `LLVMModule` accepted by `lowerModuleChecked` uses globally fresh SSA definitions, demand-driven reachable JP worklists, strict operand/return/PHI type checks, and inverts `LLVMAst.PP.ppModule` identically via `LLVMAst.parseModule` (`0` string fallback). |
| **Two-way closed runtime ABI** | `emitRtCall`, `allRuntimeShimAbis_noDup`, `validateRuntimeShimCall_sound` | Every built-in and user `lean_native_rt_*` call emitted by `LLVMLower` passes `validateRuntimeShimCall` against a duplicate-free 39-shim registry enforced in 1-to-1 bijection with `runtime/lean_native_rt.c` by `scripts/check_runtime_abi_sync.py`. |

## 3. Reachable Concrete Positive Traces

1. **1-to-1 Impure LCNF Ingest → `OmniEval` + `lnir_wp`**:
   - `sampleImpureAddOneLCNF_lowers_1to1`: `lowerImpureDecl sampleImpureAddOneLCNF "" = .ok loweredInc64Expected`.
   - `loweredInc64_omni_sound`: proves `OmniEval prog [(0, .word .i64 x)] [] h loweredInc64Expected.body (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = h)` for all 64-bit machine words `x`.
2. **Direct `evalPrimOp` Division/Remainder & Shift Agreement**:
   - `safeDiv64_udiv_eq_lnir`, `safeDiv64_urem_eq_lnir`, `safeSDiv64_eq_evalPrimOp`, `safeSRem64_eq_evalPrimOp`, `safeSDiv1_eq_evalPrimOp`, `safeSRem1_eq_evalPrimOp`, `safeShift64_shl_eq_lnir`, `safeShift64_lshr_eq_lnir`.
3. **Lexical Join-Point Scoping & Lossless `LNIR0 → LLVMAst` Lowering**:
   - `lexicalJpShadowCode_returns_outer` + `absDiffSampleDecl_lowered_nonvacuous`.
4. **Guarded Fast-Path Refinement**:
   - `divOneFastGuardCode_refines`: proves `RefinesOn prog prog AdmittedTwoWords divRefCode divOneFastGuardCode`.

## 4. Epistemic Partition

### Proved (`kernel-checked`, audited by `#verify_lean_native_axioms`)
- **Pure Lean kernel (`only [propext, Classical.choice, Quot.sound]`)**: `ExternSerial.empty`, `ExternDet.empty`, `OmniEval.mono`, `OmniEval.nonempty`, `OmniEval.conj`, `RefinesOn.refl`, `RefinesOn.trans`, `RefinesOn.guard_intro`, `RefinesOn.guard_intro_general`, `ppModule_roundtrip`, `lowerModuleChecked_parse_pp`, `lowerDeclChecked_parse_pp`, `absDiffSampleDecl_lowered_nonvacuous`, `allRuntimeShimAbis_noDup`, `validateRuntimeShimCall_sound`, `validateRuntimeShimCall_rejects_bad_arity_and_ret`, `safeShift64_shl_eq_lnir`, `safeShift64_lshr_eq_lnir`, `safeDiv64_udiv_eq_lnir`, `safeDiv64_urem_eq_lnir`, `safeSDiv64_eq_evalPrimOp`, `safeSRem64_eq_evalPrimOp`, `lexicalJpShadowCode_returns_outer`, `sampleImpureAddOneLCNF_lowers_1to1`, `forcedTrueGuardMutant_not_refines`.
- **Lean kernel + `bv_decide` LRAT certificate (`TRUSTED.md` line-locked)**: `xorSwapFirstCode_correct`, `safeSDiv1_eq_evalPrimOp`, `safeSRem1_eq_evalPrimOp`, `loweredInc64_omni_sound`, `divOneFastGuardCode_refines`.

### Counterexample / Mutant-Refuted
- `forcedTrueGuardMutant_not_refines`: proves `¬ RefinesOn {} {} AdmittedTwoWords divRefCode forcedTrueGuardMutant` on concrete witness `(a = 10, b = 2)`.
- `validateRuntimeShimCall_rejects_bad_arity_and_ret`: proves wrong-arity `[.ptr 0]` and wrong-return `.int .i64` calls to `lean_native_rt_nat_add` fail closed (`= false`).

### Unchecked (Caller Obligations & TCB — listed in [`TRUSTED.md`](../TRUSTED.md))
- Lean 4.36 frontend elaboration (`Lean.Elab.runFrontend`), LCNF generation, `bv_decide` LRAT checker, `runtime/lean_native_rt.c` forwarding to `<lean/lean.h>`, and host `clang` / `objcopy` / linker toolchain.
- Note on `BackendReceipt.provedDecls` (`ast_roundtrip_verified_decls`): in `lean-native build-exe` / `backend-plan`, `proved_decls` accounts for declarations lowered exclusively through the `ppModule_roundtrip`-verified `LLVMAst` pipeline (zero string fallback, zero `@llvm.trap`). Whole-function semantic simulation from `OmniEval` across `LLVMLower` CFGs into `LLVMAst.execModule` for arbitrary heap-allocating functions is unchecked in Wave 1B; per-cone semantic pass equivalence (`OmniEval` `RefinesOn` and `VeIR` leaf bitvector certificates) is verified separately in Wave 2B (`LeanNativeProofs` + `lean-native optimize` `certs/`).

### Outside Scope (Wave 1B)
- Default optimization passes (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`), Cutpoint Simulation + Disposable Intermediate Spec `Phi` harness, `VeIR` leaf LLVM validator, and the offline `lean-native optimize` certificate generator (delivered in **Wave 2B**).
- Multi-threaded shared-heap `m_rc < 0` atomic RC concurrency and floating-point IEEE-754 arithmetic (`Float`/`Float32` declarations delegate cleanly to stock Lake/LLVM in `--backend=hybrid`).
