# Spec Card — Wave 2 GPU Lowering: Metal Half

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `a7b0a170` (PR #24 base, `origin/main`); line references below are to the
  `fix/metal-wave2-b3-b4-b5-b6-b7` tree after `833d1bd` (B3–B7 fixes) and `58de0b8` (smoke).
- **Track**: `feat/wave2-gpu-metal`
- **Covered files**: `LeanNative/Metal/Syntax.lean`, `LeanNative/Metal/MapLowerProofs.lean`,
  `scripts/metal-smoke/**`, `.github/workflows/metal-device-smoke.yml`
  (built by `LeanNativeMetal`; `LeanNative/Proofs/AxiomAudit.lean` is **not** touched, so
  these theorems are not registered in `pureKernelTheorems`. Core `LeanNative` imports none
  of `LeanNative.Metal`.)
- **Frozen contracts**: `LeanNative/Semantics/Wave2Specs.lean`
  (`SPEC_CARDS/WAVE2_SIMD_GPU.md`), unmodified.

## Status: the Wave 2 GPU gate is OPEN

What is proved is listed below with its exact scope. Three things are **not** proved and keep
the gate open:

1. **The lane-stream lift.** Gate 2 is proved by AST read-back (`metalMapLane_refines`) plus a
   separate per-op agreement between the emitted MSL expressions and `evalPrimOp`
   (`lowerPrimOp_agrees`). No theorem chains the emitted `varDecl` statements through
   `execNonBarrierStmt` (`Eval.lean:1744`) to show that the running MSL lane stores the value
   `LaneBodyComputes` gives the source lane. The real-evaluator runs below cover concrete
   kernels and inputs only.
2. **The barrier theorems about the emitted text count tokens in the printed text.**
   `mslTextBarrierCount_stagedKernel` and friends count the marker `_barrier` in
   `ppMSLKernel k`; they do not parse MSL or say anything about a Metal compiler.
3. **No general `gpuKernelContract` theorem** for the lowered kernel over every launch.

The device smoke (below) runs on GitHub's `macos-15` runner, which exposes a **virtualised
Apple Paravirtual device**, not bare-metal Apple-silicon GPU hardware. It is a
compile-and-dispatch check of one kernel, not a proof.

### Spec Card: `LeanNative.Metal.MapLowerProofs`

- **Intent & violation harm:** Wave 2 lowers `LNIR0` `map`-shaped loops to Metal 3.0
  kernels. The MSL statements must read back to the lane body they came from, the lowered
  lane must compute the function `OmniEval` gives the source lane body, the MSL
  `if (tid < n)` guard must be the `LNIR0` `guard` (and must also cover the `in[tid]` load),
  and a kernel that drops its `threadgroup_barrier` or its `tid < n` predicate must be
  rejected. Each failure returns wrong data or reads out of bounds with no trap.

- **Accepted `map` shape (`lowerMapKernel`, `Syntax.lean:481`; characterised by
  `lowerMapKernel_spec`, `MapLowerProofs.lean:186`):** exactly one lane parameter of type
  `.scalar L.elem`; `lowerScalarTy L.elem` defined (`Syntax.lean:321`); variable ids in
  `v0 … v63`; and `laneBodyWF L.elem [p.id] L.body` (`Syntax.lean:445`), i.e. the body is
  `MapLaneBodyWF` (`MapLowerProofs.lean:142`): a straight-line chain of two-operand `letOp`s,
  **every `letOp` at the element type**, **in SSA form**, ending in `ret` of a defined variable.
  Ops are `add/sub/mul/band/bor/bxor/shl/lshr` (`lowerPrimOp`, `Syntax.lean:341`).
  `laneBodyWF` decides `MapLaneBodyWF` exactly (`laneBodyWF_sound` `:151`,
  `laneBodyWF_complete` `:162`).

- **Rejections added by this branch (all kernel-checked):**
  - **`.i1` (MSL `bool`)**: `lowerScalarTy .i1 = none` (`lowerScalarTy_i1` `:2231`). MSL
    `bool` addition saturates, `LNIR0` `i1` addition wraps (`bool_add_disagrees` `:2234`).
    `i1Loop_rejected` (`:345`), `lowerLaneBody_i1_rejected` (`:349`),
    `lowerStagedStencilKernel_i1` (`:615`). `usize` stays rejected (aliases `i64` in MSL);
    signed `ashr` is not lowered.
  - **Mixed width (B6)**: a `letOp` whose type is not the element type.
    `mixedLoop_rejected` (`:369`), `laneBodyWF_letOp_ne` (`:372`). Evidence that it mattered:
    the source lane is stuck (`mixedBody_source_stuck` `:378`) while the unchecked kernel
    stores `144 = 400 mod 256` on the real evaluator (`mixedKernelUnchecked_truncates`
    `:545`).
  - **Non-SSA (B3)**: redefining the parameter, duplicate result, use before def, undefined
    return. `reusedParam_rejected`, `dupDst_rejected`, `useBeforeDef_rejected`,
    `retUndef_rejected` (`:506-509`), generic `laneBodyWF_redef` (`:512`),
    `laneBodyWF_undef` (`:518`). The statement lowering alone accepted all four
    (`nonSSA_lowerLaneBody_accepted` `:500`); the unchecked use-before-def kernel fails with
    `unboundIdentifier "v2"` on the real evaluator (`useBeforeDefUnchecked_unbound` `:536`).
  - **Load outside the guard (B4)**: the kernel now loads `in[tid]` inside `if (tid < n)`.
    With `in` sized exactly `n = 2` on 4 lanes, the lowered kernel completes with
    `[2, 4, 9, 9]` (`doubleKernel_guardedLoad_run` `:465`, `decide +kernel`) while the
    hoisted-load mutant traps `outOfBoundsLoad .device 0 2`
    (`hoistLoad_doubleKernel_outOfBounds` `:472`).

- **Requirement mapping:**
  - **Gate 1 (lowering round-trip)** -> `laneVarNames` / `mslVarName` / `parseVarName`
    (`Syntax.lean:307-315`), `laneVarNames_roundtrip` (`:31`), `mslVarName_lt` (`:35`),
    `parseVarName_mslVarName` (`:40`), `readbackScalarTy_lowerScalarTy` (`:48`),
    `readbackPrimOp_lowerPrimOp` (`:55`), `readbackLane_store` (`:68`),
    `readbackLane_varDecl` (`:75`), `readbackLane_lowerLaneBody` (`:92`),
    `MSLBlock.toList_ofList` (`:177`), `mslLaneCode_lowerMapKernel` (`:223`),
    `mslMapLaneCode_lowerMapKernel` (`:232`). Each takes only `lowerMapKernel L = some k`.
  - **Gate 1 (`OmniEval` refinement, on the read-back `Code`)** -> `evalLaneCode`
    (`Syntax.lean:532`), `evalLaneCode_of_omniEval` (`:242`), `laneValOf` / `mslLaneVal`
    (`Syntax.lean:541-548`), `mslLaneVal_eq_of_laneBodyComputes` (`:259`). This is about the
    `LNIR0` code the kernel reads back to, not about running the MSL statements.
  - **Gate 2 (`RefinesOn`)** -> `mapLaneAdmitted` (`:275`), `evalGuard_tid_lt` (`:281`),
    `mapLaneCodeOf` (`:290`), `metalMapLane_refines` (`:295`), plus the per-op agreement
    `lowerPrimOp_agrees` (`:2608`) over `mslAdd_agrees` (`:2345`), `mslSub_agrees` (`:2360`),
    `mslMul_agrees` (`:2375`), `mslBitAnd_agrees` (`:2390`), `mslBitOr_agrees` (`:2404`),
    `mslBitXor_agrees` (`:2418`), `mslShl_agrees` (`:2433`), `mslLshr_agrees` (`:2458`),
    `shiftAmount_lt` (`:2301`), against `evalMSLExpr` (`Eval.lean:1738`) and `evalPrimOp`
    (`Semantics/HeapAndPrim.lean:163`). Since `.i1` is no longer lowered, the agreement holds
    on every type `lowerScalarTy` accepts; there is no excluded domain.
  - **Gate 3 (map mutant)** -> `dropTidGuard` / `mslLaneCodeNoGuard`
    (`Syntax.lean:520-526`), `metalMapLane` / `metalMapLaneOob` (`:317`, `:322`),
    `metalMapLane_eq_refLane` (`:552`), `metalMapLaneOob_eq_mutant` (`:557`),
    `metalMapLaneOob_clobbersTail` (`:563`), `metalMapLaneOob_not_contract` (`:575`).
  - **Staged left stencil and its barrier (B7)** — see the next section.
  - **Emitted-text barrier count** -> `barrierToken` (`:812`), `countOcc` (`:827`),
    `occFreeS` (`:846`), `barrierOccs` (`:849`), `fieldClean` (`:1165`),
    `stmtClean` / `blockClean` (`:1545`, `:1558`), `KernelTokenClean` (`:2118`),
    `mslTextBarrierCount` (`:2123`), `mslTextBarrierCount_eq_of_clean` (`:2127`),
    `stagedKernel_tokenClean` (`:2201`), `dropBarriers_stagedKernel_tokenClean` (`:2204`),
    `mslTextBarrierCount_stagedKernel` (`:2208`),
    `mslTextBarrierCount_dropBarriers_stagedKernel` (`:2213`).
  - **Positive traces** -> `doubleLoop` / `doubleKernel` / `doubleStmts` (`:329-335`),
    `doubleLoop_lowers` (`:337`), `doubleBody_lowers` (`:393`), `doubleBody_accepted`
    (`:395`), `doubleLaneVal_eq` (`:403`), `doubleLaneValNoGuard_eq` (`:418`),
    `metalMapLane_traces` (`:801`).

- **Gate 2 statement (`metalMapLane_refines`, `:295`):**
  `RefinesOn prog prog mapLaneAdmitted L.body (mapLaneCodeOf k)` for every `MapLoop` `L`
  with `lowerMapKernel L = some k` (no further hypotheses). `mapLaneCodeOf k` is
  `guard (wordUlt .i32 mslTidVar mslLenVar) L.body unreachable`. This is a statement about
  the read-back AST; see "lane-stream lift" above for what it does not cover.

### Staged left stencil (B7)

- **Kernel (`lowerStagedStencilKernel`, `Syntax.lean:590`):**
  `if (tid < n) scratch[lid] = in[tid]; threadgroup_barrier;
   if (tid < n) out[tid] = (lid == 0 ? in[tid == 0 ? 0 : tid - 1] : scratch[lid - 1]) + scratch[lid];`
  (`stagedLeftOperand`, `Syntax.lean:577`). This is the frozen `Stencil.left`
  (`out[i] = in[i - 1] + in[i]`, lane `0` reads `in[0]` twice). The previous kernel added the
  *right* neighbour; it is kept as the mutant `rightStencilKernel` (`Syntax.lean:609`).
- **Derived trace.** `mslScratchTrace` (`MapLowerProofs.lean:675`) is computed by running the
  real kernel: `laneScratchSteps` / `phaseScratchRun` / `groupScratchTrace` (`:620`, `:633`,
  `:652`) step every lane through `execNonBarrierStmt`, start a new epoch at each uniform
  `threadgroup_barrier`, and keep the `threadgroup` accesses to `scratch` (`scratchAccesses`
  `:645`) on the launch `stencilGroup k n lanes` (`:667`, `in` sized exactly `n`).
- **Scope of the trace theorem:** `mslScratchTrace_stagedKernel` (`:688`) proves
  `mslScratchTrace stagedKernel n lanes = leftExchange (min n lanes)` **only for
  `n, lanes ≤ 8`** (`decide +kernel`). It is not proved for unbounded sizes.
- **For all sizes:** `leftExchange_barrierEpochContract` (`:713`, `barrierEpochContract`
  holds for `leftExchange (min n lanes)` for every `n`) and `leftExchange_loadsPublished`
  (`:728`, every load reads a slot stored in an earlier epoch; `LoadsPublished` `:725`).
  `stagedStencil_barrierEpochContract` (`:740`) combines them with the derived trace, so it
  holds for the real kernel on `n, lanes ≤ 8`.
- **Mutants:** `stagedStencilNoBarrier_not_contract` (`:751`, without the barrier lane `0`'s
  store of slot `0` and lane `1`'s load of it share epoch `0`);
  `stagedStencilNoBarrier_dataRace` (`:758`, the real evaluator traps
  `dataRace .threadgroup 0`); `rightKernel_not_loadsPublished` (`:764`, the right-neighbour
  kernel at `n = 3`, 4 lanes loads scratch slot `3`, which no lane stores);
  `rightKernel_run` (`:778`, it outputs `[3, 5, 3, 9]`).
- **Concrete runs on the real evaluator:** `stagedKernel_run` (`:772`, 1 group × 4 lanes,
  `n = 3`, `in = [1, 2, 3]` -> `[2, 3, 5, 9]`, the frozen `gpuStencil_allOrdersPosWitness`
  result); `stagedKernel_twoGroups_run` (`:792`, 2 groups × 2 lanes, `n = 4`,
  `in = [1, 2, 3, 4]` -> `[2, 3, 5, 7]`; group 1's first lane takes its left neighbour from
  `in[1]` in device memory). Groups are run one after another (`pairedGroupLaunch` `:784`);
  inter-group concurrency is not modelled.
- **Text count:** `mslTextBarrierCount stagedKernel = 1` and
  `mslTextBarrierCount (dropBarriers stagedKernel) = 0` (token counts in printed text).

### Device smoke (`scripts/metal-smoke/`, `.github/workflows/metal-device-smoke.yml`)

- Triggers: `workflow_dispatch`, and `pull_request` touching `LeanNative/Metal/**`,
  `scripts/metal-smoke/**` or the workflow file.
- `run.sh` builds `LeanNative.Metal.MapLowerProofs`, emits `ln_double` (`map (x ↦ x + x)` on
  `uint`) with `Emit.lean`, compiles it with `MTLCompileOptions.languageVersion = 3.0`, and
  dispatches it from `Run.swift`.
- Exact coverage: one threadgroup of **8 lanes**, `n ∈ {0, 1, 5, 8}`; the input buffer holds
  **exactly `n` elements** (one element for `n = 0`); the output is pre-filled with the
  sentinel `0x7badcafe`; the oracle is `out[i] = 2 * in[i]` (wrapping) for `i < n` and the
  sentinel for `i ≥ n`. A missing Metal device fails the job.
- Not covered by the smoke: the staged stencil kernel, any type other than `uint`, more than
  one threadgroup, and Metal's own out-of-bounds behaviour (Metal does not trap on an
  out-of-bounds read, so the exact-size buffer only makes such a read observable as a wrong
  value at best).
- Runner: `macos-15`, a virtualised Apple Paravirtual device.

### Epistemic boundary

- **Proved (`kernel-checked`, `0 sorry`, `0 native_decide`, `0 bv_decide`):** every theorem
  listed above. The concrete runs use `decide +kernel` (kernel reduction, standard axioms
  only).
- **Not proved:** the lane-stream lift; a general `gpuKernelContract` theorem; the stencil
  trace equality beyond `n, lanes ≤ 8`; anything about the Metal compiler or the hardware.
- **Text-count caveats:** `KernelTokenClean` is a genuine hypothesis (an identifier containing
  the marker would be counted). The counted marker is `"_barrier"`, not the full keyword,
  because `threadgroup` address-space prefixes would otherwise straddle the token.
  `stmtClean` excludes `forLoop`, `whileLoop`, struct literals, calls, float immediates,
  `arrayDecl`, `callAssign`, atomics and simd ops; kernels using them are outside the
  correspondence.
- **Local-store lemmas** for a future lift exist (§8.1: `lookup_setAssoc_self` `:2524`,
  `lookup_setAssoc_ne` `:2538`, `lookup_bindScalar_self` `:2591`, `lookup_bindScalar_ne`
  `:2597`); the induction over `Code` that would use them is not written.
- `AxiomAudit.lean` is outside this change's footprint, so `pureKernelTheorems` does not list
  these theorems.
- **Outside scope:** lane bodies that allocate, call externals, branch, or have more than one
  outcome; more than one lane parameter; `i1`, `usize`, signed `ashr`; multi-dimensional
  grids, atomics and simdgroup collectives; `Float` lanes; PTX (`LeanNative/CUDA`) and the
  `Vec128` / `Vec256` SIMD half.

## Sites on this branch

| Obligation | Where it lives | Today |
| :--- | :--- | :--- |
| `LNIR0 -> Metal 3.0` `map` loops | `lowerMapKernel` (`Syntax.lean:481`) | `lowerMapKernel_spec`, `mslMapLaneCode_lowerMapKernel` |
| lane body -> MSL statements | `lowerLaneBody` (`Syntax.lean:400`) | proved: `readbackLane_lowerLaneBody` |
| `OmniEval` -> read-back lane evaluator | `evalLaneCode` (`Syntax.lean:532`) | proved: `evalLaneCode_of_omniEval` |
| gate 2 `RefinesOn` | `mapLaneCodeOf` (`MapLowerProofs.lean:290`) | proved on the AST: `metalMapLane_refines`; per-op: `lowerPrimOp_agrees`; lane-stream lift **open** |
| `barrierEpochContract` | `lowerStagedStencilKernel` (`Syntax.lean:590`) | `stagedStencil_barrierEpochContract` (derived trace, `n, lanes ≤ 8`) |
| `gpuKernelContract` | `metalMapLane` (`MapLowerProofs.lean:317`) | traces + mutants only; no general theorem |
