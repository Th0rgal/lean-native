# Spec Card — Wave 2 GPU Lowering: Metal Half

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `cd53b31` (`origin/main`)
- **Track**: `feat/wave2-gpu-metal`
- **Covered files**: `LeanNative/Metal/Syntax.lean`, `LeanNative/Metal/MapLowerProofs.lean`
  (built by `LeanNativeMetal`; `LeanNative/Proofs/AxiomAudit.lean` is **not** touched, so
  these theorems are not registered in `pureKernelTheorems`. Core `LeanNative` imports none
  of `LeanNative.Metal`.)
- **Frozen contracts**: `LeanNative/Semantics/Wave2Specs.lean`
  (`SPEC_CARDS/WAVE2_SIMD_GPU.md`), unmodified.

### Spec Card: `LeanNative.Metal.MapLowerProofs`

- **Intent & violation harm:** Wave 2 lowers `LNIR0` `map`-shaped loops to Metal 3.0
  kernels. This card fixes what the Metal lowering must do before it is accepted: the MSL
  statements must read back to the lane body they came from, the lowered lane must compute
  exactly the function `OmniEval` gives the source lane body, the MSL `if (tid < n)` guard
  must be the `LNIR0` `guard`, and a kernel that drops its `threadgroup_barrier` or its
  `tid < n` predicate must be rejected. Each of those failures returns wrong data with no
  trap: a neighbour slot read before it is published, or tail lanes of a launch clobbered.

- **Accepted `map` shape (`MapLaneBody`, `Syntax.lean:394`):** a straight-line chain of
  two-operand `letOp`s on `.scalar s` ending in `ret`; ops limited to
  `add/sub/mul/band/bor/bxor/shl/lshr` whose own scalar type equals the `letOp`'s `s`;
  variable ids restricted to `v0 … v63`; exactly one lane parameter whose type is
  `.scalar L.elem`. `usize` is rejected by `lowerScalarTy` (it aliases `i64` in MSL) and
  signed `ashr` is not lowered. Anything else makes `lowerLaneBody` return `none`.

- **Requirement mapping:**
  - **Gate 1 (lowering round-trip)** -> `laneVarNames` / `mslVarName` / `parseVarName`
    (`Syntax.lean:307-315`, a finite `v0…v63` name table — a `toString` / `toNat?`
    round-trip has no lemma in Lean 4.36), `laneVarNames_roundtrip` (`:25`),
    `mslVarName_lt` (`:29`), `parseVarName_mslVarName` (`:34`),
    `readbackScalarTy_lowerScalarTy` (`:42`), `readbackPrimOp_lowerPrimOp` (`:46`),
    `readbackLane_store` (`:59`), `readbackLane_varDecl` (`:66`),
    `readbackLane_lowerLaneBody` (`:83`), `MSLBlock.toList_ofList` (`:130`),
    `mslLaneCode_lowerMapKernel` (`:136`), `mslMapLaneCode_lowerMapKernel` (`:171`).
  - **Gate 1 (`OmniEval` refinement)** -> `evalLaneCode` (`Syntax.lean:509`),
    `evalLaneCode_of_omniEval` (`:182`, induction on `MapLaneBody`: whatever `OmniEval`
    proves about an accepted lane body, `evalLaneCode` computes),
    `laneValOf` / `mslLaneVal` (`Syntax.lean:518-525`),
    `mslLaneVal_eq_of_laneBodyComputes` (`:199`, a lowered kernel's lane computes exactly
    the `f` its source lane body computes).
  - **Gate 2 (`RefinesOn`)** -> `mapLaneAdmitted` (`:215`, `tid` and `n` bound to `i32`
    words with `tid < n`), `evalGuard_tid_lt` (`:221`), `mapLaneCodeOf` (`:230`),
    `metalMapLane_refines` (`:235`).
  - **Gate 3 (mutants)** -> `dropBarriers` / `mslBarrierCount` (`Syntax.lean:568-572`),
    `mslScratchTrace` (`:376`), `mslScratchTrace_eq` (`:381`),
    `stagedStencil_barrierEpochContract` (`:389`),
    `stagedStencilNoBarrier_not_contract` (`:401`),
    `stagedStencilNoBarrier_readsStale` (`:414`); `dropTidGuard` /
    `mslLaneCodeNoGuard` (`Syntax.lean:497-503`), `metalMapLane` / `metalMapLaneOob`
    (`:258`, `:263`), `metalMapLane_eq_refLane` (`:321`),
    `metalMapLaneOob_eq_mutant` (`:326`), `metalMapLaneOob_clobbersTail` (`:332`),
    `metalMapLaneOob_not_contract` (`:344`).
  - **Emitted-text barrier count** -> `barrierToken` / `startsWithPat` / `countOccAux` /
    `countOcc` / `barrierOccs` (`:434-451`), `ppMSLStmt_barrier_token` (`:456`),
    `StmtTokenClean` / `ppMSLStmt_token_iff` (`:459-473`), `ppMSLKernelBodyLines` /
    `ppMSLKernel_eq` (`:476-502`), `mslTextBarrierCount` / `mslWholeTextBarrierCount`
    (`:506`, `:510`), `isBarrierStmt` / `mslBarrierCount_eq` (`:519`, `:523`),
    `textBarrierCount_eq_of_clean` (`:526`), `mslTextBarrierCount_eq_of_clean` (`:554`),
    `barrierCount_le_textBarrierCount` (`:562`),
    `mslBarrierCount_le_mslTextBarrierCount` (`:580`),
    `stagedKernel_text_has_barrier` (`:587`), `stagedStencilNoBarrier_text_zero` (`:594`).
  - **Positive traces** -> `doubleLoop` / `doubleKernel` / `doubleStmts` (`:270-276`),
    `doubleLoop_lowers` (`:278`), `doubleBody_lowers` (`:280`),
    `doubleBody_accepted` (`:282`), `doubleLaneCode` (`:285`),
    `doubleLaneCodeNoGuard` (`:287`), `doubleLaneVal_eq` (`:290`),
    `doubleLaneValNoGuard_eq` (`:305`), `metalMapLane_traces` (`:424`).

- **Gate 2 statement (`metalMapLane_refines`):**
  `RefinesOn prog prog mapLaneAdmitted L.body (mapLaneCodeOf k)` for every `MapLoop` `L`
  whose `lowerMapKernel L = some k`, whose `lowerLaneBody L.body = some stmts`, and whose
  `MapLaneBody L.body` holds. `mapLaneCodeOf k` is
  `guard (wordUlt .i32 mslTidVar mslLenVar) L.body unreachable`, i.e. the MSL
  `if (tid < n) { … }` with an empty `else`. The lane parameters themselves are bound by
  the `OmniEval` premise, so the admission predicate only carries what the proof uses.

- **Reachable positive traces:**
  - `metalMapLane_traces`: the lowered `map (x ↦ x + x)` kernel on `mapLaunch` (`n = 2`,
    `grid = 4`) yields `afterOut [w32 2, w32 4, w32 9, w32 9]` — the tail `9`s and the
    caller-shared `rc = 2` input are preserved; on `stencilLaunch` (`n = 3`) it yields
    `afterOut [w32 2, w32 4, w32 6, w32 9]`.
  - `stagedStencil_barrierEpochContract`: the lowered staged-stencil kernel's scratch trace
    is `neighborExchange true` for **every** lane count, hence meets
    `barrierEpochContract`.
  - `metalMapLane_eq_refLane`: the lowered kernel's lane is definitionally the reference
    lane of `Wave2Specs` on the benchmark body.

- **Epistemic boundary:**
  - **Proved (`kernel-checked`, `0 sorry`, `0 native_decide`, `0 bv_decide`):** every
    theorem listed above. `#print axioms` on each shows only `propext`,
    `Classical.choice` and `Quot.sound`.
  - **Counterexample / mutant-refuted:**
    - `stagedStencilNoBarrier_not_contract` with `stagedStencilNoBarrier_readsStale`:
      `dropBarriers` puts lane `1`'s store of slot `1` and lane `0`'s load of slot `1` in
      the same epoch; the interleaving `[store 0, load 0, store 1, load 1]` is a permutation
      of the mutant kernel's accesses, and lane `0` reads the stale `.unit` instead of
      `w32 1`.
    - `metalMapLaneOob_not_contract` with `metalMapLaneOob_clobbersTail`: `dropTidGuard`
      makes lanes `2` and `3` overwrite the launch tail `[9, 9]` with `[6, 8]`.
  - **Unchecked (caller obligations & TCB):**
    - There is **no** general theorem that the lowered kernel meets `gpuKernelContract` for
      every launch. `Wave2Specs` does not prove that even for `refLane`; what is proved here
      is the lane-level `OmniEval` refinement (Gate 1), the `RefinesOn` obligation (Gate 2),
      the concrete positive traces, and the reduction `metalMapLane_eq_refLane` that ties
      the lowered kernel to the reference lane on the benchmark body.
    - `mapLaneAdmitted` admits only configurations with `tid < n`; the MSL `else` branch is
      `unreachable`, and no claim is made about grid lanes past `n` beyond the mutant
      refutation.
    - `mslScratchTrace` is the trace the lowered kernel's *structure* issues. The emitted MSL
      text is tied to it at the printer's own arity, not by parsing a file:
      `ppMSLStmt_barrier_token` (a barrier statement renders `threadgroup_barrier` exactly
      once), `mslBarrierCount_le_mslTextBarrierCount` (unconditional: the emitted text of any
      kernel mentions the token at least as often as its body contains barrier statements) and
      `mslTextBarrierCount_eq_of_clean` (equality for a barrier-token-clean kernel). The
      equality direction needs `KernelTokenClean`, which is a genuine hypothesis: arbitrary
      identifier strings reach the emitted text verbatim, so a `varDecl` named
      `threadgroup_barrier` would mention the token without being a barrier.
    - `AxiomAudit.lean` is outside this change's footprint, so `pureKernelTheorems` does
      not list these theorems and the CI `audit-spec` policy is not applied to them.
  - **Outside scope:** lane bodies that allocate, call externals, branch, or have more than
    one outcome; more than one lane parameter; `usize` and signed `ashr`; multi-dimensional
    grids, multiple workgroups, atomics and simdgroup collectives; `Float` lanes;
    PTX (`LeanNative/CUDA`) and the `Vec128` / `Vec256` SIMD half.

## Sites at `cd53b31` + this branch

| Obligation | Where it lives | Today |
| :--- | :--- | :--- |
| `LNIR0 -> Metal 3.0` `map` loops | `lowerMapKernel` (`Syntax.lean:463`) | `mslMapLaneCode_lowerMapKernel` |
| lane body -> MSL statements | `lowerLaneBody` (`Syntax.lean:401`) | proved: `readbackLane_lowerLaneBody` |
| `OmniEval` -> lane evaluator | `evalLaneCode` (`Syntax.lean:509`) | proved: `evalLaneCode_of_omniEval` |
| gate 2 `RefinesOn` | `mapLaneCodeOf` (`MapLowerProofs.lean:230`) | proved: `metalMapLane_refines` |
| `barrierEpochContract` | `threadgroupBarrier` (`Syntax.lean:206`) | `stagedStencil_barrierEpochContract` |
| `gpuKernelContract` | `metalMapLane` (`MapLowerProofs.lean:258`) | traces + mutants only; no general theorem |
