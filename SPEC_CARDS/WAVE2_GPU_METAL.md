# Spec Card — Wave 2 GPU Lowering: Metal Half

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `a7b0a170` (PR #24 base, `origin/main`; rebased from `f58e638`)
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
    round-trip has no lemma in Lean 4.36), `laneVarNames_roundtrip` (`:28`),
    `mslVarName_lt` (`:32`), `parseVarName_mslVarName` (`:37`),
    `readbackScalarTy_lowerScalarTy` (`:45`), `readbackPrimOp_lowerPrimOp` (`:52`),
    `readbackLane_store` (`:65`), `readbackLane_varDecl` (`:72`),
    `readbackLane_lowerLaneBody` (`:89`), `MSLBlock.toList_ofList` (`:136`),
    `mslLaneCode_lowerMapKernel` (`:142`), `mslMapLaneCode_lowerMapKernel` (`:177`).
  - **Gate 1 (`OmniEval` refinement)** -> `evalLaneCode` (`Syntax.lean:509`),
    `evalLaneCode_of_omniEval` (`:188`, induction on `MapLaneBody`: whatever `OmniEval`
    proves about an accepted lane body, `evalLaneCode` computes),
    `laneValOf` / `mslLaneVal` (`Syntax.lean:518-525`),
    `mslLaneVal_eq_of_laneBodyComputes` (`:205`, a lowered kernel's lane computes exactly
    the `f` its source lane body computes).
  - **Gate 2 (`RefinesOn`)** -> `mapLaneAdmitted` (`:221`, `tid` and `n` bound to `i32`
    words with `tid < n`), `evalGuard_tid_lt` (`:227`), `mapLaneCodeOf` (`:236`),
    `metalMapLane_refines` (`:241`).
  - **Gate 3 (mutants)** -> recursive `stmtBarrierCount` / `blockBarrierCount` /
    `mslBarrierCount` / `dropStmtBarriers` / `dropBlockBarriers` / `dropBarriers`
    (`Syntax.lean:570-609`, the counters recurse through `ifElse` / `forLoop` / `whileLoop`
    and `dropBarriers` drops barriers at any nesting depth), `mslScratchTrace` (`:382`),
    `mslScratchTrace_eq` (`:387`), `stagedStencil_barrierEpochContract` (`:395`),
    `stagedStencilNoBarrier_not_contract` (`:407`),
    `stagedStencilNoBarrier_readsStale` (`:420`); `dropTidGuard` /
    `mslLaneCodeNoGuard` (`Syntax.lean:497-503`), `metalMapLane` / `metalMapLaneOob`
    (`:264`, `:269`), `metalMapLane_eq_refLane` (`:327`),
    `metalMapLaneOob_eq_mutant` (`:332`), `metalMapLaneOob_clobbersTail` (`:338`),
    `metalMapLaneOob_not_contract` (`:350`).
  - **Emitted-text barrier count** -> `barrierToken` (`:441`), `startsWithPat` (`:444`),
    `countOccAux` (`:451`), `countOcc` (`:456`), `occFreeS` (`:475`), `barrierOccs` (`:478`),
    `countOcc_append` (`:629`), `barrierOccs_append` (`:706`),
    `occFreeS_intercalate` (`:765`), `occFreeS_intercalate'` (`:778`),
    `intercalate_occ` (`:863`), `noStraddleS` (`:1058`), `barrierOccs_append'` (`:1072`),
    `noStraddleS_intercalate` (`:1119`), `noStraddleS_intercalate'` (`:1132`),
    `intercalate_occ'` (`:1162`), `fieldClean` (`:794`), `typeClean` (`:797`),
    `exprClean` (`:807`), `stmtClean` / `blockClean` (`:1174`, `:1187`),
    `stmtNoBarrier` / `blockNoBarrier` (`:1194`, `:1198`),
    `typeClean_free` (`:877`), `exprClean_free` (`:929`),
    `stmtClean_free` / `blockClean_lines_free` (`:1251`, `:1313`),
    `stmtClean_ns` / `blockClean_ns` (`:1327`, `:1393`),
    `stmtClean_occ` / `blockClean_occ` (`:1441`, `:1613`),
    `stmtList_ns` / `stmtList_occ` (`:1623`, `:1633`),
    `attrClean` / `attrClean_free` (`:1644`, `:1648`),
    `paramClean` / `paramClean_free` (`:1663`, `:1681`),
    `sharedDeclClean` / `sharedDeclClean_free` (`:1695`, `:1698`),
    `paramList_occ` / `paramList_ns` (`:1705`, `:1713`),
    `sharedList_occ` / `sharedList_ns` (`:1724`, `:1733`),
    `KernelTokenClean` (`:1747`), `mslTextBarrierCount` (`:1752`),
    `mslTextBarrierCount_eq_of_clean` (`:1756`),
    `stagedKernel_tokenClean` (`:1830`),
    `dropBarriers_stagedKernel_tokenClean` (`:1833`),
    `mslTextBarrierCount_stagedKernel` (`:1837`),
    `mslTextBarrierCount_dropBarriers_stagedKernel` (`:1842`).
  - **Positive traces** -> `doubleLoop` / `doubleKernel` / `doubleStmts` (`:276-282`),
    `doubleLoop_lowers` (`:284`), `doubleBody_lowers` (`:286`),
    `doubleBody_accepted` (`:288`), `doubleLaneCode` (`:291`),
    `doubleLaneCodeNoGuard` (`:293`), `doubleLaneVal_eq` (`:296`),
    `doubleLaneValNoGuard_eq` (`:311`), `metalMapLane_traces` (`:430`).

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
  - `mslTextBarrierCount_stagedKernel` / `mslTextBarrierCount_dropBarriers_stagedKernel`:
    `mslTextBarrierCount stagedKernel = 1` and
    `mslTextBarrierCount (dropBarriers stagedKernel) = 0`, both **unconditional**.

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
      `mslTextBarrierCount_eq_of_clean` proves `mslTextBarrierCount k = mslBarrierCount k`
      for every kernel with `KernelTokenClean k = true`, where `mslTextBarrierCount` counts
      markers in `ppMSLKernel k` and `mslBarrierCount` counts barrier statements in
      `k.body`. `KernelTokenClean` is a genuine hypothesis: arbitrary identifier strings
      reach the emitted text verbatim, so a `varDecl` whose name contains the marker would
      mention it without being a barrier. `fieldClean` (`:794`) is exactly that exclusion.
    - **The counted marker is `barrierToken = "_barrier".toList` (`:441`), not the full MSL
      keyword `threadgroup_barrier`.** `noStraddle` refuses a left argument that ends in a
      proper prefix of the token, and `ppMSLAddressSpace .threadgroup` / `.thread` are such
      prefixes, so counting the full keyword would make `KernelTokenClean` unsatisfiable for
      every kernel that declares a threadgroup address space. A barrier statement still
      renders the full keyword and therefore contributes exactly one marker.
    - **`stmtClean` is a scope restriction, not a proof gap.** `forLoop`, `whileLoop`,
      `.structLit`, `.call`, `.immF16` / `.immF32` / `.immF64`, `.arrayDecl`, `.callAssign`,
      atomics and simd ops return `false`, as do parameters of `.threadArr` type (their
      qualifier depends on a flag that is not an identifier or string field). Kernels using
      them are outside the correspondence. `stagedKernel` and `dropBarriers stagedKernel`
      are both proved clean by `decide` (`stagedKernel_tokenClean`,
      `dropBarriers_stagedKernel_tokenClean`), which is what makes the two concrete
      text-count theorems unconditional.
    - **Per-op agreement is proved against the real MSL evaluator, on the `s ≠ .i1` domain.**
      `lowerPrimOp_agrees` (`MapLowerProofs.lean`) states that whatever `lowerPrimOp` emits
      for `op` at scalar type `s`, `evalMSLExpr` (`Eval.lean:1738`) computes exactly the value
      `evalPrimOp` (`Semantics/HeapAndPrim.lean:155`) computes on the source operands. The
      eight per-op lemmas behind it are `mslAdd_agrees`, `mslSub_agrees`, `mslMul_agrees`,
      `mslBitAnd_agrees`, `mslBitOr_agrees`, `mslBitXor_agrees`, `mslShl_agrees`,
      `mslLshr_agrees`; `shiftAmount_lt` shows the emitted `b & s.shiftMask64` keeps the shift
      amount inside `finishShift`'s `shiftOutOfRange` guard for every lowered width.
      The counted domain excludes `.i1`: `lowerScalarTy .i1 = some .bool`, and
      `maskForType .bool v = if v = 0 then 0 else 1` while `ScalarTy.i1.clamp v = v &&& 1`,
      so `.add` on `.i1` genuinely differs (`1 + 1` is `1` in MSL, `0` in `LNIR0`). That is a
      semantic divergence of the two evaluators, not a proof gap, and is reported as such.
    - **The lane-stream lift is not yet proved.** Section 8.1 of `MapLowerProofs.lean`
      supplies the local-store read-back lemmas the lift needs (`lookup_setAssoc_self`,
      `lookup_setAssoc_ne`, `lookupType_setTypeAssoc_self`, `lookupType_setTypeAssoc_ne`,
      `lookup_bindScalar_self` / `_ne`, `lookupType_bindScalar_self` / `_ne`). What is still
      missing is the induction over `Code` that chains `lowerLaneBody`'s emitted `varDecl`
      statements through `execNonBarrierStmt` (`Eval.lean:1431`) to conclude that the emitted
      lane code binds `mslVarName r` to `LaneBodyComputes`'s `f`. The final
      `indexAssign "out" (.var "tid") (.var r)` write stays covered by the existing trace
      theorems.
    - `AxiomAudit.lean` is outside this change's footprint, so `pureKernelTheorems` does
      not list these theorems and the CI `audit-spec` policy is not applied to them.
  - **Outside scope:** lane bodies that allocate, call externals, branch, or have more than
    one outcome; more than one lane parameter; `usize` and signed `ashr`; multi-dimensional
    grids, multiple workgroups, atomics and simdgroup collectives; `Float` lanes;
    PTX (`LeanNative/CUDA`) and the `Vec128` / `Vec256` SIMD half.

## Sites at `a7b0a170` + this branch

| Obligation | Where it lives | Today |
| :--- | :--- | :--- |
| `LNIR0 -> Metal 3.0` `map` loops | `lowerMapKernel` (`Syntax.lean:463`) | `mslMapLaneCode_lowerMapKernel` |
| lane body -> MSL statements | `lowerLaneBody` (`Syntax.lean:401`) | proved: `readbackLane_lowerLaneBody` |
| `OmniEval` -> lane evaluator | `evalLaneCode` (`Syntax.lean:509`) | proved: `evalLaneCode_of_omniEval` |
| gate 2 `RefinesOn` | `mapLaneCodeOf` (`MapLowerProofs.lean:236`) | proved: `metalMapLane_refines` |
| `barrierEpochContract` | `threadgroupBarrier` (`Syntax.lean:214`) | `stagedStencil_barrierEpochContract` |
| `gpuKernelContract` | `metalMapLane` (`MapLowerProofs.lean:264`) | traces + mutants only; no general theorem |
