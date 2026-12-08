# Spec Card — Wave 2: SIMD and GPU Lowering Contracts

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `main @ 6a5159a4c3d9dae8f3fe15fe5afdb06c58863f23`
- **Track**: `feat/wave2-simd-gpu-spec`
- **Covered file**: `LeanNative/Semantics/Wave2Specs.lean` (built by `LeanNativeProofs`; imports `HeapAndPrim`, `OmniEval`, `Equiv`, `Wave1Specs` only. No `LeanNative.CUDA` / `LeanNative.Metal` import, and core `LeanNative` imports none of it.)

### Spec Card: `LeanNative.Semantics.Wave2Specs` (`lean-native@6a5159a4`)

- **Intent & violation harm:** Wave 2 lowers `LNIR0` to `Vec128` / `Vec256` LLVM vectors and `map`-shaped loops to PTX 8.0 / Metal 3.0. Each contract fixes what such a lowering must do before it is accepted. A carry between lanes, an unmasked vector shift (LLVM `poison`), a wrapped lane or shuffle index, a grid lane past `n`, an in-place kernel over a shared input, or a missing barrier each returns wrong data with no trap.

- **Layering:** S1 states vector values as `List (BitVec 64)` lanes of a `VecShape` (`elem : ScalarTy`, `lanes`), the same clamped 64-bit container `Val.word` uses. Every lane is checked against `evalPrimOp` (`laneRef`). S2 states kernels over the existing `Heap`, `HeapObj`, `Val`, `OmniEval`, `observe`, and Wave 1's `frameExcept`. The lane body is an `LNIR0` `Code` whose meaning `f` is fixed by `OmniEval` (`LaneBodyComputes`). The candidate kernel is `lane f L tid : Heap → Option Heap`. Every contract takes a candidate, and the reference candidates (`simdLanewiseRef`, `refLane`, `neighborExchange true`, …) are witnesses, not the statement.

- **Contract shape:** S1 contracts are exact on admitted inputs (`s ∈ portableShapes`, `VecWF`). The candidate must return a vector, and every lane is the scalar reference. Out-of-range extract, insert and shuffle indices must be rejected (`none`) with mutually exclusive `i < lanes` / `lanes ≤ i` branches. `none` stands for "no defined vector" (LLVM `poison` or a rejected index). S2 (`gpuKernelContract`) is soundness plus totality: for every admitted launch, every `f` the body computes, and **every order of the `grid` lanes**, the run succeeds and meets `KernelPost`. Quantifying over orders is how the contract says lanes do not race. `barrierEpochContract` is a decidable race-freedom condition on the scratch accesses a workgroup issues.

- **Requirement mapping:**
  - `S1 (shapes, lane packing)` -> `VecShape` (`Wave2Specs.lean:33`), `v2i64` … `v32i8` (`:38-43`), `portableShapes` (`:48`), `portableShapes_width` (`:50`, each is 128 or 256 bits), `VecWF` (`:54`), `packVec` (`:66`, lane `0` in the low bits, as LLVM `bitcast`), `unpackVec` (`:74`), `unpackVec_packVec` (`:88`, general roundtrip for every admitted vector)
  - `S1 (lanewise ALU)` -> `LaneOp` (`:108`), `laneRef` (`:131`, `evalPrimOp` on two words), `laneAt` (`:137`), `LanewiseAgrees` (`:142`), `simdLanewiseContract` (`:147`)
  - `S1 (masked shifts)` -> `ShiftOp` (`:121`), `simdShiftContract` (`:156`): the reference masks each lane's amount with `bits - 1` (`ScalarTy.shiftMask64`), so an LLVM lowering must mask before `shl` / `lshr` / `ashr <N x iW>`
  - `S1 (extract / insert, shuffle, splat)` -> `simdExtractInsertContract` (`:164`), `simdShuffleContract` (`:173`), `simdSplat_of_contracts` (`:339`, splat derived from insert + shuffle rather than added as a fifth contract)
  - `S1 (horizontal reduction)` -> `ReduceOp` (`:183`), `reduceRef?` (`:195`, left fold from lane `0`), `simdReduceContract` (`:202`)
  - `S2 (launch and lane body)` -> `MapLaunch` (`:451`), `MapPre` (`:465`: `inAddr ≠ outAddr`, `n ≤ grid`, input covers `n`, output `rc = 1`, covers `n`, scalar elements; an output fresh from `heapAlloc` has `rc = 1`), `Stencil` (`:473`, `map` reads `in[i]`, `left` reads `in[i - 1]`, `in[i]`), `LaneBodyComputes` (`:484`: binds, terminates with `f args`, heap unchanged, single outcome, scalar result), `laneArgSets` (`:491`)
  - `S2 (kernel postcondition)` -> `KernelPost` (`:499`: lanes `i < n` hold `f` of lane `i`'s arguments, lanes `n ≤ i` untouched, output header kept, nothing allocated, every other address framed), `runLanes` (`:509`), `gpuKernelContract` (`:517`)
  - `S2 (order independence)` -> `LanesCommute` (`:537`), `runLanes_perm` (`:541`, general: commuting lanes give the same heap in every order), `refLane_commute` (`:572`, general: the reference lanes commute whenever `inAddr ≠ outAddr`)
  - `S2 (barrier epochs)` -> `SharedAccess` (`:595`), `Conflict` (`:603`), `barrierEpochContract` (`:609`), `neighborExchange` (`:826`), `runShared` (`:844`)

- **Reachable positive traces (`*PosWitness`):**
  - S1: `simdAdd_v4i32_posWitness` (`<4 x i32>` `0xFFFFFFFF + 1` wraps lane `0` to `0` while lane `1` stays `2`); `simdShl_v16i8_maskedPosWitness` (shift by `9` acts as `9 &&& 7 = 1`, `0x41 → 0x82`); `simdExtractInsert_posWitness`; `simdShuffle_posWitness` (mask `[0, 4, 1, 5]` interleaves); `simdReduce_posWitness` (sixteen `0x80` bytes sum to `0`; `<4 x i32>` `[1, 2, 3, 4]` sums to `10`); `packVec_v2i64_posWitness`. Reference candidates: `simdLanewiseRef_contract`, `simdShiftRef_contract`, `extractInsertRef_contract`, `shuffleRef_contract`, `reduceRef_contract`.
  - S2: `gpuMap_allOrdersPosWitness` (`map (x ↦ x + x)` on `n = 2`, `grid = 4`; every order of the 4 lanes yields output `[2, 4, 9, 9]`; the tail `9`s and the caller-shared `rc = 2` input are preserved; `doubleBody` computes `doubleFn` under `OmniEval`); `gpuStencil_allOrdersPosWitness` (`out[i] = in[i - 1] + in[i]` on `n = 3`, every order yields `[2, 3, 5, 9]`); `gpuHeap_pre`; `neighborExchange_barrier_contract` (general in `lanes`: the barrier exchange meets `barrierEpochContract`); `neighborExchange_barrierPosWitness` (epoch order: lane `0` loads lane `1`'s store).

- **Epistemic boundary:**
  - **Proved (`kernel-checked`, all 43 public theorems registered in `pureKernelTheorems`; `0 sorry`, `0 native_decide`, `0 bv_decide`):** the witnesses and mutants listed here, plus the general lemmas `unpackVec_packVec`, `toNat_lt_of_clamp`, `zipWith_agrees`, `laneRef_laneFn`, `laneRef_shiftFn`, `scalarTy_beq_self`, `simdSplat_of_contracts`, `runLanes_perm`, `refLane_commute`, `writeCell_writeCell`, `lookup_writeCell_self`, `doubleBody_computes`, `sumBody_computes`, `runLanes_anyOrder`, `frameExcept_afterOut`.
  - **Counterexample / mutant-refuted:**
    - S1 soundness direction (a defined but wrong vector): `crossLaneCarryAddMutant_not_contract` (adds the packed vectors as one integer: `<2 x i64>` `[2^64 - 1, 0] + [1, 0]` gives `[0, 1]`, lane `1` must be `0`); `oobLaneExtractMutant_not_contract` (wraps index `2` of a 2-lane vector to lane `0` instead of rejecting); `oobShuffleMaskMutant_not_contract` (wraps mask entry `4` of a 2-lane shuffle); `droppedLaneReduceMutant_not_contract` (`lanes - 1` loop bound: `6` instead of `10`).
    - S1 totality direction (no vector where one is required): `unmaskedSimdShiftMutant_not_contract` (`shl <4 x i32>` by `32` is `poison` in LLVM).
    - S2: `oobGridThreadMutant_not_contract` with `oobGridThreadMutant_clobbersTail` (no `tid < n` predicate: lanes `2`, `3` overwrite the tail `[9, 9]` with `[6, 8]`); `aliasedInOutBufferMutant_not_contract` with `aliasedInOutBufferMutant_corrupts_observe` (the stencil writes into its `rc = 2` input; lane `1` reads the overwritten `in[0] = 2` and stores `4` instead of `3`, and caller root `0` observes the change); `missingBarrierMutant_not_contract` with `missingBarrierMutant_readsStale` (without the barrier, the interleaving `[store 0, load 0, store 1, load 1]`, a permutation of the mutant's accesses, lets lane `0` load slot `1` before lane `1` stores it and see the stale `.unit`).
  - **Unchecked (caller obligations & TCB):**
    - There is no general theorem that `refLane` meets `gpuKernelContract` for every launch. Order independence is general (`runLanes_perm`, `refLane_commute`), but `KernelPost` is checked only on the two concrete launches.
    - The theorem that `barrierEpochContract` implies schedule independence (the usual barrier race-freedom result) is not proved here. Only the concrete stale and fresh traces are.
    - `gpuKernelContract` abstracts the lowered lane body as its meaning `f`. That the PTX / MSL lane code computes `f` is the per-lowering `VeIR` / `RefinesOn` obligation of roadmap gates 1-2. `RefinesOn` does not appear in these contracts yet.
    - `simdReduceContract` fixes the left-fold order. A tree-shaped lowering must prove it equal (true for the five operations on clamped words, not proved here).
    - `LNIR0` and `LLVMAst` have no vector types today (`LNIRType` at `LeanNative/IR/Types.lean:103` is `scalar` / `obj` / `unit`), so S1 has no implementation to check yet. The `LeanNativeCUDA` / `LeanNativeMetal` emitters are the opt-in targets the S2 contracts will be checked against.
  - **Outside scope:** pointer (`.ptr`) output elements and their reference counts (`MapPre` requires scalar output elements, and `LaneBodyComputes` scalar results); lane bodies that allocate, call externals, or have more than one outcome; GPU weak-memory ordering below lane granularity (each lane runs atomically in `runLanes`, each access atomically in `runShared`); multi-dimensional grids, multiple workgroups, atomics, and warp / simdgroup collectives; `Float` lanes; vector widths other than 128 and 256 bits.

## Sites at `6a5159a4`

| Contract | Where the lowering will live | Today |
| :--- | :--- | :--- |
| S1 | `LNIR0` vector type, `LLVMAst` `<N x iW>` | no vector type in `LNIRType` (`Types.lean:103`) |
| S2 `gpuKernelContract` | `LNIR0 -> PTX 8.0` / `Metal 3.0` for `map` loops | `LeanNative/CUDA/Syntax.lean`, `LeanNative/Metal/Syntax.lean` (opt-in, not imported here) |
| S2 `barrierEpochContract` | `bar.sync` / `threadgroup_barrier` placement | `PTXMemEvent.barrierEpoch` (`CUDA/Syntax.lean:240`), `MSLStmt.threadgroupBarrier` (`Metal/Syntax.lean:206`) |
