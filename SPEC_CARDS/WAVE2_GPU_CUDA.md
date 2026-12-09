# Spec Card — Wave 2 GPU Lowering: CUDA (`LNIR0 -> PTX 8.0`) for `map`-shaped loops

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `cd53b31772cefa3f19964cbe66b0acc1a984514c` (`origin/main`, Wave 2 spec lock `cd53b31`)
- **Track**: `feat/wave2-gpu-cuda`
- **Covered files**: `LeanNative/CUDA/Syntax.lean` (section `Wave2Map`), `LeanNative/CUDA/MapLower.lean`, `LeanNative/CUDA/Proofs.lean` (section `Wave2MapLowering`), `LeanNativeCUDA.lean`. Built by `LeanNativeCUDA`; `LeanNative` (core) imports none of it.

### Spec Card: `LeanNative.CUDA.MapLower` + `LeanNative.CUDA.Proofs` (`lean-native@cd53b31`)

- **Intent & violation harm:** Wave 2 lowers `LNIR0` to PTX 8.0 for `map`-shaped loops. This card fixes what that lowering accepts, what PTX it emits, which lane predicate and scratch schedule it commits to, and which mutants the frozen contracts of `LeanNative/Semantics/Wave2Specs.lean` refute. A lane predicate bounded by the grid instead of `n`, or a workgroup tile published without a barrier, returns wrong data with no trap.

- **Layering:** The accepted shape is `MapShape { elem : ScalarTy; params : List Param; body : Code }` (`LeanNative/CUDA/Syntax.lean`, section `Wave2Map`). `mapShapeOk` is the admission test; `lowerMapKernel` is total and returns `none` for every shape `mapShapeOk` rejects. The emitted artifact is a `PTXKernel` (`LeanNative/CUDA/Syntax.lean`) checked by the real operational SIMT evaluator `evalPTXKernel` (`LeanNative/CUDA/Eval.lean`). The candidate relation `cudaMapLane` is stated over the frozen `MapLaunch` / `Heap` / `runLanes` of `Wave2Specs.lean`; the scratch schedule `cudaTileAccesses` is stated over the frozen `SharedAccess` / `runShared`.

- **Admission (`mapShapeOk`), exactly:**
  - `mapElemOk elem` — `elem` is `.i32` or `.i64` only (`Float` lanes are outside scope).
  - `params.length = 1`, and every parameter is `.scalar elem`.
  - `mapBodyOk elem bound body` — a straight-line chain of `.letOp dst (.scalar elem) op args k` whose `op` satisfies `mapOpOk elem op` (`copy`, `add`, `sub`, `mul`, `band`, `bor`, `bxor`, all at type `elem`), whose `args` are all already bound, ending in `.ret src` with `src` bound.
  - Every other shape — branches, loops, guards, calls, allocations, `.ptr` / `.obj` / `.unit` types, multi-parameter lanes, wrong arity, out-of-order operands — lowers to `none` (`lowerMapKernel_none_of_rejected`).

- **Emitted PTX (for the frozen `map (x ↦ x + x)` shape), pinned by `lowerMapKernel_double_shape`:**
  - `.visible .entry` named by the caller, parameters `(in_ptr : .u64, out_ptr : .u64, n : .u64)`, one `.shared` tile declaration `{ align := 4, elemTy := .u32, name := "tile", count := lanes }`.
  - `mapPrologue` — loads the three parameters, then `mov.u64 %rd3, %tid.x` and `setp.lt.u64 %p0, %rd3, %rd2`, i.e. `%p0 := tid < n` (`mapPrologue_laneGuard`).
  - `mapLoadIn` — predicated global load of `in[tid]` into the lane's argument register.
  - `mapTileStage` — publish slot `tid` in epoch 0 with `st.shared`, an **unpredicated** `bar.sync 0`, then reload the lane's own slot and the halo slot `tid + 1`, clamped to `tid` on the top lane by `setp.lt`/`selp` (`%p1`).
  - The lane body, every instruction predicated on `%p0`, then `mapStoreOut` — predicated `st.global` of `out[tid]` — and `ret`.

- **Requirement mapping:**
  - Admission -> `MapShape`, `mapElemOk`, `mapOpOk`, `mapBodyOk`, `mapShapeOk`, `mapBodyVars` (`LeanNative/CUDA/Syntax.lean`, section `Wave2Map`); `lowerMapKernel_none_of_rejected` (`LeanNative/CUDA/Proofs.lean`)
  - Lowering -> `mapPTXType`, `mapBitType`, `laneReg`, `lowerLaneOp`, `lowerLaneBody`, `mapPrologue`, `mapLoadIn`, `mapTileStage`, `mapStoreOut`, `lowerMapKernel` (`LeanNative/CUDA/MapLower.lean`); `lowerMapKernel_double_shape`, `mapPrologue_laneGuard` (`LeanNative/CUDA/Proofs.lean`)
  - Candidate relation -> `cudaLanePred`, `cudaLanePredOob`, `cudaMapLane`, `isLoweredMapKernel`, `cudaTileAccesses` (`LeanNative/CUDA/MapLower.lean`); `cudaMapLane_eq_refLane`, `cudaMapLane_map_anyOrder`
  - Refinement -> `mapLaneAdmitted`, `mapLaneCode`, `mapLane_refines` (`LeanNative/CUDA/Proofs.lean`), discharging the guard obligation with `RefinesOn.guard_intro` (`LeanNative/Semantics/Equiv.lean:261`)
  - Mutants -> `cudaTileNoBarrier_perm`, `cudaTileNoBarrier_readsStale`, `cudaTileNoBarrier_not_contract`, `cudaMapLaneOob_clobbersTail`, `cudaMapLaneOob_not_contract`

- **Reachable positive traces:**
  - `cudaMapLane_map_anyOrder`: the candidate lane `cudaMapLane cudaLanePred` run over the frozen `gpuHeap` in **every** order of the 4 lanes yields `afterOut [w32 2, w32 4, w32 9, w32 9]` — `n = 2`, the `[9, 9]` tail untouched. Obtained from `cudaMapLane_eq_refLane` (the candidate *is* the frozen `refLane .map`) plus the frozen `runLanes_anyOrder` / `refLane_commute`.
  - `cudaMapLane_eq_refLane`: for every `f` and every `MapLaunch`, `cudaMapLane cudaLanePred f L = refLane .map f L` on every lane and every heap.
  - `mapLane_refines`: on every environment where `tid` and `n` are bound `i64` words, `s.body` refines `.guard (.wordUlt .i64 tidVar nVar) s.body s.body` — the `@%p0` predicate is a zero-rollback guard, with no rollback on the `false` branch.
  - `lowerMapKernel_double_shape`: the lowering emits exactly the kernel listed above for `doubleShape` at `lanes = 4`. The emitted text round-trips (`parsePTXKernel 256 (ppPTXKernel k) = some k`) and `evalPTXKernel` runs it to `out = [2, 4, 9, 9]` with outcome `.ok` — no `dataRace`, no `barrierDivergence`.

- **Epistemic boundary:**
  - **Proved (`kernel-checked`, `0 sorry`, `0 native_decide`, `0 bv_decide`, `0 partial` / `unsafe` / `opaque`, no `maxHeartbeats` / `maxRecDepth` escalation):** `cudaMapLane_eq_refLane`, `cudaMapLane_map_anyOrder`, `cudaMapLaneOob_clobbersTail`, `cudaMapLaneOob_not_contract`, `cudaTileNoBarrier_perm`, `cudaTileNoBarrier_readsStale`, `cudaTileNoBarrier_not_contract`, `mapLane_refines`, `mapPrologue_laneGuard`, `lowerMapKernel_double_shape`, `lowerMapKernel_none_of_rejected`.
  - **Counterexample / mutant-refuted:**
    - Missing barrier: `cudaTileNoBarrier_not_contract` — `cudaTileAccesses false` violates the frozen `barrierEpochContract`; lane `1`'s store of slot `1` and lane `0`'s halo read of slot `1` are both in epoch `0`. `cudaTileNoBarrier_perm` exhibits the legal interleaving (every lane stores before it loads) and `cudaTileNoBarrier_readsStale` shows lane `0` reading the stale `.unit` for its halo slot.
    - Grid-bounded lane predicate: `cudaMapLaneOob_not_contract` — `cudaMapLane cudaLanePredOob` (`tid < L.grid` instead of `tid < L.n`) violates the frozen `gpuKernelContract .map laneProg doubleParams doubleBody`; `cudaMapLaneOob_clobbersTail` shows lanes `2` and `3` overwriting the `[9, 9]` tail with `[6, 8]`.
  - **Design note — why the halo read exists:** a pure `map` has no cross-lane dependency, so every correct scratch access pattern is a `tid -> slot` bijection for both store and load, no `Conflict` arises, and `barrierEpochContract` is vacuous — a missing-barrier mutant would be *unrefutable*. The lowering therefore reads a halo slot `tid + 1` (clamped to `tid` on the top lane) so the emitted trace is the frozen `neighborExchange` shape and the barrier is load-bearing. **The halo value lands in `%rh` and is not read by the one-parameter `map` lane body**; it exists to make the barrier observable, and is not part of the `map` semantics.
  - **Unchecked (caller obligations & TCB):**
    - `mapLane_refines` discharges the `RefinesOn` guard obligation on the `LNIR0` side (`ref = fast = s.body`, so the obligation is `RefinesOn.refl` composed with `guard_intro`). The PTX side of the connection is carried by the decidable shape theorems `lowerMapKernel_double_shape` and `mapPrologue_laneGuard` plus the `evalPTXKernel` run, **not** by a general PTX-readback theorem: there is no `readbackLaneBody` inverse to `lowerLaneBody`, so no theorem says the emitted PTX instruction stream denotes `s.body` for an arbitrary admitted shape. That general obligation is still open.
    - There is no general theorem that `cudaMapLane cudaLanePred` meets `gpuKernelContract` for every launch: as in the frozen lock, `KernelPost` is checked only on the concrete `mapLaunch` / `gpuHeap`.
    - The positive direction of `barrierEpochContract` for `cudaTileAccesses true` is **not** proved. Only the barrier-less mutant is refuted, which is what the gate requires.
    - Only `doubleShape` (the frozen `map (x ↦ x + x)`) is pinned by a decidable emitted-PTX theorem; the other admitted shapes are covered only by the total lowering and the admission tests.
    - `lanes` is a lowering parameter, not derived from the launch: `cudaTileAccesses` is stated for the emitted `lanes`, and the relation to `MapLaunch.grid` (one workgroup of `lanes` threads covering a `grid`-wide launch) is not formalised.
    - The `evalPTXKernel` end-to-end run is a `#eval`-checked witness in a scratch file, not a kernel-checked theorem: `decide` over `evalPTXKernel` exceeds the default `maxRecDepth`, and `maxRecDepth` / `native_decide` escalation is forbidden by the hygiene rules.
  - **Outside scope:** `left` / `right` stencils and the stencil `gpuKernelContract` instances; `Float` lanes; `.ptr` / `.obj` / `.unit` element types; lane bodies that branch, loop, call, allocate, or have more than one outcome; multi-dimensional grids, multiple workgroups, atomics, warp collectives; the Metal 3.0 half of Wave 2.

## Sites at `cd53b31`

| Obligation | Where it lives | Status |
| :--- | :--- | :--- |
| Gate 1 — lowering + candidate relation | `LeanNative/CUDA/MapLower.lean`, `LeanNative/CUDA/Syntax.lean` (section `Wave2Map`) | `lowerMapKernel` total, `lowerMapKernel_double_shape` pins the emitted PTX |
| Gate 2 — `RefinesOn` | `LeanNative/CUDA/Proofs.lean` (`mapLane_refines`) | discharged with `RefinesOn.guard_intro`; PTX readback obligation open |
| Gate 3a — missing-barrier mutant | `LeanNative/CUDA/Proofs.lean` (`cudaTileNoBarrier_*`) | refuted against the frozen `barrierEpochContract` |
| Gate 3b — grid-bounded lane predicate | `LeanNative/CUDA/Proofs.lean` (`cudaMapLaneOob_*`) | refuted against the frozen `gpuKernelContract .map` |
| Gate 4 — core stays GPU-free | `LeanNative.lean` | core imports no `LeanNative.CUDA` module |
