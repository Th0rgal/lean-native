# Spec Card — Wave 2 GPU Lowering: CUDA (`LNIR0 -> PTX 8.0`) for `map`-shaped loops

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `f58e6381c84390c5744dffcb7379b200c8d21fe3` (`origin/main`; Wave 2 spec lock `cd53b31`, PR #21 merged on top)
- **Track**: `feat/wave2-gpu-cuda`
- **Covered files**: `LeanNative/CUDA/MapLower.lean` (section `Wave2Map` + the lowering), `LeanNative/CUDA/Proofs.lean` (section `Wave2MapLowering`), `LeanNativeCUDA.lean`. `LeanNative/CUDA/Syntax.lean` is **byte-identical to `origin/main`** (`barrierEpoch` at line 240, as `SPEC_CARDS/WAVE2_SIMD_GPU.md` cites). Built by `LeanNativeCUDA`; `LeanNative` (core) imports none of it.

### Spec Card: `LeanNative.CUDA.MapLower` + `LeanNative.CUDA.Proofs` (`lean-native@f58e638`)

- **Intent & violation harm:** Wave 2 lowers `LNIR0` to PTX 8.0 for `map`-shaped loops. This card fixes what that lowering accepts, what PTX it emits, which lane predicate and scratch schedule it commits to, and which mutants the frozen contracts of `LeanNative/Semantics/Wave2Specs.lean` refute. A lane predicate bounded by the grid instead of `n`, or a workgroup tile published without a barrier, returns wrong data with no trap.

- **Layering:** The accepted shape is `MapShape { elem : ScalarTy; params : List Param; body : Code }` (`LeanNative/CUDA/MapLower.lean`, section `Wave2Map`). `mapShapeOk` is the admission test; `lowerMapKernel` is total and returns `none` for every shape `mapShapeOk` rejects. The emitted artifact is a `PTXKernel` (`LeanNative/CUDA/Syntax.lean`) checked by the real operational SIMT evaluator `evalPTXKernel` (`LeanNative/CUDA/Eval.lean`). The candidate relation `cudaMapLane` is stated over the frozen `MapLaunch` / `Heap` / `runLanes` of `Wave2Specs.lean`; the scratch schedule `cudaTileAccesses` is stated over the frozen `SharedAccess` / `runShared`.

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
  - Admission -> `MapShape`, `mapElemOk`, `mapOpOk`, `mapBodyOk`, `mapShapeOk`, `mapBodyVars` (`LeanNative/CUDA/MapLower.lean`, section `Wave2Map`); `lowerMapKernel_none_of_rejected` (`LeanNative/CUDA/Proofs.lean`)
  - Lowering -> `mapPTXType`, `mapBitType`, `laneReg`, `lowerLaneOp`, `lowerLaneBody`, `mapPrologue`, `mapLoadIn`, `mapTileStage`, `mapStoreOut`, `lowerMapKernel` (`LeanNative/CUDA/MapLower.lean`); `lowerMapKernel_double_shape`, `mapPrologue_laneGuard` (`LeanNative/CUDA/Proofs.lean`)
  - Candidate relation -> `cudaLanePred`, `cudaLanePredOob`, `cudaMapLane`, `isLoweredMapKernel`, `cudaTileAccesses` (`LeanNative/CUDA/MapLower.lean`); `cudaMapLane_eq_refLane`, `cudaMapLane_map_anyOrder`
  - Readback -> `IsLaneRegDecoder`, `readbackLaneOp`, `readbackLaneBody`, `laneCode` (`LeanNative/CUDA/MapLower.lean`); `readbackLaneOp_lowerLaneOp`, `readbackLaneBody_lowerLaneBody`, `lowerMapKernel_body_contains_lane`, `lowerMapKernel_laneCode_eq` (`LeanNative/CUDA/Proofs.lean`)
  - Refinement -> `mapLaneAdmitted`, `laneStream_refines` (`LeanNative/CUDA/Proofs.lean`), discharging the guard obligation with `RefinesOn.guard_intro` (`LeanNative/Semantics/Equiv.lean:261`)
  - Scratch schedule -> `cudaTileAccesses`, `tileAccess_shape`, `cudaTileBarrier_contract`
  - Mutants -> `cudaTileNoBarrier_perm`, `cudaTileNoBarrier_readsStale`, `cudaTileNoBarrier_not_contract`, `cudaMapLaneOob_clobbersTail`, `cudaMapLaneOob_not_contract`

- **Reachable positive traces:**
  - `cudaMapLane_map_anyOrder`: the candidate lane `cudaMapLane cudaLanePred` run over the frozen `gpuHeap` in **every** order of the 4 lanes yields `afterOut [w32 2, w32 4, w32 9, w32 9]` — `n = 2`, the `[9, 9]` tail untouched. Obtained from `cudaMapLane_eq_refLane` (the candidate *is* the frozen `refLane .map`) plus the frozen `runLanes_anyOrder` / `refLane_commute`.
  - `cudaMapLane_eq_refLane`: for every `f` and every `MapLaunch`, `cudaMapLane cudaLanePred f L = refLane .map f L` on every lane and every heap.
  - `readbackLaneOp_lowerLaneOp`: for every `IsLaneRegDecoder dec`, `lowerLaneOp elem dst op args = some ins` implies `readbackLaneOp elem dec ins = some (dst, op, args)`.
  - `readbackLaneBody_lowerLaneBody`: for every `IsLaneRegDecoder dec`, `lowerLaneBody elem body = some (st, src)` implies `readbackLaneBody elem dec src st = some body` — the emitted PTX lane statement stream reads back to exactly the admitted `LNIR0` lane body.
  - `lowerMapKernel_body_contains_lane`: `lowerMapKernel name lanes s = some k` with `lowerLaneBody s.elem s.body = some (st, src)` gives `k.body = mapPrologue ++ mapLoadIn … ++ mapTileStage … ++ st ++ mapStoreOut … ++ [.instr none .ret]` — the lane stream is a contiguous window of the emitted PTX.
  - `lowerMapKernel_laneCode_eq`: `laneCode s.elem dec src st = s.body`.
  - `laneStream_refines`: on every environment where `tid` and `n` are bound `i64` words, `s.body` refines `.guard (.wordUlt .i64 tidVar nVar) (laneCode s.elem dec src st) (laneCode s.elem dec src st)` — the `@%p0` predicate is a zero-rollback guard over the **read-back** lane code.
  - `cudaTileBarrier_contract`: `barrierEpochContract (cudaTileAccesses true)` holds for every `lanes`.
  - `lowerMapKernel_double_shape`: the lowering emits exactly the kernel listed above for `doubleShape` at `lanes = 4`. The emitted text round-trips (`parsePTXKernel 256 (ppPTXKernel k) = some k`) and `evalPTXKernel` runs it to `out = [2, 4, 9, 9]` with outcome `.ok` — no `dataRace`, no `barrierDivergence`.

- **Epistemic boundary:**
  - **Proved (`kernel-checked`, `0 sorry`, `0 native_decide`, `0 bv_decide`, `0 partial` / `unsafe` / `opaque`, no `maxHeartbeats` / `maxRecDepth` escalation):** `cudaMapLane_eq_refLane`, `cudaMapLane_map_anyOrder`, `cudaMapLaneOob_clobbersTail`, `cudaMapLaneOob_not_contract`, `cudaTileNoBarrier_perm`, `cudaTileNoBarrier_readsStale`, `cudaTileNoBarrier_not_contract`, `tileAccess_shape`, `cudaTileBarrier_contract`, `readbackLaneOp_lowerLaneOp`, `readbackLaneBody_lowerLaneBody`, `lowerMapKernel_body_contains_lane`, `lowerMapKernel_laneCode_eq`, `laneStream_refines`, `mapPrologue_laneGuard`, `lowerMapKernel_double_shape`, `lowerMapKernel_none_of_rejected`.
  - **Counterexample / mutant-refuted:**
    - Missing barrier: `cudaTileNoBarrier_not_contract` — `cudaTileAccesses false` violates the frozen `barrierEpochContract`; lane `1`'s store of slot `1` and lane `0`'s halo read of slot `1` are both in epoch `0`. `cudaTileNoBarrier_perm` exhibits the legal interleaving (every lane stores before it loads) and `cudaTileNoBarrier_readsStale` shows lane `0` reading the stale `.unit` for its halo slot.
    - Grid-bounded lane predicate: `cudaMapLaneOob_not_contract` — `cudaMapLane cudaLanePredOob` (`tid < L.grid` instead of `tid < L.n`) violates the frozen `gpuKernelContract .map laneProg doubleParams doubleBody`; `cudaMapLaneOob_clobbersTail` shows lanes `2` and `3` overwriting the `[9, 9]` tail with `[6, 8]`.
  - **Design note — why the halo read exists:** a pure `map` has no cross-lane dependency, so every correct scratch access pattern is a `tid -> slot` bijection for both store and load, no `Conflict` arises, and `barrierEpochContract` is vacuous — a missing-barrier mutant would be *unrefutable*. The lowering therefore reads a halo slot `tid + 1` (clamped to `tid` on the top lane) so the emitted trace is the frozen `neighborExchange` shape and the barrier is load-bearing. **The halo value lands in `%rh` and is not read by the one-parameter `map` lane body**; it exists to make the barrier observable, and is not part of the `map` semantics.
  - **Unchecked (caller obligations & TCB):**
    - The PTX readback is now a theorem, but **conditional on `IsLaneRegDecoder dec`** (`∀ v, dec (laneReg v) = some v`). **No concrete decoder is proved to exist**: Lean 4.36 has no usable `Nat.repr` / `Nat.toDigits` injectivity or `ofDigits_toDigits` roundtrip, so `String.toNat? (toString v) = some v` is not discharged. The roundtrip therefore says *if* the lane-register names are decodable, the emitted lane stream denotes `s.body`; the existence of such a decoder is an open caller obligation.
    - `laneStream_refines` is an **equality** obligation, not a nontrivial refinement: by `lowerMapKernel_laneCode_eq` the read-back lane code and `s.body` are provably the same `Code`, so the `hFast` premise of `guard_intro` is `RefinesOn.refl` after rewriting. `RefinesOn` relates two `Code`s, so no stronger statement is expressible at this layer. The PTX-side content of Gate 2 is carried by `readbackLaneOp_lowerLaneOp` + `readbackLaneBody_lowerLaneBody` + `lowerMapKernel_body_contains_lane`, not by `laneStream_refines`.
    - The readback is a **syntactic** inverse on the emitted instruction stream. It is not a statement about `evalPTXKernel` semantics, and it does not cover `mapPrologue` / `mapLoadIn` / `mapTileStage` / `mapStoreOut`, whose shape is pinned only by the decidable theorems `lowerMapKernel_double_shape` and `mapPrologue_laneGuard`.
    - There is no general theorem that `cudaMapLane cudaLanePred` meets `gpuKernelContract` for every launch: as in the frozen lock, `KernelPost` is checked only on the concrete `mapLaunch` / `gpuHeap`.
    - Only `doubleShape` (the frozen `map (x ↦ x + x)`) is pinned by a decidable emitted-PTX theorem; the other admitted shapes are covered only by the total lowering and the admission tests.
    - `lanes` is a lowering parameter, not derived from the launch: `cudaTileAccesses` is stated for the emitted `lanes`, and the relation to `MapLaunch.grid` (one workgroup of `lanes` threads covering a `grid`-wide launch) is not formalised.
    - The `evalPTXKernel` end-to-end run is a `#eval`-checked witness in a scratch file, not a kernel-checked theorem: `decide` over `evalPTXKernel` exceeds the default `maxRecDepth`, and `maxRecDepth` / `native_decide` escalation is forbidden by the hygiene rules.
  - **Outside scope:** `left` / `right` stencils and the stencil `gpuKernelContract` instances; `Float` lanes; `.ptr` / `.obj` / `.unit` element types; lane bodies that branch, loop, call, allocate, or have more than one outcome; multi-dimensional grids, multiple workgroups, atomics, warp collectives; the Metal 3.0 half of Wave 2.

## Sites at `f58e638`

| Obligation | Where it lives | Status |
| :--- | :--- | :--- |
| Gate 1 — lowering + candidate relation | `LeanNative/CUDA/MapLower.lean` (section `Wave2Map` + lowering) | `lowerMapKernel` total, `lowerMapKernel_double_shape` pins the emitted PTX |
| Gate 2 — PTX readback | `LeanNative/CUDA/Proofs.lean` (`readbackLaneOp_lowerLaneOp`, `readbackLaneBody_lowerLaneBody`, `lowerMapKernel_body_contains_lane`, `lowerMapKernel_laneCode_eq`) | discharged, conditional on `IsLaneRegDecoder`; no concrete decoder proved |
| Gate 2 — `RefinesOn` | `LeanNative/CUDA/Proofs.lean` (`laneStream_refines`) | discharged with `RefinesOn.guard_intro` over the read-back lane code |
| Gate 3a — missing-barrier mutant | `LeanNative/CUDA/Proofs.lean` (`cudaTileNoBarrier_*`) | refuted against the frozen `barrierEpochContract` |
| Gate 3a — barrier-ful positive direction | `LeanNative/CUDA/Proofs.lean` (`tileAccess_shape`, `cudaTileBarrier_contract`) | proved: `barrierEpochContract (cudaTileAccesses true)` for every `lanes` |
| Gate 3b — grid-bounded lane predicate | `LeanNative/CUDA/Proofs.lean` (`cudaMapLaneOob_*`) | refuted against the frozen `gpuKernelContract .map` |
| Gate 4 — core stays GPU-free | `LeanNative.lean` | core imports no `LeanNative.CUDA` module |
