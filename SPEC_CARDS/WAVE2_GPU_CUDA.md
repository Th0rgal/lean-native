# Spec Card — Wave 2 GPU Lowering: CUDA (`LNIR0 -> PTX 8.0`) for `map`-shaped loops

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `a9fcf2299b359f84c95cbaf050dc062df7b41871` (`origin/main`; Wave 2 spec lock `cd53b31`, PR #21, Wave 1 #19, and CI/cache #23/#27 merged on top)
- **Track**: `feat/wave2-gpu-cuda`
- **Covered files**: `LeanNative/CUDA/MapLower.lean` (section `Wave2Map` + the lowering), `LeanNative/CUDA/Proofs.lean` (section `Wave2MapLowering`), `LeanNativeCUDA.lean`. `LeanNative/CUDA/Syntax.lean` is **byte-identical to `origin/main`** (`barrierEpoch` at line 240, as `SPEC_CARDS/WAVE2_SIMD_GPU.md` cites). Built by `LeanNativeCUDA`; `LeanNative` (core) imports none of it.

### Spec Card: `LeanNative.CUDA.MapLower` + `LeanNative.CUDA.Proofs` (`lean-native@a9fcf22`)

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
  - Readback -> `IsLaneRegDecoder`, `laneRegDec`, `readbackLaneOp`, `readbackLaneBody`, `laneCode`
    (`LeanNative/CUDA/MapLower.lean`); `laneRegDec_laneReg`, `readbackLaneOp_lowerLaneOp`,
    `readbackLaneBody_lowerLaneBody`, `readbackLaneOp_laneRegDec`, `readbackLaneBody_laneRegDec`,
    `lowerMapKernel_body_contains_lane`, `lowerMapKernel_laneCode_eq`, `lowerMapKernel_laneCode_laneRegDec`
    (`LeanNative/CUDA/Proofs.lean`)
  - Lane-level `OmniEval` agreement -> `MapLaneBody`, `evalLaneCode`, `ptxLaneVal`, `ptxMapLaneCode`,
    `mapLaneAdmittedLt` (`LeanNative/CUDA/MapLower.lean`); `evalLaneCode_of_omniEval`,
    `ptxLaneVal_eq_of_laneBodyComputes`, `ptxLaneVal_eq_f`, `evalGuard_tid_lt`, `ptxMapLaneCode_lowerMapKernel`,
    `ptxMapLane_refines` (`LeanNative/CUDA/Proofs.lean`)
  - Kernel-derived candidate relation -> `ptxMapLane` (`LeanNative/CUDA/MapLower.lean`);
    `ptxMapLane_eq_cudaMapLane` (`LeanNative/CUDA/Proofs.lean`)
  - Refinement -> `mapLaneAdmitted`, `laneStream_refines` (`LeanNative/CUDA/Proofs.lean`), discharging the guard obligation with `RefinesOn.guard_intro` (`LeanNative/Semantics/Equiv.lean:261`)
  - Scratch schedule -> `cudaTileAccesses`, `tileAccess_shape`, `cudaTileBarrier_contract`
  - Mutants -> `cudaTileNoBarrier_perm`, `cudaTileNoBarrier_readsStale`, `cudaTileNoBarrier_not_contract`, `cudaMapLaneOob_clobbersTail`, `cudaMapLaneOob_not_contract`

- **Reachable positive traces:**
  - `cudaMapLane_map_anyOrder`: the candidate lane `cudaMapLane cudaLanePred` run over the frozen `gpuHeap` in **every** order of the 4 lanes yields `afterOut [w32 2, w32 4, w32 9, w32 9]` — `n = 2`, the `[9, 9]` tail untouched. Obtained from `cudaMapLane_eq_refLane` (the candidate *is* the frozen `refLane .map`) plus the frozen `runLanes_anyOrder` / `refLane_commute`.
  - `cudaMapLane_eq_refLane`: for every `f` and every `MapLaunch`, `cudaMapLane cudaLanePred f L = refLane .map f L` on every lane and every heap.
  - `laneRegDec_laneReg`: `IsLaneRegDecoder laneRegDec` — the concrete decoder (strip the `"%r"` prefix, then
    `String.toNat?`) inverts `laneReg` on **every** lane register, so no decoder hypothesis is left open.
  - `readbackLaneOp_lowerLaneOp`: for every `IsLaneRegDecoder dec`, `lowerLaneOp elem dst op args = some ins`
    implies `readbackLaneOp elem dec ins = some (dst, op, args)`; `readbackLaneOp_laneRegDec` is the unconditional
    instance at `dec = laneRegDec`.
  - `readbackLaneBody_lowerLaneBody`: for every `IsLaneRegDecoder dec`, `lowerLaneBody elem body = some (st, src)`
    implies `readbackLaneBody elem dec src st = some body` — the emitted PTX lane statement stream reads back to
    exactly the admitted `LNIR0` lane body; `readbackLaneBody_laneRegDec` is the unconditional instance.
  - `lowerMapKernel_body_contains_lane`: `lowerMapKernel name lanes s = some k` with `lowerLaneBody s.elem s.body = some (st, src)` gives `k.body = mapPrologue ++ mapLoadIn … ++ mapTileStage … ++ st ++ mapStoreOut … ++ [.instr none .ret]` — the lane stream is a contiguous window of the emitted PTX.
  - `lowerMapKernel_laneCode_eq`: `laneCode s.elem dec src st = s.body`; `lowerMapKernel_laneCode_laneRegDec` is
    the unconditional instance.
  - `evalLaneCode_of_omniEval`: for every `MapLaneBody c` and `OmniEval prog env [] h c (fun r' h' => r' = r ∧ h' =
    h)`, `evalLaneCode c env h = some r` — proved by induction on `MapLaneBody`, the lane-level route (never
    reduces the whole kernel).
  - `ptxLaneVal_eq_of_laneBodyComputes`: `lowerLaneBody s.elem s.body = some (st, src)`, `MapLaneBody s.body` and
    `LaneBodyComputes prog s.params s.body f h [args]` imply `ptxLaneVal s laneRegDec st src s.params args h = f
    args` — **the value the read-back of the emitted PTX lane stream stores is exactly the function the source lane
    body computes**. This is the PTX-side semantic agreement.
  - `ptxMapLaneCode_lowerMapKernel`: `lowerMapKernel name lanes s = some k` and `lowerLaneBody s.elem s.body = some
    (st, src)` imply the lane stream is a contiguous window of `k.body` **and** `ptxMapLaneCode s laneRegDec st src
    tidVar nVar = .guard (.wordUlt .i64 tidVar nVar) s.body .unreachable`.
  - `ptxMapLane_refines`: `RefinesOn prog prog (mapLaneAdmittedLt tidVar nVar) s.body (ptxMapLaneCode s laneRegDec
    st src tidVar nVar)` — discharged with `OmniEval.guardTrue`, **not** with `RefinesOn.refl`.
  - `ptxMapLane_eq_cudaMapLane`: `ptxMapLane s laneRegDec st src s.params f L tid h = cudaMapLane cudaLanePred f L
    tid h` whenever the source lane body computes `f` — the kernel-derived candidate relation agrees with the
    abstract one.
  - `laneStream_refines`: on every environment where `tid` and `n` are bound `i64` words, `s.body` refines `.guard (.wordUlt .i64 tidVar nVar) (laneCode s.elem dec src st) (laneCode s.elem dec src st)` — the `@%p0` predicate is a zero-rollback guard over the **read-back** lane code.
  - `cudaTileBarrier_contract`: `barrierEpochContract (cudaTileAccesses true)` holds for every `lanes`.
  - `lowerMapKernel_double_shape`: the lowering emits exactly the kernel listed above for `doubleShape` at `lanes = 4`. The emitted text round-trips (`parsePTXKernel 256 (ppPTXKernel k) = some k`) and `evalPTXKernel` runs it to `out = [2, 4, 9, 9]` with outcome `.ok` — no `dataRace`, no `barrierDivergence`.

- **Epistemic boundary:**
  - **Proved (`kernel-checked`, `0 sorry`, `0 native_decide`, `0 bv_decide`, `0 partial` / `unsafe` / `opaque`, no
    `maxHeartbeats` / `maxRecDepth` escalation):** `cudaMapLane_eq_refLane`, `cudaMapLane_map_anyOrder`,
    `cudaMapLaneOob_clobbersTail`, `cudaMapLaneOob_not_contract`, `cudaTileNoBarrier_perm`,
    `cudaTileNoBarrier_readsStale`, `cudaTileNoBarrier_not_contract`, `tileAccess_shape`,
    `cudaTileBarrier_contract`, `laneRegDec_laneReg`, `readbackLaneOp_lowerLaneOp`,
    `readbackLaneBody_lowerLaneBody`, `readbackLaneOp_laneRegDec`, `readbackLaneBody_laneRegDec`,
    `lowerMapKernel_body_contains_lane`, `lowerMapKernel_laneCode_eq`, `lowerMapKernel_laneCode_laneRegDec`,
    `evalLaneCode_of_omniEval`, `ptxLaneVal_eq_of_laneBodyComputes`, `ptxLaneVal_eq_f`, `evalGuard_tid_lt`,
    `ptxMapLaneCode_lowerMapKernel`, `ptxMapLane_refines`, `ptxMapLane_eq_cudaMapLane`, `laneStream_refines`,
    `mapPrologue_laneGuard`, `lowerMapKernel_double_shape`, `lowerMapKernel_none_of_rejected`.
  - **Counterexample / mutant-refuted:**
    - Missing barrier: `cudaTileNoBarrier_not_contract` — `cudaTileAccesses false` violates the frozen `barrierEpochContract`; lane `1`'s store of slot `1` and lane `0`'s halo read of slot `1` are both in epoch `0`. `cudaTileNoBarrier_perm` exhibits the legal interleaving (every lane stores before it loads) and `cudaTileNoBarrier_readsStale` shows lane `0` reading the stale `.unit` for its halo slot.
    - Grid-bounded lane predicate: `cudaMapLaneOob_not_contract` — `cudaMapLane cudaLanePredOob` (`tid < L.grid` instead of `tid < L.n`) violates the frozen `gpuKernelContract .map laneProg doubleParams doubleBody`; `cudaMapLaneOob_clobbersTail` shows lanes `2` and `3` overwriting the `[9, 9]` tail with `[6, 8]`.
  - **Over-read risk — the halo value is discarded.** The halo load lands in `%rh`, which the one-parameter `map`
    lane body never reads. The barrier is therefore load-bearing **only for the abstract `cudaTileAccesses` scratch
    trace** (`cudaTileNoBarrier_readsStale`, `cudaTileNoBarrier_not_contract`, `cudaTileBarrier_contract`), **not
    for the `map` result**: no `map` output depends on the halo value, so the barrier theorems do not witness
    anything about the emitted kernel's `map` semantics.
  - **Design note — why the halo read exists:** a pure `map` has no cross-lane dependency, so every correct scratch access pattern is a `tid -> slot` bijection for both store and load, no `Conflict` arises, and `barrierEpochContract` is vacuous — a missing-barrier mutant would be *unrefutable*. The lowering therefore reads a halo slot `tid + 1` (clamped to `tid` on the top lane) so the emitted trace is the frozen `neighborExchange` shape and the barrier is load-bearing. **The halo value lands in `%rh` and is not read by the one-parameter `map` lane body**; it exists to make the barrier observable, and is not part of the `map` semantics.
  - **Unchecked (caller obligations & TCB):**
    - The PTX readback is **unconditional**: `laneRegDec_laneReg` discharges `IsLaneRegDecoder laneRegDec`
      (`Nat.toNat?_repr` + `Nat.toList_repr`), and `readbackLaneOp_laneRegDec` / `readbackLaneBody_laneRegDec` /
      `lowerMapKernel_laneCode_laneRegDec` are the hypothesis-free instances. The conditional `IsLaneRegDecoder`
      versions are kept because they are strictly stronger.
    - **`laneStream_refines` is an equality obligation, not a nontrivial refinement.** By
      `lowerMapKernel_laneCode_eq` the read-back lane code and `s.body` are provably the same `Code`, so the
      `hFast` premise of `guard_intro` is `RefinesOn.refl` after rewriting. `RefinesOn`
      (`LeanNative/Semantics/Equiv.lean:222`) relates two `Code`s, so a Code-to-PTX refinement is **inexpressible
      at this layer**; the PTX-side content of Gate 2 is carried by the readback chain and by
      `ptxLaneVal_eq_of_laneBodyComputes`, not by a `RefinesOn` statement. `ptxMapLane_refines` is the kernel-tied
      variant and is discharged with `OmniEval.guardTrue` rather than `RefinesOn.refl`.
    - **The lane-level agreement is over the read-back `Code`, not over `evalPTXKernel`.** `evalLaneCode` evaluates
      the `LNIR0` code that `readbackLaneBody` recovers from the emitted instructions; it does **not** run the PTX
      evaluator. No theorem connects `evalPTXKernel` to `OmniEval`, and none connects `mapPrologue` / `mapLoadIn` /
      `mapTileStage` / `mapStoreOut` to `OmniEval` — their shape is pinned only by the decidable theorems
      `lowerMapKernel_double_shape` and `mapPrologue_laneGuard`.
    - **`cudaMapLane` is abstract and does not mention PTX.** `cudaMapLane` (`LeanNative/CUDA/MapLower.lean`) is
      defined directly over `refLane`/`cudaLanePred`; the kernel-derived candidate is `ptxMapLane`, and
      `ptxMapLane_eq_cudaMapLane` shows the two agree. Accordingly `cudaMapLane_eq_refLane` is a `rfl`-style
      identity against `refLane` and says nothing about PTX: it is a sanity check on the candidate predicate, not a
      lowering theorem.
    - There is no general theorem that `cudaMapLane cudaLanePred` meets `gpuKernelContract` for every launch: as in the frozen lock, `KernelPost` is checked only on the concrete `mapLaunch` / `gpuHeap`.
    - Only `doubleShape` (the frozen `map (x ↦ x + x)`) is pinned by a decidable emitted-PTX theorem; the other admitted shapes are covered only by the total lowering and the admission tests.
    - `lanes` is a lowering parameter, not derived from the launch: `cudaTileAccesses` is stated for the emitted `lanes`, and the relation to `MapLaunch.grid` (one workgroup of `lanes` threads covering a `grid`-wide launch) is not formalised.
    - The `evalPTXKernel` end-to-end run is a `#eval`-checked witness in a scratch file, not a kernel-checked theorem: `decide` over `evalPTXKernel` exceeds the default `maxRecDepth`, and `maxRecDepth` / `native_decide` escalation is forbidden by the hygiene rules.
  - **Outside scope:** `left` / `right` stencils and the stencil `gpuKernelContract` instances; `Float` lanes; `.ptr` / `.obj` / `.unit` element types; lane bodies that branch, loop, call, allocate, or have more than one outcome; multi-dimensional grids, multiple workgroups, atomics, warp collectives; the Metal 3.0 half of Wave 2.

## Sites at `f58e638`

| Obligation | Where it lives | Status |
| :--- | :--- | :--- |
| Gate 1 — lowering + candidate relation | `LeanNative/CUDA/MapLower.lean` (section `Wave2Map` + lowering) | `lowerMapKernel` total, `lowerMapKernel_double_shape` pins the emitted PTX |
| Gate 2 — PTX readback | `LeanNative/CUDA/Proofs.lean` (`laneRegDec_laneReg`, `readbackLaneOp_laneRegDec`,
`readbackLaneBody_laneRegDec`, `lowerMapKernel_laneCode_laneRegDec`) | discharged, unconditional (concrete
`laneRegDec`) |
| Gate 2 — lane-level `OmniEval` agreement | `LeanNative/CUDA/Proofs.lean` (`evalLaneCode_of_omniEval`,
`ptxLaneVal_eq_of_laneBodyComputes`) | discharged over the read-back `Code`; no `evalPTXKernel`/`OmniEval` bridge |
| Gate 2 — `RefinesOn` | `LeanNative/CUDA/Proofs.lean` (`ptxMapLane_refines`, `laneStream_refines`) |
`ptxMapLane_refines` discharged with `OmniEval.guardTrue`; `laneStream_refines` is an equality obligation
(Code-to-PTX refinement inexpressible) |
| Candidate relation vs kernel | `LeanNative/CUDA/Proofs.lean` (`ptxMapLane_eq_cudaMapLane`) | `ptxMapLane` reads
the lowered stream; `cudaMapLane` is abstract (disclosed) |
| Gate 3a — missing-barrier mutant | `LeanNative/CUDA/Proofs.lean` (`cudaTileNoBarrier_*`) | refuted against the frozen `barrierEpochContract` |
| Gate 3a — barrier-ful positive direction | `LeanNative/CUDA/Proofs.lean` (`tileAccess_shape`, `cudaTileBarrier_contract`) | proved: `barrierEpochContract (cudaTileAccesses true)` for every `lanes` |
| Gate 3b — grid-bounded lane predicate | `LeanNative/CUDA/Proofs.lean` (`cudaMapLaneOob_*`) | refuted against the frozen `gpuKernelContract .map` |
| Gate 4 — core stays GPU-free | `LeanNative.lean` | core imports no `LeanNative.CUDA` module |
