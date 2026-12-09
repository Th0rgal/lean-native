# Spec Card — Wave 2 GPU Lowering: CUDA (`LNIR0 -> PTX 8.0`) for `map`-shaped loops

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `a9fcf2299b359f84c95cbaf050dc062df7b41871` (`origin/main`; Wave 2 spec lock `cd53b31`, PR #21, Wave 1 #19, and CI/cache #23/#27 merged on top)
- **Track**: `feat/wave2-gpu-cuda`
- **Covered files**: `LeanNative/CUDA/MapLower.lean` (section `Wave2Map`, the lowering, the mutants, the assembler fixtures), `LeanNative/CUDA/PTXFixtures.lean` (fixture emitter), `LeanNative/CUDA/Proofs.lean` (section `Wave2MapLowering`), `LeanNativeCUDA.lean`, `.github/workflows/cuda-ptxas.yml`. `LeanNative/CUDA/Syntax.lean` and `LeanNative/CUDA/Eval.lean` are **byte-identical to `origin/main`**. Built by `LeanNativeCUDA`; `LeanNative` (core) imports none of it.
- **Wave 2 GPU gate: OPEN.** This card records a lowering, executable evidence and mutant refutations. It does **not** claim general correctness of the lowering (see *Epistemic boundary*).

### Spec Card: `LeanNative.CUDA.MapLower` + `LeanNative.CUDA.Proofs` (`lean-native@a9fcf22`)

- **Intent & violation harm:** Wave 2 lowers `LNIR0` to PTX 8.0 for `map`-shaped loops. This card fixes what that lowering accepts, the PTX it emits, and which mutants of that PTX the repository PTX evaluator (`LeanNative/CUDA/Eval.lean`) and the frozen `KernelPost` of `LeanNative/Semantics/Wave2Specs.lean` refute. An index without the block offset, or a lane predicate bounded by the grid instead of `n`, returns wrong data or races with no trap.

- **Layering:** The accepted shape is `MapShape { elem : ScalarTy; params : List Param; body : Code }` (section `Wave2Map`). `mapShapeOk` is the admission test; `lowerMapKernel` is total and returns `none` for every shape `mapShapeOk` rejects. The emitted artifact is a `PTXKernel` (`Syntax.lean`). Its behaviour is established by **running the emitted kernel in the repository SIMT evaluator `evalPTXKernel`** (`Eval.lean`): nothing is read back from the PTX, and there is no second `LNIR0` interpreter. Input and output heaps are related to evaluator byte memory by `heapMem` / `launchParams` / `ptxPostHeap` (`Proofs.lean`, section 5b).

- **Admission (`mapShapeOk`), exactly:**
  - `mapElemOk elem` — `elem` is `.i32` or `.i64` only.
  - `params.length = 1`, and every parameter is `.scalar elem`.
  - `mapBodyOk elem bound body` — a straight-line chain of `.letOp dst (.scalar elem) op args k` whose `op` satisfies `mapOpOk elem op` (`copy`, `add`, `sub`, `mul`, `band`, `bor`, `bxor`, all at type `elem`), whose `args` are all already bound, ending in `.ret src` with `src` bound.
  - Every other shape lowers to `none` (`lowerMapKernel_none_of_rejected`).

- **Emitted PTX (launch-agnostic; `lowerMapKernel_double_shape` pins it for the frozen `map (x ↦ x + x)`):**
  - `.visible .entry`, parameters `(in_ptr, out_ptr, n : .u64)`, **no `.shared` declaration**; registers `%rd<13>` (`.u64`), `%p<1>` (`.pred`), `%r<k>` (`.u32`/`.u64`, one per lane variable), `%idx<1>` (`.u32`). Every register used is declared, and every declaration has count ≥ 1.
  - `mapPrologue`: load the three parameters; for each of `%ctaid.x`, `%ntid.x`, `%tid.x`: `mov.u32 %idx0, <sreg>` then `cvt.u64.u32` into a `.u64` register (special registers are `.u32`; none is used as a `mul`/`mul.wide` operand); `gtid = ctaid.x * ntid.x + tid.x` in `%rd7`; `setp.lt.u64 %p0, %rd7, %rd2` (`gtid < n`).
  - `mapLoadIn` / lane body / `mapStoreOut`: every instruction is `@%p0`-predicated; load `in[gtid]`, one PTX ALU instruction per `letOp` (`mov`, `add`, `sub`, `mul.lo` at `.u32`/`.u64`; `and`/`or`/`xor` at `.b32`/`.b64`), store `out[gtid]`; then `ret`.
  - `lowerMapModule` wraps it in `.version 8.0`, `.target sm_70`, `.address_size 64`.

- **Steward review (PR #25), defect by defect:**
  1. `mov.u64 %rd3, %tid.x` width mismatch — **fixed**: `mov.u32` into `%idx0` + `cvt.u64.u32`. ptxas rejects the old form (`Arguments mismatch for instruction 'mov'`; CI negative control) and accepts the new one.
  2. `%rh` used under `.reg … %rh<0>` — **fixed**: the halo register is gone; all registers declared with count ≥ 1.
  3. `%tid.x`-only index / tile store out of bounds — **fixed**: global index `ctaid.x * ntid.x + tid.x`; no shared tile (`lowerMapKernel_noShared`). Refuted mutant: `evalMapKernel_tidOnly_races`.
  4. Unused tile / halo loads — **fixed**: removed; the kernel has no `.shared` access and no `bar.sync` for any accepted shape (`lowerMapKernel_noShared`).
  5. Readback + second interpreter, no `runCTA`, no ptxas/device test — **partially fixed**: the readback machinery is deleted; the evidence is now `evalPTXKernel` runs of the emitted kernel (which go through `runCTA`) plus ptxas in CI. **No device test** and **no general simulation theorem** (OPEN, below).

- **Requirement mapping:**
  - Admission -> `MapShape`, `mapElemOk`, `mapOpOk`, `mapBodyOk`, `mapShapeOk`, `mapBodyVars`; `lowerMapKernel_none_of_rejected`
  - Lowering -> `mapPTXType`, `mapBitType`, `laneReg`, `lowerLaneOp`, `lowerLaneBody`, `mapPrologue`, `mapLoadIn`, `mapStoreOut`, `lowerMapKernel`, `lowerMapModule`; `lowerMapKernel_double_shape`, `lowerMapKernel_body_eq`
  - No shared memory / barriers -> `isSharedOrSync`, `hasSharedOrSync`; `hasSharedOrSync_append`, `isSharedOrSync_lowerLaneOp`, `lowerLaneBody_noShared`, `lowerMapKernel_noShared`
  - Heap ↔ evaluator memory -> `cellSlots`, `cellAddr`, `storeWords`, `loadWords`, `heapMem`, `launchParams`, `ptxPostHeap`, `evalMapKernelOnHeap`; `heapMem_gpuHeap`, `launchParams_mapLaunch`
  - Evaluator witnesses -> `evalMapKernel_frozenWitness`, `evalMapKernel_frozenWitness_post`, `evalMapKernel_launchSweep`
  - Mutants -> `dropBlockOffset`, `oobGuard`; `evalMapKernel_tidOnly_races`, `evalMapKernel_tidOnly_singleBlock`, `evalMapKernel_oobGuard_clobbersTail`, `evalMapKernel_oobGuard_not_post`
  - Abstract model (not derived from PTX) -> `cudaLanePred`, `cudaLanePredOob`, `cudaMapLane`, `isLoweredMapKernel`
  - Assembler fixtures -> `mapAllOpsBody`, `mapAllOpsShape`, `mapDoubleShape`, `mapModuleBody`, `mapPTXFixtures`, `emitMapPTXFixtures`; CI `cuda-ptxas.yml`

- **Reachable positive traces (kernel-checked by `decide`):**
  - `evalMapKernel_frozenWitness`: the emitted `doubleKernel`, run by `evalPTXKernel` (fuel 85) on one block of 4 threads over the frozen `gpuHeap` / `mapLaunch` (`n = 2`), yields `afterOut [w32 2, w32 4, w32 9, w32 9]`; `evalMapKernel_frozenWitness_post` shows that heap satisfies the frozen `KernelPost .map doubleFn`.
  - `evalMapKernel_launchSweep`: the same kernel, unmodified, on launches `1 × 4`, `2 × 2`, `4 × 1` and every `n ≤ 4`, doubles lanes `< n` and leaves later lanes untouched.

- **Counterexample / mutant-refuted (kernel-checked):**
  - Block offset dropped (`dropBlockOffset`, the reviewed indexing): a `2 × 2` launch is `.dataRace .global 20` (`evalMapKernel_tidOnly_races`); a single block cannot detect it (`evalMapKernel_tidOnly_singleBlock`), which is why the sweep runs several block shapes.
  - Lane predicate bounded by the grid (`oobGuard`): lanes 2 and 3 overwrite the tail, `[2, 4, 6, 8]` (`evalMapKernel_oobGuard_clobbersTail`), refuted against the frozen `KernelPost` (`evalMapKernel_oobGuard_not_post`).

- **Executable (outside the trusted base) — real NVIDIA `ptxas` 12.9.86:** the CI job `cuda-ptxas.yml` installs `nvidia-cuda-nvcc-cu12==12.9.86` (wheel pinned by URL + SHA-256), renders every `mapPTXFixtures` module with `ppPTXModule`, and requires `ptxas -arch=sm_70` and `-arch=sm_90` to accept each; a negative control requires the pre-fix `mov.u64 …, %tid.x` to be rejected. Local run (same binary): all 5 fixtures × {sm_70, sm_80, sm_90} pass with 0 errors — `map_double` 12 registers, `map_double_dropBlockOffset` 14, `map_double_oobGuard` 12, `map_allops_i32` 15, `map_allops_i64` 18. Assembling proves nothing about semantics: it only shows the text is valid PTX.

- **Epistemic boundary:**
  - **Proved (kernel-checked; `0 sorry`, `0 native_decide`, `0 bv_decide`, no `partial`/`unsafe`/`implemented_by`, no `maxHeartbeats`/`maxRecDepth` escalation; axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}):** every theorem named above.
  - **OPEN — general Gate 2 (lowering correctness):** no theorem says that for **every** admitted `MapShape`, launch and heap, `evalPTXKernel` of the lowered kernel produces the heap `OmniEval` / `KernelPost` prescribes. The evaluator evidence is for the frozen `double` shape on concrete launches only. A per-instruction bridge (lane registers mirror the `LNIR0` environment; checked register read/write lemmas for `.u32`/`.u64`) is prototyped but not merged; the composition through the prologue, the predicated load/store and the CTA scheduler is not done. The frozen `MapPre` (`Wave2Specs.lean:466`) also blocks a general statement in its current form: it places no constraint on input-cell `Val`s (`.ptr`, `.imm`, `.unit`, a `.word` of another width, or a non-canonical `.word .i32` with high bits set are all admitted), and `bindParamList` does not type-check arguments, so for `body = .ret p` or a `copy` chain `LNIR0` passes such a value through unchanged while PTX loads `byteWidth` masked bytes. A general theorem therefore needs either a governed strengthening of the precondition (cells hold `.word elem (elem.clamp b)`) or a conclusion modulo `clamp`; neither is claimed here.
  - **OPEN — no device test:** no kernel has run on NVIDIA hardware.
  - **Evaluator scope (disclosed):** `evalPTXKernel` runs one deterministic schedule (`stepFirstReadyThread` advances the first non-halted thread, so threads run in `tid` order within a CTA and CTAs in grid order); its race detector, not interleaving, is what exposes `dropBlockOffset`. The evaluator does not check special-register operand widths and expands a count-0 `.reg` declaration to one register, so it would not have caught defects 1 and 2: those are caught by ptxas.
  - **Abstract model:** `cudaMapLane` is stated directly over `Heap`; it is not derived from the PTX and no theorem ties it to `evalPTXKernel`.
  - **Outside scope:** `left` / `right` stencils; `Float` lanes; `i1`/`i8`/`i16`/`usize`; lane bodies that branch, loop, call or allocate; multi-dimensional grids; atomics; warp collectives; the Metal 3.0 half of Wave 2.

## Sites

| Obligation | Where it lives | Status |
| :--- | :--- | :--- |
| Gate 1 — lowering, admission | `MapLower.lean`; `lowerMapKernel_double_shape`, `lowerMapKernel_none_of_rejected`, `lowerMapKernel_body_eq` | proved |
| No shared memory / barrier | `lowerMapKernel_noShared` | proved for every accepted shape |
| Gate 1 — evaluator witness + launch sweep | `evalMapKernel_frozenWitness(_post)`, `evalMapKernel_launchSweep` | proved for `double` on concrete launches |
| Gate 2 — general lowering correctness | — | **OPEN** |
| Gate 3b — block-offset mutant | `evalMapKernel_tidOnly_races` | refuted (data race) |
| Gate 3b — grid-bounded predicate mutant | `evalMapKernel_oobGuard_*` | refuted against frozen `KernelPost` |
| Assembler validity | `.github/workflows/cuda-ptxas.yml` | executable, not a proof |
| Device execution | — | **OPEN** |
| Gate 4 — core stays GPU-free | `LeanNative.lean` | core imports no `LeanNative.CUDA` module |
