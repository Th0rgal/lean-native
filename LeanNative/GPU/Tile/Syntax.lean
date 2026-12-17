/-!
# `LeanNative.GPU.Tile.Syntax` - Exact-integer tensor-tile primitives for Hopper `sm_90` and CDNA3 `gfx942`

A small, total, **exact-integer** model of the two warp/wave-level matrix-multiply tile primitives
the repository models for its NVIDIA Hopper (`sm_90`) and AMD CDNA3 (`gfx942`) targets:

* Hopper `sm_90`: `wgmma.mma_async.sync.aligned.m64nNk16.s32.s8.s8` - a warpgroup (4 warps,
  128 lanes) issues a `64 x N x 16` `s8` matrix multiply accumulating into `s32` registers.
* CDNA3 `gfx942`: `v_mfma_i32_16x16x16_i8` - a wavefront (64 lanes) issues a `16 x 16 x 16`
  `i8` matrix multiply accumulating into `i32` registers.

Both instructions are modelled over **exact integer `Int` matrices**:

```
Tile m n := Fin m → Fin n → Int
```

No floating-point exponent/mantissa conversion is involved: the tile multiply-accumulate is exact
integer arithmetic, so Hopper and CDNA3 compute the same output for the same tile shape and inputs.
The asynchronous copy engine (`cp.async.bulk.tensor`, TMA) and the shared-memory barrier
(`mbarrier.init` / `mbarrier.arrive` / `mbarrier.try_wait.parity`) are modelled as pure state
transitions that track exact arrival counts and the barrier phase.
-/

namespace LeanNative.GPU.Tile

/-! ## 1. Targets and shapes -/

/-- The hardware target whose tensor tile primitive is being modelled. -/
inductive GPUTarget where
  | hopper
  | cdna3
  deriving Repr, DecidableEq, Inhabited, BEq

def GPUTarget.archName : GPUTarget → String
  | .hopper => "sm_90"
  | .cdna3 => "gfx942"

def GPUTarget.primitiveName : GPUTarget → String
  | .hopper => "wgmma.mma_async.sync.aligned.m64n16k16.s32.s8.s8"
  | .cdna3 => "v_mfma_i32_16x16x16_i8"

/-- Warp/wave size in lanes: Hopper issues wgmma from a 128-lane warpgroup, CDNA3 mfma from a
    64-lane wavefront. -/
def GPUTarget.lanes : GPUTarget → Nat
  | .hopper => 128
  | .cdna3 => 64

/-- A tensor-core tile shape: `m x n` accumulator tile with `k` reduction depth per instruction,
    and the number of lanes that jointly issue the instruction. -/
structure TileShape where
  m : Nat
  n : Nat
  k : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Hopper `sm_90` `wgmma` tile: `64 x 16 x 16` per `N = 16` step (warpgroup = 128 lanes). -/
def hopperShape : TileShape := { m := 64, n := 16, k := 16 }

/-- CDNA3 `gfx942` `mfma` tile: `16 x 16 x 16` (wavefront = 64 lanes). -/
def cdna3Shape : TileShape := { m := 16, n := 16, k := 16 }

def GPUTarget.defaultShape : GPUTarget → TileShape
  | .hopper => hopperShape
  | .cdna3 => cdna3Shape

/-- The reduction depth of the tile is fixed at 16 for both targets (`k16`). -/
theorem hopperShape_k : hopperShape.k = 16 := rfl

theorem cdna3Shape_k : cdna3Shape.k = 16 := rfl

theorem hopperShape_mn : hopperShape.m * hopperShape.n = 1024 := rfl

theorem cdna3Shape_mn : cdna3Shape.m * cdna3Shape.n = 256 := rfl

/-! ## 2. Exact-integer tile matrices -/

/-- A tile of integer elements: `m` rows by `n` columns. -/
abbrev Tile (m n : Nat) := Fin m → Fin n → Int

/-- A rectangular integer matrix: `rows` by `cols`. The rows and columns are indexed by `Nat`
    with explicit bounds checks in the evaluator; the mathematical `Tile` is the bounded view used
    by the proofs. -/
structure IntMat where
  rows : Nat
  cols : Nat
  get : Nat → Nat → Int

/-- The index bounds of a matrix. -/
def IntMat.inBounds (M : IntMat) (i j : Nat) : Prop := i < M.rows ∧ j < M.cols

/-- A zero-size matrix. -/
def IntMat.zero : IntMat := { rows := 0, cols := 0, get := fun _ _ => 0 }

instance : Inhabited IntMat := ⟨IntMat.zero⟩

/-- A constant-free lookup for the mathematical view: the `(i, j)` cell when in bounds, `0`
    otherwise. -/
def IntMat.at (M : IntMat) (i j : Nat) : Int :=
  if i < M.rows ∧ j < M.cols then M.get i j else 0

/-- The bounded `Tile m n` view of a matrix whose shape is `(m, n)`. -/
def IntMat.tile (M : IntMat) (m n : Nat) (h : M.rows = m ∧ M.cols = n) : Tile m n :=
  fun i j => M.at (i.cast h.1.symm).val (j.cast h.2.symm).val

/-- Tile operand shapes are consistent with `(m, n, k)`. -/
def TileOperands.matches (a b c : IntMat) (m n k : Nat) : Prop :=
  a.rows = m ∧ a.cols = k ∧ b.rows = k ∧ b.cols = n ∧ c.rows = m ∧ c.cols = n

/-! ## 3. Tile descriptors (what the lowered PTX / LLVM IR must carry) -/

/-- A target-level descriptor for the tile instruction: the PTX/LLVM opcode text and the lane
    count that must be active for the instruction to be issued. -/
structure TileDescriptor where
  target : GPUTarget
  arch : String
  mnemonic : String
  m : Nat
  n : Nat
  k : Nat
  lanes : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

/-- The target's canonical tile descriptor (`hopperDescriptor : 64 x 16 x 16`, 128 lanes;
    `cdna3Descriptor : 16 x 16 x 16`, 64 lanes). -/
def hopperDescriptor : TileDescriptor :=
  { target := .hopper, arch := "sm_90", mnemonic := "wgmma.mma_async.sync.aligned.m64n16k16.s32.s8.s8"
  , m := 64, n := 16, k := 16, lanes := 128 }

def cdna3Descriptor : TileDescriptor :=
  { target := .cdna3, arch := "gfx942", mnemonic := "v_mfma_i32_16x16x16_i8"
  , m := 16, n := 16, k := 16, lanes := 64 }

def GPUTarget.descriptorOf : GPUTarget → TileDescriptor
  | .hopper => hopperDescriptor
  | .cdna3 => cdna3Descriptor

/-- A descriptor is consistent with a tile shape when its `m`, `n`, `k` and lane count agree. -/
def TileDescriptor.matches (d : TileDescriptor) (s : TileShape) : Bool :=
  d.m == s.m && d.n == s.n && d.k == s.k && d.lanes == d.target.lanes

theorem hopperDescriptor_matches : hopperDescriptor.matches hopperShape = true := by
  decide

theorem cdna3Descriptor_matches : cdna3Descriptor.matches cdna3Shape = true := by
  decide

theorem hopperDescriptor_lanes : hopperDescriptor.lanes = 128 := rfl

theorem cdna3Descriptor_lanes : cdna3Descriptor.lanes = 64 := rfl

/-! ## 4. Global memory, TMA (`cp.async.bulk.tensor`) and shared tile memory -/

/-- Global memory: a total integer-valued map from a linear address to a word. -/
abbrev GlobalMem := Nat → Int

/-- Shared memory: a total integer-valued map from a linear address to a word. -/
abbrev SharedMem := Nat → Int

/-- Row-major linear address of `(i, j)` in a matrix with `cols` columns. -/
def linearAddr (cols i j : Nat) : Nat := i * cols + j

/-- A TMA tensor descriptor: the source base address, the matrix dimensions and the column
    stride, i.e. the hardware descriptor `cp.async.bulk.tensor` reads. -/
structure TmaDesc where
  globalBase : Nat
  rows : Nat
  cols : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `cp.async.bulk.tensor.global.shared` instruction operands: destination shared base address,
    TMA descriptor, and tile offset `(rowOff, colOff)` in the global matrix. -/
structure CpAsyncBulkTensor where
  sharedBase : Nat
  desc : TmaDesc
  rowOff : Nat
  colOff : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The global address read for tile element `(i, j)` by a TMA copy. -/
def tmaGlobalAddr (cp : CpAsyncBulkTensor) (i j : Nat) : Nat :=
  cp.desc.globalBase + linearAddr cp.desc.cols (cp.rowOff + i) (cp.colOff + j)

/-- `cp.async.bulk.tensor.global.shared` executes: it copies the `m x n` integer tile at
    `(rowOff, colOff)` from global memory into the shared-memory window at `sharedBase`, leaving
    every other shared address unchanged. -/
def cpAsyncBulkTensorGlobalToShared (cp : CpAsyncBulkTensor) (m n : Nat)
    (gmem : GlobalMem) (smem : SharedMem) : SharedMem :=
  fun addr =>
    if addr < cp.sharedBase then smem addr
    else if addr < cp.sharedBase + m * n then
      let k := addr - cp.sharedBase
      let i := k / n
      let j := k % n
      gmem (tmaGlobalAddr cp i j)
    else smem addr

/-- **The TMA copy moves the `m x n` tile elementwise**: the shared word at
    `sharedBase + i * n + j` equals the global word at the tile's global address. -/
theorem tmaCopyTile_eq_elementwise (cp : CpAsyncBulkTensor) (m n : Nat) (hn : 0 < n)
    (gmem : GlobalMem) (smem : SharedMem) (i : Nat) (j : Nat) (hi : i < m) (hj : j < n) :
    cpAsyncBulkTensorGlobalToShared cp m n gmem smem (cp.sharedBase + i * n + j) =
      gmem (tmaGlobalAddr cp i j) := by
  unfold cpAsyncBulkTensorGlobalToShared
  have hlt : cp.sharedBase + i * n + j < cp.sharedBase + m * n := by
    have h2 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h2
    omega
  have hge : ¬ (cp.sharedBase + i * n + j < cp.sharedBase) := by omega
  rw [ite_eq_right (by simp [hge]), ite_eq_left (by simp [hlt])]
  have hsub : cp.sharedBase + i * n + j - cp.sharedBase = i * n + j := by omega
  have hdiv : (i * n + j) / n = i := by
    rw [Nat.mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * n + j) % n = j := by
    rw [Nat.mul_comm i n, Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt hj
  simp only [hsub, hdiv, hmod]

/-- The TMA copy leaves shared words below the destination window untouched. -/
theorem tmaCopyTile_below (cp : CpAsyncBulkTensor) (m n : Nat) (gmem : GlobalMem)
    (smem : SharedMem) (addr : Nat) (h : addr < cp.sharedBase) :
    cpAsyncBulkTensorGlobalToShared cp m n gmem smem addr = smem addr := by
  unfold cpAsyncBulkTensorGlobalToShared
  rw [ite_eq_left (by simp [h])]

/-- The TMA copy leaves shared words at or above the destination window untouched. -/
theorem tmaCopyTile_above (cp : CpAsyncBulkTensor) (m n : Nat) (gmem : GlobalMem)
    (smem : SharedMem) (addr : Nat) (h : cp.sharedBase + m * n ≤ addr) :
    cpAsyncBulkTensorGlobalToShared cp m n gmem smem addr = smem addr := by
  unfold cpAsyncBulkTensorGlobalToShared
  have h1 : ¬ (addr < cp.sharedBase) := by omega
  have h2 : ¬ (addr < cp.sharedBase + m * n) := by omega
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]

/-! ## 5. `mbarrier` - init / arrive / try_wait with exact phase tracking -/

/-- An `mbarrier` state: the expected arrival count, the number of arrivals in the current
    phase, and the phase parity bit. `mbarrier.try_wait.parity` succeeds once the current phase
    has received its expected arrival count (the phase completes). -/
structure MBarrier where
  expected : Nat
  arrived : Nat
  phase : Bool
  deriving Repr, DecidableEq, Inhabited, BEq

/-- `mbarrier.init.shared.b64 [addr], count`: the barrier expects `count` arrivals in phase `0`. -/
def mbarrierInit (count : Nat) : MBarrier :=
  { expected := count, arrived := 0, phase := false }

/-- `mbarrier.arrive.shared.b64`: one arrival in the current phase. The barrier completes when
    `arrived` reaches `expected`; further arrivals do not change the barrier until the phase is
    retired by `mbarrierTryWait`. -/
def mbarrierArrive (b : MBarrier) : MBarrier :=
  { b with arrived := b.arrived + 1 }

/-- `mbarrier.try_wait.parity`: a `try_wait` reports success only when the named parity names
    the completed phase. On success the barrier retires the phase (phase toggled, arrival count
    reset); otherwise it reports `false` and returns no barrier. -/
def mbarrierTryWait (b : MBarrier) (parity : Bool) : Option MBarrier × Bool :=
  if b.arrived ≥ b.expected then
    if b.phase == parity then
      (some { expected := b.expected, arrived := 0, phase := !b.phase }, true)
    else (none, false)
  else (none, false)

/-- Readiness is observed by waiting on the current parity. -/
def MBarrier.phaseReady (b : MBarrier) : Prop := (mbarrierTryWait b b.phase).2 = true

/-- A waiter correlates a shared-memory load with the buffer's barrier phase: the load is
    permitted only after `mbarrierTryWait` has succeeded for the phase in which TMA arrived.
    Reading a shared tile that has not been released by the barrier is a race and returns
    `.raceError`. -/
inductive TileOutcome (α : Type) where
  | ok        : α → TileOutcome α
  | raceError : String → TileOutcome α
  deriving Repr, DecidableEq, Inhabited

theorem mbarrierInit_arrived (count : Nat) : (mbarrierInit count).arrived = 0 := rfl

theorem mbarrierInit_expected (count : Nat) : (mbarrierInit count).expected = count := rfl

/-- After `count` arrivals from `mbarrierInit count`, the barrier phase is ready. -/
theorem mbarrier_arrive_count_ready (count : Nat) :
    ((List.range count).foldl (fun b _ => mbarrierArrive b) (mbarrierInit count)).arrived ≥ count := by
  have h : ∀ (k : Nat), ((List.range k).foldl (fun b _ => mbarrierArrive b) (mbarrierInit count)).arrived = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((List.range k).foldl (fun b _ => mbarrierArrive b) (mbarrierInit count)).arrived + 1 = k + 1
      rw [ih]
  rw [h count]
  exact Nat.le_refl _

/-- The barrier is ready exactly after its expected number of arrivals. -/
theorem mbarrier_phase_ready_iff (b : MBarrier) :
    MBarrier.phaseReady b ↔ b.arrived ≥ b.expected := by
  unfold MBarrier.phaseReady mbarrierTryWait
  split <;> simp_all

/-- A `mbarrier.try_wait.parity` that has not reached the expected arrival count never reports
    success. -/
theorem mbarrierTryWait_not_ready (b : MBarrier) (p : Bool) (h : ¬ b.arrived ≥ b.expected) :
    (mbarrierTryWait b p).2 = false := by
  unfold mbarrierTryWait
  rw [ite_eq_right (by simp [h])]

/-- A completed `mbarrier.try_wait` retires the phase: the returned barrier has arrival count
    `0`, the toggled phase, and its `ready` bit is `true`. -/
theorem mbarrierTryWait_success (b : MBarrier) (p : Bool) (h : b.arrived ≥ b.expected)
    (hp : b.phase = p) :
    (mbarrierTryWait b p).2 = true ∧ ∃ b', (mbarrierTryWait b p).1 = some b' ∧ b'.arrived = 0 := by
  unfold mbarrierTryWait
  rw [ite_eq_left (by simp [h]), hp]
  simp

/-- The shared-tile consumer: it reads the tile at `sharedBase + i * n + j` from shared memory
    only when the barrier's phase is ready (`mbarrierTryWait` returns `true`), returning
    `.raceError` otherwise. -/
def readSharedTileAfterBarrier (b : MBarrier) (parity : Bool) (smem : SharedMem)
    (sharedBase i n j : Nat) : TileOutcome Int :=
  if (mbarrierTryWait b parity).2 then
    .ok (smem (sharedBase + i * n + j))
  else
    .raceError "shared tile read before mbarrier phase completion"

/-- **The barrier phase prevents a read before the expected arrivals.** If the barrier has fewer
    arrivals than `expected` (equivalently the phase is not ready), the consumer cannot read the
    shared tile: it returns `.raceError`. -/
theorem mbarrier_phase_prevents_read_before_arrive (b : MBarrier) (parity : Bool)
    (smem : SharedMem) (sharedBase i n j : Nat)
    (h : ¬ b.arrived ≥ b.expected) :
    readSharedTileAfterBarrier b parity smem sharedBase i n j =
      .raceError "shared tile read before mbarrier phase completion" := by
  have hwait : (mbarrierTryWait b parity).2 = false :=
    mbarrierTryWait_not_ready b parity h
  unfold readSharedTileAfterBarrier
  rw [hwait]
  simp

/-- **The barrier phase prevents a read before arrive**: a barrier with at least one expected
    arrival has not received any arrival at init, so a `try_wait` on parity `false` never succeeds
    and the read is refused. -/
theorem mbarrierInit_read_refused (count : Nat) (smem : SharedMem) (sharedBase i n j : Nat) :
    readSharedTileAfterBarrier (mbarrierInit (count + 1)) false smem sharedBase i n j =
      .raceError "shared tile read before mbarrier phase completion" := by
  apply mbarrier_phase_prevents_read_before_arrive
  show ¬ (mbarrierInit (count + 1)).arrived ≥ (mbarrierInit (count + 1)).expected
  rw [mbarrierInit_arrived, mbarrierInit_expected]
  exact Nat.not_succ_le_zero count

/-- After the expected arrivals and a successful wait, the consumer reads the shared tile. -/
theorem mbarrier_after_wait_read_ok (b : MBarrier) (parity : Bool) (smem : SharedMem)
    (sharedBase i n j : Nat) (h : b.arrived ≥ b.expected) (hp : b.phase = parity) :
    readSharedTileAfterBarrier b parity smem sharedBase i n j =
      .ok (smem (sharedBase + i * n + j)) := by
  have hs := mbarrierTryWait_success b parity h hp
  unfold readSharedTileAfterBarrier
  rw [hs.1]
  simp

/-! ## 6. Tile GEMM reference and the two target evaluators -/

/-- The reference tile multiply-accumulate: `C[i, j] + Σ_{t < K} A[i, t] * B[t, j]`, exact
    integer arithmetic. -/
def tileGemmRef (A B C : Nat → Nat → Int) (K i j : Nat) : Int :=
  C i j + (List.range K).foldl (fun acc k => acc + A i k * B k j) 0

/-- The `s8` input operand: the `Int`-valued element of a matrix at an in-bounds index, `0`
    out of bounds. -/
def mget (M : IntMat) (i j : Nat) : Int := M.at i j

/-- The tile output coordinate is in the `m × n` output grid; an out-of-grid cell is `0`. -/
def inTile (m n i j : Nat) : Bool := decide (i < m ∧ j < n)

/-- The Hopper `wgmma.mma_async.sync.aligned.m64nNk16.s32.s8.s8` tile multiply-accumulate:
    a `K`-step reduction over exact integer `s8` inputs accumulating into an integer tile,
    defined on the `m × n` output grid (cells outside the grid are `0`). -/
def evalWgmma (K m n : Nat) (a b c : IntMat) (i : Nat) (j : Nat) : Int :=
  if inTile m n i j then tileGemmRef (mget a) (mget b) (mget c) K i j else 0

/-- The CDNA3 `v_mfma_i32_16x16x16_i8` tile multiply-accumulate: the identical exact-integer
    reduction over `s8` inputs accumulating into an integer tile on the `m × n` output grid. -/
def evalMfma (K m n : Nat) (a b c : IntMat) (i : Nat) (j : Nat) : Int :=
  if inTile m n i j then tileGemmRef (mget a) (mget b) (mget c) K i j else 0

/-- The Hopper `wgmma` and CDNA3 `mfma` issue the same exact-integer tile GEMM on the `m × n`
    output grid: for every `K`, operand matrices and in-grid output coordinate, the two
    targets compute the same value. -/
theorem wgmma_eq_tileGemm (K m n : Nat) (a b c : IntMat) (i j : Nat)
    (hi : i < m) (hj : j < n) :
    evalWgmma K m n a b c i j = tileGemmRef (mget a) (mget b) (mget c) K i j := by
  unfold evalWgmma inTile
  simp [hi, hj]

theorem mfma_eq_tileGemm (K m n : Nat) (a b c : IntMat) (i j : Nat)
    (hi : i < m) (hj : j < n) :
    evalMfma K m n a b c i j = tileGemmRef (mget a) (mget b) (mget c) K i j := by
  unfold evalMfma inTile
  simp [hi, hj]

/-- **Cross-target agreement**: Hopper `wgmma` (`64 × 16`) and CDNA3 `mfma` (`16 × 16`) compute
    the same integer tile multiply-accumulate on their shared `16 × 16` output grid for every
    `K`, operands and in-grid output coordinate. -/
theorem wgmma_agrees_with_cdna3_mfma (K : Nat) (a b c : IntMat) (i j : Nat)
    (hi : i < cdna3Shape.m) (hj : j < cdna3Shape.n) :
    evalWgmma K hopperShape.m hopperShape.n a b c i j =
      evalMfma K cdna3Shape.m cdna3Shape.n a b c i j := by
  have hiH : i < hopperShape.m := by simp only [cdna3Shape, hopperShape] at hi ⊢; omega
  have hjH : j < hopperShape.n := by simp only [cdna3Shape, hopperShape] at hj ⊢; omega
  rw [wgmma_eq_tileGemm K hopperShape.m hopperShape.n a b c i j hiH hjH,
    mfma_eq_tileGemm K cdna3Shape.m cdna3Shape.n a b c i j hi hj]

/-- Unrolling the reference reduction by one step adds one more `A[i, K] * B[K, j]` term. -/
theorem tileGemmRef_succ (A B C : Nat → Nat → Int) (K i j : Nat) :
    tileGemmRef A B C (K + 1) i j =
      tileGemmRef A B C K i j + A i K * B K j := by
  unfold tileGemmRef
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  omega

/-- The tile GEMM is exact and linear in its accumulator: adding a constant `d` to every cell
    of `C` shifts every output cell by `d`. -/
theorem tileGemmRef_shift (A B C : Nat → Nat → Int) (K i j : Nat) (d : Int) :
    tileGemmRef A B (fun r c => C r c + d) K i j = tileGemmRef A B C K i j + d := by
  unfold tileGemmRef
  simp only [Int.add_comm, Int.add_assoc]

/-- The empty reduction leaves the accumulator unchanged. -/
theorem tileGemmRef_zero (A B C : Nat → Nat → Int) (i j : Nat) :
    tileGemmRef A B C 0 i j = C i j := by
  unfold tileGemmRef
  simp

/-- A concrete exact-integer witness: `2 x 2 x 2` matrices `A = [[1, 2], [3, 4]]`,
    `B = [[5, 6], [7, 8]]`, `C = 0` give `A * B = [[19, 22], [43, 50]]` on both targets. -/
def witnessA : IntMat := { rows := 2, cols := 2, get := fun i j =>
  if i == 0 then (if j == 0 then 1 else 2) else (if j == 0 then 3 else 4) }

def witnessB : IntMat := { rows := 2, cols := 2, get := fun i j =>
  if i == 0 then (if j == 0 then 5 else 6) else (if j == 0 then 7 else 8) }

def witnessC : IntMat := { rows := 2, cols := 2, get := fun _ _ => 0 }

theorem wgmma_witness_00 : evalWgmma 2 2 2 witnessA witnessB witnessC 0 0 = 19 := by decide

theorem wgmma_witness_01 : evalWgmma 2 2 2 witnessA witnessB witnessC 0 1 = 22 := by decide

theorem wgmma_witness_10 : evalWgmma 2 2 2 witnessA witnessB witnessC 1 0 = 43 := by decide

theorem wgmma_witness_11 : evalWgmma 2 2 2 witnessA witnessB witnessC 1 1 = 50 := by decide

theorem mfma_witness_11 : evalMfma 2 2 2 witnessA witnessB witnessC 1 1 = 50 := by decide

/-- The cross-target agreement also holds on the witnesses: `wgmma` and `mfma` both give `50` on
    the `(1, 1)` output cell. -/
theorem witness_crossTarget_11_value :
    evalWgmma 2 2 2 witnessA witnessB witnessC 1 1 = 50 ∧
    evalMfma 2 2 2 witnessA witnessB witnessC 1 1 = 50 := by
  constructor
  · decide
  · decide

/-! ## 7. Negative mutant: reading the shared tile before `mbarrierTryWait` succeeds -/

/-- Mutant: the consumer reads the shared tile *immediately after the TMA copy* and *before*
    `mbarrierTryWait` has reported the phase complete. It returns the shared word regardless of
    the barrier state. -/
def readSharedTileBeforeWaitMutant (smem : SharedMem) (sharedBase i n j : Nat) : TileOutcome Int :=
  .ok (smem (sharedBase + i * n + j))

/-- On an unmet barrier, the mutant returns the shared word while the correct consumer returns
    `.raceError`: the two are extensionally different. -/
theorem readSharedTileBeforeWaitMutant_disagrees (count : Nat) (smem : SharedMem)
    (sharedBase i n j : Nat) :
    readSharedTileBeforeWaitMutant smem sharedBase i n j ≠
      readSharedTileAfterBarrier (mbarrierInit (count + 1)) false smem sharedBase i n j := by
  rw [mbarrierInit_read_refused]
  intro h
  cases h

/-- Mutant refutation: a consumer that reads the shared tile before the barrier phase completes
    is refuted against the phase discipline. The conclusion is `.raceError` for the correct
    consumer and a shared read for the mutant, hence the mutant cannot be admitted. -/
theorem readSharedTileBeforeWaitMutant_refuted (count : Nat) (smem : SharedMem)
    (sharedBase i n j : Nat) :
    readSharedTileAfterBarrier (mbarrierInit (count + 1)) false smem sharedBase i n j =
        .raceError "shared tile read before mbarrier phase completion" ∧
    readSharedTileBeforeWaitMutant smem sharedBase i n j ≠
      readSharedTileAfterBarrier (mbarrierInit (count + 1)) false smem sharedBase i n j := by
  exact ⟨mbarrierInit_read_refused count smem sharedBase i n j,
    readSharedTileBeforeWaitMutant_disagrees count smem sharedBase i n j⟩

inductive TileEvent where
  | mbarrierTryWaitParity | wgmma | commitGroup | waitGroup

/-- A single arrived TMA phase, with a single outstanding matrix operation. -/
def checkTileOrder (released issued committed : Bool) : List TileEvent → TileOutcome Unit
  | [] => if issued || committed then .raceError "unfinished group" else .ok ()
  | .mbarrierTryWaitParity :: rest =>
    let ready := (mbarrierTryWait (mbarrierArrive (mbarrierInit 1)) false).2
    checkTileOrder ready issued committed rest
  | .wgmma :: rest =>
    if released then checkTileOrder released true committed rest
    else .raceError "wgmma before parity wait"
  | .commitGroup :: rest =>
    if issued then checkTileOrder released false true rest else .raceError "no issue"
  | .waitGroup :: rest =>
    if committed then checkTileOrder released issued false rest else .raceError "no commit"

def wgmmaBeforeWaitMutant : List TileEvent :=
  [.wgmma, .mbarrierTryWaitParity, .commitGroup, .waitGroup]

theorem wgmmaBeforeWaitMutant_refuted :
    checkTileOrder false false false [.mbarrierTryWaitParity, .wgmma, .commitGroup, .waitGroup] = .ok () ∧
    checkTileOrder false false false wgmmaBeforeWaitMutant = .raceError "wgmma before parity wait" := by
  decide

/-- A `wgmma` that issues before the shared tile has been filled (before the TMA copy
    has landed) reads the zero shared memory, while the TMA-copied tile carries the global
    values: the two differ on a non-zero global word. -/
theorem staleTile_disagrees (cp : CpAsyncBulkTensor) (m n : Nat) (hn : 0 < n)
    (gmem : GlobalMem) (smem : SharedMem) (i : Nat) (j : Nat) (hi : i < m) (hj : j < n)
    (hglobal : gmem (tmaGlobalAddr cp i j) ≠ smem (cp.sharedBase + i * n + j)) :
    cpAsyncBulkTensorGlobalToShared cp m n gmem smem (cp.sharedBase + i * n + j) ≠
      smem (cp.sharedBase + i * n + j) := by
  rw [tmaCopyTile_eq_elementwise cp m n hn gmem smem i j hi hj]
  exact hglobal

/-- Mutant 2, evaluated on the concrete `2 x 2` witness: a `wgmma` issued before the TMA copy
    lands reads shared memory `0` while the copied tile reads global `19`. -/
theorem wgmmaBeforeWaitMutant_witness :
    cpAsyncBulkTensorGlobalToShared
        { sharedBase := 100, desc := { globalBase := 0, rows := 2, cols := 2 }, rowOff := 0, colOff := 0 }
        2 2
        (fun a => if a == 0 then 19 else if a == 1 then 22 else if a == 2 then 43 else 50)
        (fun _ => 0) 100 ≠
      (fun _ => (0 : Int)) 100 := by
  decide

/-- The `mbarrier` phase discipline on the concrete witness: with `expected = 2`, one arrival is
    not enough (`try_wait` is `false`), and the second arrival completes the phase. -/
theorem mbarrier_two_arrivals_phase :
    (mbarrierTryWait (mbarrierArrive (mbarrierInit 2)) false).2 = false ∧
    (mbarrierTryWait (mbarrierArrive (mbarrierArrive (mbarrierInit 2))) false).2 = true := by
  decide

end LeanNative.GPU.Tile
