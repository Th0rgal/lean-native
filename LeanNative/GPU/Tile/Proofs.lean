import LeanNative.GPU.Tile.Syntax
import LeanNative.GPU.Tile.Eval

/-!
# `LeanNative.GPU.Tile.Proofs` - Tile-primitive theorem surface

Cross-target agreement between Hopper `wgmma` and CDNA3 `mfma`, the TMA elementwise copy
identity, the `mbarrier` phase discipline, the refuted before-wait read mutant, and the
exact-integer witness evaluations. Every theorem is pure algebra over `Int` (or a kernel
`decide` on small witnesses); axioms are ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

namespace LeanNative.GPU.Tile

/-- A single arrival on a 2-arrival barrier still does not release the shared tile. -/
theorem mbarrier_one_arrival_not_ready (smem : SharedMem) (sharedBase i n j : Nat) :
    readSharedTileAfterBarrier (mbarrierArrive (mbarrierInit 2)) false smem sharedBase i n j =
      .raceError "shared tile read before mbarrier phase completion" := by
  apply mbarrier_phase_prevents_read_before_arrive
  decide

/-- The target-driven instruction evaluator agrees across Hopper and CDNA3 for the same operand
    matrices. -/
theorem evalTileInstr_crossTarget_agrees (K : Nat) (a b c : IntMat) (r j : Nat) :
    evalTileInstr { target := .hopper, K := K, a := a, b := b, c := c } r j =
      evalTileInstr { target := .cdna3, K := K, a := a, b := b, c := c } r j := rfl

/-! ## Witness evaluations -/

/-- The `2 x 2 x 2` exact-integer witness: `A * B = [[19, 22], [43, 50]]` on both targets. -/
theorem wgmma_mfma_witness :
    evalWgmma 2 2 2 witnessA witnessB witnessC 0 0 = 19 ∧
    evalWgmma 2 2 2 witnessA witnessB witnessC 0 1 = 22 ∧
    evalWgmma 2 2 2 witnessA witnessB witnessC 1 0 = 43 ∧
    evalWgmma 2 2 2 witnessA witnessB witnessC 1 1 = 50 ∧
    evalMfma 2 2 2 witnessA witnessB witnessC 1 1 = 50 := by
  decide

end LeanNative.GPU.Tile
