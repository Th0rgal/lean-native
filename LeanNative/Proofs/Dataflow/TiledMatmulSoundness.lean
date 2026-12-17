import LeanNative.Dataflow.TiledMatmul
import LeanNative.Proofs.Dataflow.ProgressiveSoundness

namespace LeanNative.Dataflow

private theorem stitch (rows : List Nat) (f g : Nat → List UInt64) :
    List.zipWith (· ++ ·) (rows.map f) (rows.map g) = rows.map (fun i => f i ++ g i) := by
  induction rows <;> simp_all

theorem tileStripSound (rows : List Nat) (cols : List (Nat × Nat)) (cell : Matrix) :
    tileStrip rows cols cell = rows.map fun i => (cols.flatMap rangeChunk).map (cell i) := by
  induction cols with
  | nil => simp [tileStrip]
  | cons b bs ih =>
    unfold tileStrip at *
    simp only [List.map_cons, List.foldr_cons, ih, stitch, List.flatMap_cons, List.map_append]

theorem matmulTiled_eq_ref (tiles M N K : Nat) (A B : Matrix) (ht : 1 ≤ tiles) :
    matmulTiled tiles M N K A B = matmulRef M N K A B := by
  have cell : tiledAt tiles K A B = matmulAt K A B := by
    funext i j
    rw [tiledAt, chunkedUserSound _ _ _ _ _ ht]
    rfl
  rw [matmulTiled, cell, matmulRef, ← chunkCoverage M tiles ht]
  simp only [tileStripSound, chunkCoverage N tiles ht, List.flatMap_def, List.map_flatten,
    List.map_map, Function.comp_def]

theorem droppedKTile_refuted : droppedKTile 2 3 (fun _ _ => 1) (fun _ _ => 1) 0 0 ≠
    matmulAt 3 (fun _ _ => 1) (fun _ _ => 1) 0 0 := by decide

end LeanNative.Dataflow
