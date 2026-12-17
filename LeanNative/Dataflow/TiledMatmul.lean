import LeanNative.Dataflow.Progressive

namespace LeanNative.Dataflow
abbrev Matrix := Nat → Nat → UInt64

def matmulAt (K : Nat) (A B : Matrix) (i j : Nat) :=
  ((List.range K).map fun k => A i k * B k j).foldl (· + ·) 0

def matmulRef (M N K : Nat) (A B : Matrix) :=
  (List.range M).map fun i => (List.range N).map (matmulAt K A B i)

def tiledAt (tiles K : Nat) (A B : Matrix) (i j : Nat) :=
  chunkedUserMapReduce ⟨⟨ReduceOp.u64Add.eval⟩, 0, addLaw⟩ K 0 (fun k => A i k * B k j) tiles

/-- Compute each rectangular tile before stitching its rows to the next tile. -/
def tileStrip (rows : List Nat) (cols : List (Nat × Nat)) (cell : Matrix) :=
  let blocks := cols.map fun b => rows.map fun i => (rangeChunk b).map (cell i)
  blocks.foldr (List.zipWith (· ++ ·)) (rows.map fun _ => [])

def matmulTiled (tileK M N K : Nat) (A B : Matrix) :=
  (chunkBounds M tileK).flatMap fun b =>
    tileStrip (rangeChunk b) (chunkBounds N tileK) (tiledAt tileK K A B)

def droppedKTile (tiles K : Nat) (A B : Matrix) (i j : Nat) :=
  ((chunkBounds K tiles).dropLast.flatMap rangeChunk).foldl (fun s k => s + A i k * B k j) 0

end LeanNative.Dataflow
