import LeanNative.Dataflow.Partition

namespace LeanNative.Dataflow
variable {α : Type}

def mappedChunks (n w : Nat) (f : Nat → α) :=
  (chunkBounds n w).map fun b => (rangeChunk b).map f

def evalUserMapReduce (m : UserMonoid α) (n : Nat) (init : α) (f : Nat → α) :=
  ((List.range n).map f).foldl m.apply init

def totals (m : UserMonoid α) (xs : List (List α)) :=
  xs.map fun x => x.foldl m.apply m.idElem

def chunkedUserMapReduce (m : UserMonoid α) (n : Nat) (init : α) (f : Nat → α) (w : Nat) :=
  m.apply init ((totals m (mappedChunks n w f)).foldl m.apply m.idElem)

/-- Halve contiguous runs, preserving left-to-right composition. -/
def balanced (m : UserMonoid α) : Nat → List α → α
  | 0, xs => xs.foldl m.apply m.idElem
  | d+1, xs =>
    if xs.length ≤ 1 then xs.foldl m.apply m.idElem else
    let mid := xs.length / 2
    m.apply (balanced m d (xs.take mid)) (balanced m d (xs.drop mid))

def treeUserMapReduce (m : UserMonoid α) (n : Nat) (init : α) (f : Nat → α) (w : Nat) :=
  m.apply init (balanced m w (totals m (mappedChunks n w f)))

structure AffineU64 where
  a : UInt64
  b : UInt64
  deriving DecidableEq, Repr

def AffineU64.comp (x y : AffineU64) : AffineU64 := ⟨x.a * y.a, x.a * y.b + x.b⟩

theorem affineMonoidLaw : MonoidLaw AffineU64.comp ⟨1, 0⟩ := by
  constructor
  · intro x y z
    simp [AffineU64.comp, UInt64.mul_assoc, UInt64.mul_add, UInt64.add_assoc]
  · constructor <;> intro x <;> simp [AffineU64.comp]

def affineUserMonoid : UserMonoid AffineU64 := ⟨⟨AffineU64.comp⟩, ⟨1,0⟩, affineMonoidLaw⟩

def affineInput (i : Nat) : AffineU64 := ⟨2 * UInt64.ofNat i + 1, 1⟩

def reversedMutant (m : UserMonoid α) (n : Nat) (init : α) (f : Nat → α) (w : Nat) :=
  m.apply init ((totals m (mappedChunks n w f)).reverse.foldl m.apply m.idElem)

def twoPhaseScan (m : UserMonoid α) (xs : List (List α)) (z : α) :=
  let carries := (totals m xs).scanl m.apply z
  z :: (List.zipWith (fun x c => (x.scanl m.apply c).tail) xs carries).flatten

end LeanNative.Dataflow
