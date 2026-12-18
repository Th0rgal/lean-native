import LeanNative.Dataflow.Progressive
import LeanNative.Proofs.Dataflow.ExtractProofs
import LeanNative.Proofs.Dataflow.StreamFuseProofs

namespace LeanNative.Dataflow
variable {α : Type}

theorem mappedCoverage (n w : Nat) (f : Nat → α) (hw : 1 ≤ w) :
    (mappedChunks n w f).flatten = (List.range n).map f := by
  rw [← chunkCoverage n w hw]
  simp [mappedChunks, List.flatMap_def, List.map_flatten, Function.comp_def]

theorem chunkedUserSound (m : UserMonoid α) (n : Nat) (init : α) (f : Nat → α)
    (w : Nat) (hw : 1 ≤ w) : chunkedUserMapReduce m n init f w = evalUserMapReduce m n init f := by
  rw [chunkedUserMapReduce, totals, chunkFold m.law, ← foldSeed m.law, mappedCoverage n w f hw]
  rfl

theorem balancedSound (m : UserMonoid α) (d : Nat) (xs : List α) :
    balanced m d xs = xs.foldl m.apply m.idElem := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [balanced]
    split
    · rfl
    · dsimp only
      rw [ih, ih, ← foldHom m.law]
      simp

theorem treeUserSound (m : UserMonoid α) (n : Nat) (init : α) (f : Nat → α)
    (w : Nat) (hw : 1 ≤ w) : treeUserMapReduce m n init f w = evalUserMapReduce m n init f := by
  rw [treeUserMapReduce, balancedSound]
  exact chunkedUserSound m n init f w hw

theorem affineNonComm : ∃ x y, AffineU64.comp x y ≠ AffineU64.comp y x :=
  ⟨affineInput 0, affineInput 1, by decide⟩

theorem affineReversedMutant_refuted :
    reversedMutant affineUserMonoid 2 ⟨1,0⟩ affineInput 2 ≠
      evalUserMapReduce affineUserMonoid 2 ⟨1,0⟩ affineInput := by decide

private theorem scanJoin (op : α → α → α) (xs ys : List α) (z : α) :
    (xs ++ ys).scanl op z = z :: ((xs.scanl op z).tail ++ (ys.scanl op (xs.foldl op z)).tail) := by
  induction xs generalizing z with
  | nil => cases ys <;> simp [List.scanl_cons]
  | cons x xs ih =>
    simp only [List.cons_append, List.scanl_cons, List.foldl_cons, List.tail_cons, ih]
    cases xs <;> simp [List.scanl_cons]

theorem twoPhaseSound (m : UserMonoid α) (xs : List (List α)) (z : α) :
    twoPhaseScan m xs z = xs.flatten.scanl m.apply z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons, scanJoin, foldSeed m.law x z, ← ih]
    simp [twoPhaseScan, totals, List.scanl_cons]

end LeanNative.Dataflow
