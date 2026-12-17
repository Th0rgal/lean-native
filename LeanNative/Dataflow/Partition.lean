import LeanNative.Dataflow.Algebra

namespace LeanNative.Dataflow

def rangeChunk (b : Nat × Nat) := List.range' b.1 (b.2 - b.1)

private def splitAtWidths (q r start : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | w + 1 =>
    let stop := start + (q + min r 1)
    (start, stop) :: splitAtWidths q (r - 1) stop w

def chunkBounds (n workers : Nat) := splitAtWidths (n / workers) (n % workers) 0 workers

private theorem splitCoverage (q r s w : Nat) (h : r ≤ w) :
    (splitAtWidths q r s w).flatMap rangeChunk = List.range' s (r + w * q) := by
  induction w generalizing r s with
  | zero => simp [splitAtWidths, show r = 0 by omega]
  | succ w ih =>
    simp only [splitAtWidths, List.flatMap_cons, rangeChunk, Nat.add_sub_cancel_left,
      ih (r - 1) _ (by omega)]
    have join := List.range'_append (s := s) (step := 1) (m := q + min r 1) (n := r - 1 + w * q)
    rw [Nat.one_mul] at join
    rw [join, Nat.succ_mul]
    congr 1 <;> omega

theorem chunkCoverage (n w : Nat) (hw : 1 ≤ w) :
    (chunkBounds n w).flatMap rangeChunk = List.range n := by
  rw [chunkBounds, splitCoverage _ _ _ _ (Nat.le_of_lt (Nat.mod_lt n hw)), Nat.mod_add_div, List.range_eq_range']

variable {α : Type} {op : α → α → α} {e : α}

theorem foldSeed (law : MonoidLaw op e) (xs : List α) (z : α) :
    xs.foldl op z = op z (xs.foldl op e) := by
  induction xs generalizing z with
  | nil => exact (law.identity.2 _).symm
  | cons a xs ih =>
    simp only [List.foldl_cons, law.identity.1 a]
    rw [ih (op z a), law.assoc, ← ih a]

theorem foldHom (law : MonoidLaw op e) :
    HomomorphismLaw (fun xs : List α => xs.foldl op e) (· ++ ·) op := by
  intro xs ys
  dsimp only
  rw [List.foldl_append, ← foldSeed law ys]

theorem chunkFold (law : MonoidLaw op e) (xs : List (List α)) :
    (xs.map (fun chunk => chunk.foldl op e)).foldl op e = xs.flatten.foldl op e := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, law.identity.1, List.flatten_cons]
    rw [foldSeed law _ (x.foldl op e), ih, ← foldHom law x xs.flatten]

end LeanNative.Dataflow
