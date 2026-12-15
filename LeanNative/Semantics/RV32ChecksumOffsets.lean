set_option autoImplicit false

namespace LeanNative.RV32Checksum

def evalOffsets (read : Nat → UInt32) (indices : List Nat) :=
  (indices.map read).foldl (· ^^^ ·) 0

theorem eval_append (read : Nat → UInt32) (left right : List Nat) :
    evalOffsets read (left ++ right) = evalOffsets read left ^^^ evalOffsets read right := by
  unfold evalOffsets
  rw [List.map_append, List.foldl_append,
    ← List.foldl_assoc (op := fun first second : UInt32 => first ^^^ second), UInt32.xor_zero]

private def insertOffset (index : Nat) : List Nat → List Nat
  | [] => [index]
  | head :: rest =>
    if index ≤ head then index :: head :: rest else head :: insertOffset index rest

private theorem insert_perm (index : Nat) (indices : List Nat) :
    (insertOffset index indices).Perm (index :: indices) := by
  induction indices with
  | nil => exact List.Perm.refl _
  | cons head rest ih =>
    rw [insertOffset]
    split
    · exact List.Perm.refl _
    · exact (ih.cons head).trans (.swap _ _ _)

def matchesOffsets (indices expected : List Nat) : Bool :=
  decide (indices.foldr insertOffset [] = expected)

theorem matches_correct (read : Nat → UInt32) {indices expected : List Nat}
    (checked : matchesOffsets indices expected = true) :
    evalOffsets read indices = evalOffsets read expected := by
  have sorted : indices.foldr insertOffset [] = expected := of_decide_eq_true checked
  have perm : indices.Perm expected := by
    rw [← sorted]
    clear sorted checked
    induction indices with
    | nil => exact List.Perm.nil
    | cons head rest ih => exact (ih.cons head).trans (insert_perm head _).symm
  unfold evalOffsets
  apply (perm.map read).foldl_eq'
  intro first _ second _ acc
  rw [UInt32.xor_assoc, UInt32.xor_assoc, UInt32.xor_comm first second]

def covers (indices : List Nat) (count : Nat) : Bool := matchesOffsets indices (List.range count)

theorem covers_correct (read : Nat → UInt32) {indices : List Nat} {count : Nat}
    (checked : covers indices count = true) :
    evalOffsets read indices = evalOffsets read (List.range count) := matches_correct read checked

end LeanNative.RV32Checksum
