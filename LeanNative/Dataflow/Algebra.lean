import LeanNative.Dataflow.Syntax

namespace LeanNative.Dataflow

variable {α β : Type}

def IsAssociative (op : α → α → α) := ∀ a b c, op (op a b) c = op a (op b c)
def HasIdentity (op : α → α → α) (e : α) := (∀ a, op e a = a) ∧ (∀ a, op a e = a)

structure MonoidLaw (op : α → α → α) (idElem : α) : Prop where
  assoc : IsAssociative op
  identity : HasIdentity op idElem

structure UserMonoid (α : Type) extends CustomOp α where
  idElem : α
  law : MonoidLaw apply idElem

def HomomorphismLaw (f : α → β) (op : α → α → α) (combine : β → β → β) :=
  ∀ x y, f (op x y) = combine (f x) (f y)

theorem addLaw : MonoidLaw ReduceOp.u64Add.eval 0 :=
  ⟨UInt64.add_assoc, fun a => by simp [ReduceOp.eval], fun a => by simp [ReduceOp.eval]⟩
theorem mulLaw : MonoidLaw ReduceOp.u64Mul.eval 1 :=
  ⟨UInt64.mul_assoc, fun a => by simp [ReduceOp.eval], fun a => by simp [ReduceOp.eval]⟩
theorem xorLaw : MonoidLaw ReduceOp.u64Xor.eval 0 := by
  rw [show ReduceOp.u64Xor.eval = ConstructiveBitwise.wXor from rfl, ConstructiveBitwise.wXor_impl]
  exact ⟨UInt64.xor_assoc, fun _ => UInt64.zero_xor, fun _ => UInt64.xor_zero⟩
theorem bandLaw : MonoidLaw ReduceOp.u64Band.eval 0xffffffffffffffff := by
  rw [show ReduceOp.u64Band.eval = ConstructiveBitwise.wAnd from rfl, ConstructiveBitwise.wAnd_impl]
  exact ⟨UInt64.and_assoc, fun _ => UInt64.neg_one_and, fun _ => UInt64.and_neg_one⟩
theorem borLaw : MonoidLaw ReduceOp.u64Bor.eval 0 := by
  rw [show ReduceOp.u64Bor.eval = ConstructiveBitwise.wOr from rfl, ConstructiveBitwise.wOr_impl]
  exact ⟨UInt64.or_assoc, fun _ => UInt64.zero_or, fun _ => UInt64.or_zero⟩
theorem subNonAssoc : ∃ a b c : UInt64, (a - b) - c ≠ a - (b - c) :=
  ⟨0, 0, 1, by decide⟩

/-- A successful lookup carries its kernel evidence, never a caller-supplied flag. -/
def ReduceOp.evidence (op : ReduceOp) : Option {e // MonoidLaw op.eval e} :=
  match op with
  | .u64Add => some ⟨0, addLaw⟩
  | .u64Mul => some ⟨1, mulLaw⟩
  | .u64Xor => some ⟨0, xorLaw⟩
  | .u64Band => some ⟨_, bandLaw⟩
  | .u64Bor => some ⟨0, borLaw⟩
  | .u64Sub | .custom _ => none

end LeanNative.Dataflow
