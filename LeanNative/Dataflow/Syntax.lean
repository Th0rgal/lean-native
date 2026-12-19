import Init.Data.Nat.Bitwise.Basic
import Init.Data.UInt.Bitwise

namespace LeanNative.Dataflow.ConstructiveBitwise

/- Lean 4.37 implements Nat.bitwise via well-founded recursion using Classical.choice.
The reducer model needs a constructive definition. Both nonzero operands shrink by
division, so n + 1 structural steps suffice. The csimp theorems below retain the original
UInt64 intrinsics in generated code and prove agreement for every input. -/
def go (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, n, m =>
    if n = 0 then
      if f false true then m else 0
    else if m = 0 then
      if f true false then n else 0
    else
      let r := go f fuel (n / 2) (m / 2)
      if f (n % 2 = 1) (m % 2 = 1) then r + r + 1 else r + r

def bitwise (f : Bool → Bool → Bool) (n m : Nat) : Nat := go f (n + 1) n m

theorem go_eq (f : Bool → Bool → Bool) (fuel n m : Nat) (hn : n < fuel) :
    go f fuel n m = Nat.bitwise f n m := by
  induction fuel generalizing n m with
  | zero => exact False.elim (Nat.not_lt_zero n hn)
  | succ fuel ih =>
    rw [go, Nat.bitwise]
    by_cases h : n = 0
    · simp [h]
    · have hlt : n / 2 < fuel :=
        Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma h) (Nat.le_of_lt_succ hn)
      rw [ih _ _ hlt]

theorem bitwise_eq (f : Bool → Bool → Bool) (n m : Nat) :
    bitwise f n m = Nat.bitwise f n m :=
  go_eq f (n + 1) n m (Nat.lt_succ_self _)

def wXor (a b : UInt64) := UInt64.ofNat (bitwise bne a.toNat b.toNat)
def wAnd (a b : UInt64) := UInt64.ofNat (bitwise and a.toNat b.toNat)
def wOr (a b : UInt64) := UInt64.ofNat (bitwise or a.toNat b.toNat)

theorem wXor_eq (a b : UInt64) : wXor a b = a ^^^ b := by
  unfold wXor
  rw [bitwise_eq]
  change UInt64.ofNat (a.toNat ^^^ b.toNat) = _
  rw [← UInt64.toNat_xor]
  simp

theorem wAnd_eq (a b : UInt64) : wAnd a b = a &&& b := by
  unfold wAnd
  rw [bitwise_eq]
  change UInt64.ofNat (a.toNat &&& b.toNat) = _
  rw [← UInt64.toNat_and]
  simp

theorem wOr_eq (a b : UInt64) : wOr a b = a ||| b := by
  unfold wOr
  rw [bitwise_eq]
  change UInt64.ofNat (a.toNat ||| b.toNat) = _
  rw [← UInt64.toNat_or]
  simp

@[csimp] theorem wXor_impl : wXor = UInt64.xor := funext fun a => funext (wXor_eq a)
@[csimp] theorem wAnd_impl : wAnd = UInt64.land := funext fun a => funext (wAnd_eq a)
@[csimp] theorem wOr_impl : wOr = UInt64.lor := funext fun a => funext (wOr_eq a)
end LeanNative.Dataflow.ConstructiveBitwise

namespace LeanNative.Dataflow

structure CustomOp (α : Type) where
  apply : α → α → α

inductive ScalarFn1 where
  | index
  | square
  | squarePlus (c : UInt64)
  deriving Repr, DecidableEq

def ScalarFn1.eval (f : ScalarFn1) (i : UInt64) : UInt64 :=
  match f with
  | .index => i
  | .square => i * i
  | .squarePlus c => i * i + c

inductive ReduceOp where
  | u64Add | u64Mul | u64Xor | u64Band | u64Bor | u64Sub
  | custom (op : CustomOp UInt64)

def ReduceOp.eval : ReduceOp → UInt64 → UInt64 → UInt64
  | .u64Add => (· + ·)
  | .u64Mul => (· * ·)
  | .u64Xor => ConstructiveBitwise.wXor
  | .u64Band => ConstructiveBitwise.wAnd
  | .u64Bor => ConstructiveBitwise.wOr
  | .u64Sub => (· - ·)
  | .custom op => op.apply

/-- Bounds are representable by construction, including the exclusive endpoint. -/
inductive DataflowPlan where
  | rangeMap (n : UInt64) (f : ScalarFn1)
  | rangeReduce (n init : UInt64) (op : ReduceOp)
  | fusedMapReduce (n init : UInt64) (mapFn : ScalarFn1) (reduceOp : ReduceOp)
  | zipMapReduce (n init : UInt64) (left right : ScalarFn1) (zip op : ReduceOp)
  | prefixScan (n init : UInt64) (op : ReduceOp)
  | taskPair (left right : DataflowPlan)
  | seqLoopFallback (n init : UInt64) (step : UInt64 → UInt64 → UInt64)

end LeanNative.Dataflow
