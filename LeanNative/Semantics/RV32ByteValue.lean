import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanNative.RV32ByteStream

open RV32Leaf RV32Memory

inductive Value where
  | literal (word : UInt32)
  | byte (address : UInt32)
  | binary (op : Op) (lhs rhs : Value)
  | shift (left : Bool) (src : Value) (amount : Fin 32)
  deriving DecidableEq, Repr

def eval (data : Bytes) : Value → UInt32
  | .literal word => word
  | .byte loc => (data loc).toUInt32
  | .binary op lhs rhs => op.eval (eval data lhs) (eval data rhs)
  | .shift left src amount =>
    if left then eval data src <<< UInt32.ofNat amount.val
    else eval data src >>> UInt32.ofNat amount.val

def combine (op : Op) : Value → Value → Value
  | .literal first, .literal second => .literal (op.eval first second)
  | lhs, rhs => .binary op lhs rhs

theorem eval_combine (data : Bytes) (op : Op) (lhs rhs : Value) :
    eval data (combine op lhs rhs) = op.eval (eval data lhs) (eval data rhs) := by
  unfold combine; split <;> rfl

end LeanNative.RV32ByteStream
