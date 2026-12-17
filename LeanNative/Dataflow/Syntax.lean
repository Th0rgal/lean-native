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
  | .u64Xor => (· ^^^ ·)
  | .u64Band => (· &&& ·)
  | .u64Bor => (· ||| ·)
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
