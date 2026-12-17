import LeanNative.Dataflow.Syntax

namespace LeanNative.Dataflow

inductive Result where
  | scalar (x : UInt64)
  | vector (xs : List UInt64)
  | pair (left right : Result)

def fusedMapReduce (n init : UInt64) (f : ScalarFn1) (op : ReduceOp) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => op.eval a (f.eval (UInt64.ofNat i))) init

def evalPlan : DataflowPlan → Result
  | .rangeMap n f => .vector ((List.range n.toNat).map (f.eval ∘ UInt64.ofNat))
  | .rangeReduce n z op => .scalar (fusedMapReduce n z .index op)
  | .fusedMapReduce n z f op => .scalar (fusedMapReduce n z f op)
  | .zipMapReduce n z l r zip op =>
    .scalar ((List.range n.toNat).foldl (fun a i =>
      let x := UInt64.ofNat i
      op.eval a (zip.eval (l.eval x) (r.eval x))) z)
  | .prefixScan n z op => .vector (((List.range n.toNat).map UInt64.ofNat).scanl op.eval z)
  | .taskPair l r => .pair (evalPlan l) (evalPlan r)
  | .seqLoopFallback n z step => .scalar ((List.range n.toNat).foldl
      (fun a i => step a (UInt64.ofNat i)) z)

end LeanNative.Dataflow
