import LeanNative.Dataflow.Extract

namespace LeanNative.Dataflow
open Extract

inductive Stream where
  | mapMap (n z : UInt64) (f g : ScalarFn1) (op : ReduceOp)
  | zipMap (n z : UInt64) (l r : ScalarFn1) (zip : ReduceOp) (g : ScalarFn1) (op : ReduceOp)

def evalStream : Stream → UInt64
  | .mapMap n z f g op => (((words n).map f.eval).map g.eval).foldl op.eval z
  | .zipMap n z l r zip g op =>
    ((List.zipWith zip.eval ((words n).map l.eval) ((words n).map r.eval)).map g.eval).foldl op.eval z

/-- ScalarFn1 is not closed under composition. Push the second map into
the consumer, or into the zip callback to retain the reducer's evidence. -/
def streamFuse : Stream → DataflowPlan
  | .mapMap n z f g op => .fusedMapReduce n z f (.custom ⟨fun a x => op.eval a (g.eval x)⟩)
  | .zipMap n z l r zip g op =>
    .zipMapReduce n z l r (.custom ⟨fun x y => g.eval (zip.eval x y)⟩) op

/-- The semantics are a fold over a range. Compilation uses the equivalent
single-pass implementation below. This keeps the semantic dependency cone
independent of the arithmetic tactics used to discharge bounds in Nat.fold. -/
def foldWords (n : Nat) (f : UInt64 → Nat → UInt64) (z : UInt64) : UInt64 :=
  (List.range n).foldl f z

private def foldWordsImpl (n : Nat) (f : UInt64 → Nat → UInt64) (z : UInt64) : UInt64 :=
  n.fold (fun i _ a => f a i) z

@[csimp] private theorem foldWords_impl : foldWords = foldWordsImpl := by
  funext n f z
  unfold foldWords foldWordsImpl
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]

set_option backward.match.sparseCases false in
/-- Execute fused plans without materializing even the range. -/
def runFused : DataflowPlan → Option UInt64
  | .fusedMapReduce n z f op =>
    some (foldWords n.toNat (fun a i => op.eval a (f.eval (UInt64.ofNat i))) z)
  | .zipMapReduce n z l r zip op =>
    some (foldWords n.toNat (fun a i =>
      let x := UInt64.ofNat i
      op.eval a (zip.eval (l.eval x) (r.eval x))) z)
  | _ => none

end LeanNative.Dataflow
