import LeanNative.Dataflow.StreamFuse
import LeanNative.Semantics.DataflowEval

namespace LeanNative.Dataflow

theorem streamFuse_sound (s : Stream) : Result.scalar (evalStream s) = evalPlan (streamFuse s) := by
  cases s <;> simp [evalStream, streamFuse, evalPlan, fusedMapReduce, Extract.words,
    List.zipWith_map, List.zipWith_self, List.foldl_map, Function.comp_def, ReduceOp.eval]

private theorem fold_range (n : Nat) (z : UInt64) (f : UInt64 → Nat → UInt64) :
    n.fold (fun i _ a => f a i) z = (List.range n).foldl f z := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]

theorem runFused_sound (s : Stream) : runFused (streamFuse s) = some (evalStream s) := by
  cases s <;> simp [evalStream, streamFuse, runFused, Extract.words, fold_range,
    List.zipWith_map, List.zipWith_self, List.foldl_map, Function.comp_def, ReduceOp.eval]

end LeanNative.Dataflow
