import LeanNative.Proofs.Dataflow.ExtractProofs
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

open Extract

variable {ext : Reducers}

/-- All successful public pipeline extractions execute by a single Nat.fold.
The input range and both mapped inputs exist only on the specification side. -/
theorem extract_pipeline_sound (hext : ext.Sound) {e xs rhs z : Lean.Expr} {env : Env} {n : UInt64}
    {df : DataflowPlan}
    (shape : view e = .pipeline xs rhs z)
    (h : LeanNative.Dataflow.extract e n ext = some df) (v : ValRel env n) :
    ∃ x, runFused df = some x ∧ evalRecognizedExpr e env = some (.scalar x) ∧
      evalPlan df = .scalar x := by
  have source := extractExpr_sound hext h v
  simp only [LeanNative.Dataflow.extract, extractExpr?, recognize?, shape, recognizeBody,
    bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, ⟨p, hp, op, _, seed, hz, rfl⟩, _, hd, rfl⟩ := h
  simp [Extract.extract, hz] at hd
  subst_vars
  rw [source]
  cases p with
  | range =>
    unfold recognizeProducer at hp
    split at hp <;> simp [bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
  | map | zipWith =>
    simp [runFused, evalPlan, fusedMapReduce, ResultRel, fold_range]

end LeanNative.Dataflow
