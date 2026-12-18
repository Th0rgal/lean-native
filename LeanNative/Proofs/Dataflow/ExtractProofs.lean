import LeanNative.Dataflow.Extract
import LeanNative.Semantics.DataflowEval
import LeanNative.Semantics.ExprDenote

namespace LeanNative.Dataflow.Extract
open Semantics.ExprDenote

/-- Interpret the source binder and all seed expressions in ExprDenote. -/
def exprEnv (n : UInt64) : Env := fun e => do
  let .u64 v ← evalKernelExpr [] 8 [.u64 n] e | none
  return v

def ValRel (env : Env) (dfEnv : UInt64) := ∀ e, env e = exprEnv dfEnv e

def ResultRel : Result → Option Value
  | .scalar x => some (.scalar x)
  | .vector xs => some (.vector xs)
  | .pair l r => do return .pair (← ResultRel l) (← ResultRel r)

private theorem literal_sound {e : Lean.Expr} {z n : UInt64} {env : Env}
    (h : literal? e = some z) (v : ValRel env n) : env e = some z := by
  rw [v]
  unfold literal? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i eq
  cases eq.1
  cases h
  simp [exprEnv, evalKernelExpr_app, unfoldApps]

theorem extract_sound {code : Kernel} {df : UInt64 → DataflowPlan} {env : Env} {dfEnv : UInt64}
    (h : extract code = some df) (v : ValRel env dfEnv) :
    SourceEval code env = ResultRel (evalPlan (df dfEnv)) := by
  have bound : env (.bvar 0) = some dfEnv := v _
  induction code generalizing df with
  | unsupported => contradiction
  | map f =>
    cases h
    simp [SourceEval, bound, words, evalPlan, ResultRel, List.map_map]
  | foldl xs seed op =>
    simp only [extract, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨z, hz, rfl⟩ := h
    cases xs <;> simp [SourceEval, bound, literal_sound hz v, Producer.values, words,
      evalPlan, ResultRel, fusedMapReduce, List.zipWith_map, List.zipWith_self,
      List.foldl_map, Function.comp_def, ScalarFn1.eval]
  | scanl seed op =>
    simp only [extract, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨z, hz, rfl⟩ := h
    simp [SourceEval, bound, literal_sound hz v, words, evalPlan, ResultRel]
  | pair l r il ir =>
    simp only [extract, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [SourceEval, il ha, ir hb, evalPlan, ResultRel]

private theorem evalMul_eq (e : Lean.Expr) :
    evalMul e = if isSquare e then some (fun i => i * i) else none := by
  unfold evalMul isSquare
  split <;> rfl

private theorem term_sound {e : Lean.Expr} {f : ScalarFn1} {env : Env} {n : UInt64}
    (h : recognizeTerm e = some f) (v : ValRel env n) : evalTerm e env = some f.eval := by
  unfold recognizeTerm at h
  unfold evalTerm
  rw [evalMul_eq]
  split at h
  · cases h; rw [ite_eq_left ‹_›]; rfl
  rw [ite_eq_right ‹_›]
  split at h
  · cases h; rw [ite_eq_left ‹_›]; rfl
  rw [ite_eq_right ‹_›]
  split at h <;> try contradiction
  rename_i x c hb
  split at h <;> try contradiction
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [evalMul_eq, ‹isSquare x = true›, literal_sound hk v]
  rfl

private theorem step_sound {e t : Lean.Expr} {op : ReduceOp}
    (h : recognizeStep e = some (op, t)) : evalStep e = some (op.eval, t) := by
  unfold recognizeStep at h
  unfold evalStep
  split at h <;> try contradiction
  all_goals cases h; rfl

private theorem body_sound {b : Body} {k : Kernel} {env : Env} {n : UInt64}
    (h : recognizeBody b = some k) (v : ValRel env n) : evalBody b env = SourceEval k env := by
  have bound : env (.bvar 0) = some n := v _
  induction b generalizing k with
  | invalid => contradiction
  | map t =>
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [evalBody, term_sound hf v, SourceEval, words, bound, Function.comp_def]
  | foldl rhs z =>
    simp only [recognizeBody, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨op,t⟩, hs, f, hf, seed, hz, rfl⟩ := h
    cases f <;> simp [evalBody, step_sound hs, term_sound hf v, SourceEval, words, bound,
      literal_sound hz v, producer, Producer.values, List.foldl_map, Function.comp_def, ScalarFn1.eval]
  | scanl rhs z =>
    simp only [recognizeBody, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨op,t⟩, hs, seed, hz, h⟩ := h
    split at h <;> try contradiction
    cases h
    simp [evalBody, step_sound hs, evalTerm, ‹isIndex t = true›, SourceEval, words, bound,
      literal_sound hz v]
  | pair l r il ir =>
    simp only [recognizeBody, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [evalBody, SourceEval, il ha, ir hb]

theorem recognize_sound {e : Lean.Expr} {k : Kernel} {env : Env} {n : UInt64}
    (h : recognize? e = some k) (v : ValRel env n) : evalRecognizedExpr e env = SourceEval k env :=
  body_sound h v

theorem extractExpr_sound {e : Lean.Expr} {n : UInt64} {env : Env} {df : DataflowPlan}
    (h : LeanNative.Dataflow.extract e n = some df) (v : ValRel env n) :
    evalRecognizedExpr e env = ResultRel (evalPlan df) := by
  unfold LeanNative.Dataflow.extract at h
  simp only [extractExpr?, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨code, hc, df, hd, rfl⟩ := h
  exact (recognize_sound hc v).trans (extract_sound hd v)

end LeanNative.Dataflow.Extract

namespace LeanNative.Dataflow.Sequential
open IR.LNIR0

private def jumps (j i : Nat) : Code → Bool
  | .alloc _ _ _ _ k | .call _ _ _ _ k | .letLit _ _ _ k => jumps j i k
  | .jmp dest (x :: _) => dest == j && x == i
  | _ => false

/-- Decode only ascending jp loops. Check entry index, bound, guard, step
argument, unit increment and back edge before recording visits in order. -/
def visits : Code → Option (List (String × Nat))
  | .ret _ => some []
  | .alloc _ _ _ _ k | .letOp _ _ .copy _ k => visits k
  | .letLit hi _ (.word .i64 n) (.letLit lo _ (.word .i64 zero)
    (.letLit inc _ (.word .i64 one) (.letLit _ _ _ (.letLit _ _ _
    (.jp j (param :: _) (.guard (.wordUlt .i64 x y)
      (.call _ _ fn [_, i] (.letOp next _ (.add .i64) [a,c] tail)) done) start))))) => do
    guard (zero == 0 && one == 1 && x == param.id && y == hi && i == x && a == x && c == inc &&
      jumps j lo start && jumps j next tail)
    return (List.range n.toNat).map (fn, ·) ++ (← visits done)
  | _ => none

def expected : DataflowPlan → Nat → List (String × Nat)
  | .taskPair l r, b => expected l (2*b+16) ++ expected r (2*b+32)
  | .rangeMap n _, b | .rangeReduce n .., b | .fusedMapReduce n .., b
  | .zipMapReduce n .., b | .prefixScan n .., b | .seqLoopFallback n .., b =>
    (List.range n.toNat).map (s!"df_step_{b}", ·)

private theorem loop_order (t : Loop) (b : Nat) (k : Code) :
    visits (loop t b k) =
      (visits k).map ((List.range t.n.toNat).map (s!"df_step_{b}", ·) ++ ·) := by
  cases t with
  | mk n z f v s =>
    cases v <;> cases s <;> cases h : visits k <;>
      simp [loop, visits, jumps, push, guard, h]

private theorem emit_order (p : DataflowPlan) (b : Nat) (k : Code) :
    visits (emit p b k) = (visits k).map (expected p b ++ ·) := by
  induction p generalizing b k with
  | taskPair l r il ir =>
    simp [emit, il, ir, visits, expected, Function.comp_def, List.append_assoc]
  | _ => simp [emit, expected, leaf, loop_order]

theorem reify_order (p : DataflowPlan) : visits (reify p) = some (expected p 0) := by
  simp [reify, emit_order, visits]

end LeanNative.Dataflow.Sequential
