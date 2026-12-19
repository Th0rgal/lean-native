import LeanNative.Proofs.Dataflow.SourceEval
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

/-! Core primitive recognition against ExprDenote. The core extractor carries its own
application spine and canonical-instance matcher so that it never imports `Semantics`; these
theorems are the only link between the two. -/

theorem spine_eq : ∀ e acc, spine e acc = unfoldApps e acc
  | .app f a, acc => spine_eq f (a :: acc)
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const .., _ | .lam .., _
  | .forallE .., _ | .letE .., _ | .lit _, _ | .mdata .., _ | .proj .., _ => rfl

def WordBin.kind : WordBin → HBinKind
  | .u64Add => .u64Add
  | .u64Sub => .u64Sub
  | .u64Xor => .u64Xor

theorem canonicalBin_sound {name : Lean.Name} {us : List Lean.Level} {args : List Lean.Expr}
    {k : WordBin} {x y : Lean.Expr} (h : canonicalBin name us args = some (k, x, y)) :
    matchCanonicalHBin name us args = some (k.kind, x, y) := by
  unfold canonicalBin at h
  split at h <;> cases h <;> rfl

theorem binary_sound {e x y : Lean.Expr} {k : WordBin} (h : binary? e = some (k, x, y)) :
    sourceBin e = some (k.kind, x, y) := by
  unfold binary? at h
  unfold sourceBin
  rw [← spine_eq]
  split at h <;> try contradiction
  rename_i heq
  rw [heq]
  exact canonicalBin_sound h

theorem mul_eq : sourceMul = mulArgs? := by
  funext e
  unfold sourceMul mulArgs?
  rw [spine_eq]
  split <;> split <;> simp_all

theorem mul_bin {e : Lean.Expr} {p : Lean.Expr × Lean.Expr} (h : mulArgs? e = some p) :
    sourceBin e = none := by
  unfold mulArgs? at h
  unfold sourceBin
  rw [← spine_eq]
  split at h <;> try contradiction
  rename_i heq
  rw [heq]
  rfl

-- Keep the source interpreter independent of the recognizer. These
-- equations must be re-established if either primitive decoder changes.
private theorem index_eq : sourceIndex = isIndex := rfl
private theorem strip_eq : ∀ t, sourceStrip t = stripMeta t := by
    intro t
    induction t using stripMeta.induct with
    | case1 _ _ ih => exact ih
    | case2 => rw [sourceStrip, stripMeta] <;> assumption
private theorem word_eq : sourceWord = isWord := by
  funext e
  simp only [sourceWord, isWord, strip_eq]
  split <;> split <;> simp_all

private theorem evalMul_eq (e : Lean.Expr) :
    evalMul e = if isSquare e then some (fun i => i * i) else none := by
  unfold evalMul isSquare
  rw [mul_eq, index_eq]
  split <;> rename_i h <;> simp [h]

private theorem term_sound {e : Lean.Expr} {f : ScalarFn1} {env : Env} {n : UInt64}
    (h : recognizeTerm e = some f) (v : ValRel env n) : evalTerm e env = some f.eval := by
  unfold recognizeTerm at h
  unfold evalTerm
  rw [index_eq, evalMul_eq]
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
  simp [binary_sound hb, WordBin.kind, evalMul_eq, ‹isSquare x = true›, literal_sound hk v]
  rfl

private theorem step_sound {e t : Lean.Expr} {op : ReduceOp}
    (h : recognizeStep e = some (op, t)) : evalStep e = some (op.eval, t) := by
  unfold recognizeStep at h
  unfold evalStep
  split at h <;> try contradiction
  all_goals rename_i hb; cases h; rw [binary_sound hb]; rfl

private theorem range_sound {xs : Lean.Expr} (h : isRange xs = true) (env : Env) :
    evalRange xs env = (do return List.range (← env (.bvar 0)).toNat) := by
  unfold isRange at h
  split at h <;> first | contradiction | rfl

/-- The core callback meaning agrees with the ExprDenote-backed source interpreter `scalar`. -/
theorem callback_sound : ∀ (fuel : Nat) (e : Lean.Expr) (f : UInt64 → UInt64 → UInt64),
    callback fuel e = some f → scalar fuel e = some f
  | 0, _, _, h => nomatch h
  | fuel+1, e, f, h => by
    by_cases h1 : e = .bvar 1
    · subst h1; simpa [callback, scalar] using h
    by_cases h0 : e = .bvar 0
    · subst h0; simpa [callback, scalar] using h
    rw [callback] at h <;> try first | exact h1 | exact h0
    rw [scalar] <;> try first | exact h1 | exact h0
    split at h
    · rename_i k x y hb
      rw [binary_sound hb]
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨l, hl, r, hr, h⟩ := h
      simp only [bind, Option.bind_eq_some_iff]
      refine ⟨l, callback_sound fuel x l hl, r, callback_sound fuel y r hr, ?_⟩
      cases k <;> first | exact h | (simp only [ConstructiveBitwise.wXor_impl] at h; exact h)
    · rename_i hb
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨x, y⟩, hm, l, hl, r, hr, h⟩ := h
      rw [mul_bin hm]
      simp only [bind, Option.bind_eq_some_iff]
      exact ⟨(x, y), by rw [mul_eq]; exact hm, l, callback_sound fuel x l hl, r,
        callback_sound fuel y r hr, h⟩

/-- Every public reducer extension is sound: `Reducers` carries its `Certified` proof. -/
theorem Reducers.sound (ext : Reducers) : ext.Sound :=
  fun e m h => callback_sound 8 e m.apply (ext.certified e m h)

variable {ext : Reducers}

private theorem reducer_sound (hext : ext.Sound) {e : Lean.Expr} {op : ReduceOp}
    (h : reducer ext e = some op) : scalar 8 e = some op.eval := by
  unfold reducer at h
  split at h
  · cases h
    exact hext _ _ ‹_›
  have hb : ∀ i, e ≠ .bvar i := by
    intro i he
    subst e
    contradiction
  rw [scalar]
  all_goals try exact hb _
  split at h <;> try contradiction
  all_goals try split at h
  all_goals try contradiction
  all_goals cases h
  all_goals first
    | simp [binary_sound ‹binary? e = _›, scalar, WordBin.kind, ReduceOp.eval, ConstructiveBitwise.wXor_impl] <;> rfl
    | simp [mul_bin ‹mulArgs? e = _›, scalar, mul_eq, *, ReduceOp.eval]

private theorem map_sound {e : Lean.Expr} {f : ScalarFn1} {env : Env} {n : UInt64}
    (h : recognizeMap e = some f) (v : ValRel env n) :
    evalMap e env = some ((words n).map f.eval) := by
  have bound : env (.bvar 0) = some n := v _
  unfold recognizeMap at h
  unfold evalMap
  rw [← spine_eq]
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ok
  have hr := range_sound (Bool.and_eq_true_iff.mp ok).2 env
  simp [*, term_sound h v, words, Function.comp_def]

private theorem producer_sound (hext : ext.Sound) {e : Lean.Expr} {p : Producer} {env : Env} {n : UInt64}
    (h : recognizeProducer ext e = some p) (v : ValRel env n) :
    evalProducer e env = some (p.values (words n)) := by
  unfold recognizeProducer at h
  unfold evalProducer
  rw [← spine_eq]
  split at h
  · simp only [bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨l, hl, r, hr, op, ho, rfl⟩ := h
    simp [*, reducer_sound hext ho, map_sound hl v, map_sound hr v, Producer.values]
  · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := map_sound hf v
    unfold recognizeMap at hf
    split at hf <;> try contradiction
    simp [*, Producer.values]

private theorem body_sound (hext : ext.Sound) {b : Body} {k : Kernel} {env : Env} {n : UInt64}
    (h : recognizeBody ext b = some k) (v : ValRel env n) : evalBody b env = SourceEval k env := by
  have bound : env (.bvar 0) = some n := v _
  induction b generalizing k with
  | invalid => contradiction
  | pipeline xs rhs z =>
    simp only [recognizeBody, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨p, hp, op, ho, seed, hz, rfl⟩ := h
    simp [evalBody, evalPipeline, producer_sound hext hp v, reducer_sound hext ho, SourceEval,
      bound, literal_sound hz v]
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
    simp [evalBody, step_sound hs, evalTerm, index_eq, ‹isIndex t = true›, SourceEval, words, bound,
      literal_sound hz v]
  | pair l r il ir =>
    simp only [recognizeBody, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [evalBody, SourceEval, il ha, ir hb]

private theorem list_sound (hext : ext.Sound) {e : Lean.Expr} {k : Kernel} {env : Env} {n : UInt64}
    (h : recognizeBody ext (viewList e) = some k) (v : ValRel env n) :
    evalList e env = SourceEval k env := by
  have bound : env (.bvar 0) = some n := v _
  refine Eq.trans ?_ (body_sound hext h v)
  unfold viewList at *
  unfold evalList
  rw [← spine_eq]
  rw [word_eq]
  split at h <;> try contradiction
  · split at h <;> try contradiction
    rename_i ok
    have hr := range_sound (Bool.and_eq_true_iff.mp ok).2 env
    simp [*, evalBody]
  · split at h
    · split at h <;> try contradiction
      rename_i ok
      simp [*, ok.1, evalBody]
    split at h <;> try contradiction
    rename_i ok
    have hr := range_sound (Bool.and_eq_true_iff.mp ok).2 env
    split at h <;> try contradiction
    all_goals simp [*, evalBody]

private theorem raw_sound (hext : ext.Sound) {e : Lean.Expr} {k : Kernel} {env : Env} {n : UInt64}
    (h : recognizeBody ext (viewBody e) = some k) (v : ValRel env n) :
    evalRaw env e = SourceEval k env := by
  induction e using viewBody.induct generalizing k with
  | case1 _ _ ih => exact ih h
  | case2 _ _ l r il ir =>
    rw [viewBody] at h
    simp only [recognizeBody, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [evalRaw, SourceEval, il ha, ir hb]
  | case3 e h₁ h₂ =>
    rw [viewBody] at h
    rw [evalRaw]
    exact list_sound hext h v
    all_goals assumption

theorem recognize_sound (hext : ext.Sound) {e : Lean.Expr} {k : Kernel} {env : Env} {n : UInt64}
    (h : recognize? e ext = some k) (v : ValRel env n) : evalRecognizedExpr e env = SourceEval k env :=
  by
    unfold recognize? view at h
    unfold evalRecognizedExpr
    rw [strip_eq]
    split at h <;> try contradiction
    rename_i heq
    rw [heq]
    exact raw_sound hext h v

/-- Soundness against the `Expr` interpreter `evalRecognizedExpr`. The statement against actual
Lean denotation is `Source.extract_denote_sound` in `SourceBridge`, and `#dataflow_bridge`
instantiates it for elaborated definitions. -/
theorem extractExpr_sound (hext : ext.Sound) {e : Lean.Expr} {n : UInt64} {env : Env} {df : DataflowPlan}
    (h : LeanNative.Dataflow.extract e n ext = some df) (v : ValRel env n) :
    evalRecognizedExpr e env = ResultRel (evalPlan df) := by
  unfold LeanNative.Dataflow.extract at h
  simp only [extractExpr?, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨code, hc, df, hd, rfl⟩ := h
  exact (recognize_sound hext hc v).trans (extract_sound hd v)

/-- The public boundary needs no separate soundness premise: any `Reducers` value is certified. -/
theorem extractExpr_certified_sound (ext : Reducers) {e : Lean.Expr} {n : UInt64} {env : Env}
    {df : DataflowPlan} (h : LeanNative.Dataflow.extract e n ext = some df) (v : ValRel env n) :
    evalRecognizedExpr e env = ResultRel (evalPlan df) :=
  extractExpr_sound ext.sound h v

end LeanNative.Dataflow.Extract

namespace LeanNative.Dataflow.Sequential
open IR.LNIR0

theorem reify_unchanged (original : Code) (candidate : Option DataflowPlan) :
    reify original candidate = original := rfl

end LeanNative.Dataflow.Sequential
