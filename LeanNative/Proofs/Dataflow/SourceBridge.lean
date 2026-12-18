import LeanNative.Proofs.Dataflow.SourceDenote
import LeanNative.Proofs.Dataflow.ExtractProofs

/-! The admitted fragment against actual Lean denotation.

`extractExpr_sound` relates the extracted plan to `evalRecognizedExpr`, an interpreter over
`Expr`. Here every quoted source `s.kernel nm b` is related to `s.denote`, which is ordinary
Lean code over `List.map`, `List.foldl`, `List.scanl` and `List.zipWith`. The bridge goes
through the whole term (products, folds, producers, callbacks and seeds), not only leaves. -/

namespace LeanNative.Dataflow.Source
open Lean Extract Semantics.ExprDenote

variable {n : UInt64} {b : Bool}

private theorem env_lit (k : Nat) : exprEnv n (lit k) = some (OfNat.ofNat k) := by
  simp [exprEnv, lit, apps, evalKernelExpr_app, unfoldApps, matchCanonicalOfNat, word]
  rfl

private theorem range_eval : evalRange rangeE (exprEnv n) = some (List.range n.toNat) := rfl

private theorem bin_add (x y : Expr) : sourceBin (addE x y) = some (.u64Add, x, y) := rfl
private theorem bin_sub (x y : Expr) : sourceBin (subE x y) = some (.u64Sub, x, y) := rfl
private theorem bin_xor (x y : Expr) :
    sourceBin (bin `HXor.hXor `instHXorOfXorOp `instXorOpUInt64 x y) = some (.u64Xor, x, y) := rfl
private theorem bin_mul (x y : Expr) : sourceBin (mulE x y) = none := rfl
private theorem mul_add (x y : Expr) : sourceMul (addE x y) = none := rfl
private theorem mul_mul (x y : Expr) : sourceMul (mulE x y) = some (x, y) := rfl
private theorem index_add (x y : Expr) : sourceIndex (addE x y) = false := rfl

/-- The word function the interpreter returns for a callback body. -/
private def Term.word : Term → UInt64 → UInt64
  | .index => id
  | .square => fun i => i * i
  | .squarePlus k => fun i => i * i + OfNat.ofNat k

private theorem Term.word_ofNat (t : Term) : (fun i => t.word (UInt64.ofNat i)) = t.denote := by
  cases t <;> rfl

private theorem term_eval (t : Term) : evalTerm t.toExpr (exprEnv n) = some t.word := by
  cases t with
  | index => rfl
  | square => rfl
  | squarePlus k =>
    simp only [evalTerm, Term.toExpr, index_add, evalMul, mul_add, bin_add, mul_mul, env_lit]
    rfl

private def Step.op : Step → UInt64 → UInt64 → UInt64
  | .add _ => (· + ·)
  | .sub _ => (· - ·)

private def Step.term : Step → Term
  | .add t | .sub t => t

private theorem step_eval (s : Step) : evalStep s.toExpr = some (s.op, s.term.toExpr) := by
  cases s <;> rfl

private theorem Step.op_word (s : Step) :
    (fun a i => s.op a (s.term.word (UInt64.ofNat i))) = s.denote := by
  funext a i
  have := congrFun s.term.word_ofNat i
  cases s <;> simp_all [Step.op, Step.term, Step.denote]

/-- Partial correctness of the word interpreter: whatever fuel it is given, a result is
the denotation. -/
private theorem scalar_eval (w : Word) : ∀ fuel g, scalar fuel w.toExpr = some g → g = w.denote := by
  induction w with
  | outer => intro fuel g h; cases fuel <;> cases h; rfl
  | inner => intro fuel g h; cases fuel <;> cases h; rfl
  | add l r il ir | sub l r il ir | xor l r il ir | mul l r il ir =>
    intro fuel g h
    cases fuel with
    | zero => cases h
    | succ fuel =>
      simp only [scalar, Word.toExpr] at h
      split at h
      · rename_i he; simp [addE, subE, mulE, bin, apps] at he
      · rename_i he; simp [addE, subE, mulE, bin, apps] at he
      simp only [bin_add, bin_sub, bin_xor, bin_mul, mul_mul] at h
      cases hl : scalar fuel l.toExpr with
      | none => simp [hl] at h
      | some f =>
        cases hr : scalar fuel r.toExpr with
        | none => simp [hl, hr] at h
        | some f' =>
          simp only [hl, hr, bind, Option.bind, pure, Option.some.injEq] at h
          subst h
          cases il _ _ hl
          cases ir _ _ hr
          rfl

private theorem map_eval (i : Name) (t : Term) :
    evalMap ((Producer.map i t).toExpr b) (exprEnv n) =
      some ((List.range n.toNat).map t.denote) := by
  simp only [evalMap, Producer.toExpr, apps, List.foldl, unfoldApps, term_eval, range_eval,
    bind, Option.bind_some, Option.pure_def]
  rw [← t.word_ofNat]

private theorem evalMap_some {p : Producer} {v : List UInt64}
    (h : evalMap (p.toExpr b) (exprEnv n) = some v) : v = p.denote n := by
  cases p with
  | map i t => rw [map_eval] at h; cases h; rfl
  | zipWith => cases h

private theorem producer_eval {p : Producer} {v : List UInt64}
    (h : evalProducer (p.toExpr b) (exprEnv n) = some v) : v = p.denote n := by
  cases p with
  | map i t => exact evalMap_some (b := b) h
  | zipWith x y zip l r =>
    simp only [evalProducer, Producer.toExpr, apps, List.foldl, unfoldApps, bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨g, hg, l', hl, r', hr, rfl⟩ := h
    rw [scalar_eval zip _ _ hg, evalMap_some hl, evalMap_some hr]
    rfl

private theorem scanl_map {f : UInt64 → UInt64 → UInt64} {z : UInt64} (xs : List Nat) :
    (xs.map UInt64.ofNat).scanl f z = xs.scanl (fun a i => f a (UInt64.ofNat i)) z := by
  induction xs generalizing z <;> simp_all [List.scanl]

private theorem natTy_word (b : Bool) : sourceWord (natTy b) = false := by
  cases b <;> rfl

private theorem list_eval {s : Src} {v : Value} (h : evalList (s.toExpr b) (exprEnv n) = some v) :
    v = s.shape.toValue (s.denote n) := by
  cases s with
  | map i t =>
    simp only [evalList, Src.toExpr, Producer.toExpr, apps, List.foldl, unfoldApps, term_eval,
      range_eval, bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    cases h
    simp only [Src.denote, ← t.word_ofNat]
    rfl
  | foldl a i step z =>
    simp only [evalList, Src.toExpr, apps, List.foldl, unfoldApps, natTy_word,
      Bool.false_eq_true, ↓reduceIte, step_eval, term_eval, range_eval, env_lit, bind,
      Option.bind_some, Option.pure_def, Option.some.injEq] at h
    cases h
    simp only [Src.denote, ← step.op_word]
    rfl
  | scanl a i step z =>
    simp only [evalList, Src.toExpr, apps, List.foldl, unfoldApps, step_eval, term_eval,
      range_eval, env_lit, bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    cases h
    simp only [Src.denote, ← step.op_word, scanl_map]
    rfl
  | pipeline xs a x step z =>
    simp only [evalList, Src.toExpr, apps, List.foldl, unfoldApps] at h
    simp only [show sourceWord word = true from rfl, ↓reduceIte, evalPipeline, env_lit, bind,
      Option.bind_eq_some_iff, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    obtain ⟨xs', hx, g, hg, rfl⟩ := h
    rw [producer_eval hx, scalar_eval step _ _ hg]
    rfl
  | pair l r => simp [evalList, Src.toExpr, apps, unfoldApps] at h

private theorem raw_eval {s : Src} {v : Value} (h : evalRaw (exprEnv n) (s.toExpr b) = some v) :
    v = s.shape.toValue (s.denote n) := by
  induction s generalizing v with
  | pair l r il ir =>
    simp only [Src.toExpr, apps, List.foldl, evalRaw, bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [il hx, ir hy]
    rfl
  | map | foldl | scanl | pipeline => exact list_eval h

private theorem resultRel_some (r : Result) : ∃ v, ResultRel r = some v := by
  induction r with
  | scalar x => exact ⟨_, rfl⟩
  | vector xs => exact ⟨_, rfl⟩
  | pair l r il ir =>
    obtain ⟨x, hx⟩ := il
    obtain ⟨y, hy⟩ := ir
    exact ⟨.pair x y, by simp [ResultRel, hx, hy]⟩

variable {ext : Reducers}

/-- Extraction soundness against actual Lean denotation. For every quoted source kernel the
extractor accepts, the plan computes exactly what `s.denote` computes. The only premise is
extraction success on the quoted term itself and, for user reducers, `ext.Sound`. -/
theorem extract_denote_sound (hext : ext.Sound) {nm : Name} {s : Src} {df : DataflowPlan}
    (h : Dataflow.extract (s.kernel nm b) n ext = some df) :
    some (s.shape.toValue (s.denote n)) = ResultRel (evalPlan df) := by
  have e := extractExpr_sound hext h (env := exprEnv n) (fun _ => rfl)
  obtain ⟨v, hv⟩ := resultRel_some (evalPlan df)
  rw [hv] at e ⊢
  rw [raw_eval (b := b) e]

/-- The form used by reification: any `f` definitionally equal to `s.denote`, applied to the
elaborated `Expr` that kernel `rfl` identified with `s.kernel nm b`. -/
theorem extract_bridge (hext : ext.Sound) {nm : Name} {s : Src} (e : Expr) (f : UInt64 → s.shape.Ty)
    (hf : ∀ n, f n = s.denote n) (he : s.kernel nm b = e) {df : DataflowPlan}
    (h : Dataflow.extract e n ext = some df) :
    some (s.shape.toValue (f n)) = ResultRel (evalPlan df) := by
  subst he
  rw [hf]
  exact extract_denote_sound hext h

end LeanNative.Dataflow.Source
