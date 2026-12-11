import LeanNative.Proofs.Passes.InlOwnEq

/-!
# The inlining simulation relation (`LeanNative.Proofs.Passes.InlOwnRel`)

A reference frame evaluates code `c`; the optimized program evaluates
`modeCode M (ic n decls nv nj vo jo c).1`: `c` renamed by `(vo, jo)`, inlined at depth `n` with
fresh-name counters `(nv, nj)`, then closed off by the mode `M`. This file defines

* `Resume`/`ModeAt`/`JFresh`: what each mode needs from the enclosing optimized frame;
* `JRel`/`JsR`: the optimized join points are renamed, inlined copies of the reference ones,
  interleaved with unrelated entries whose ids lie outside the frame's window `[jo, JB)`;
* the lookup and filter lemmas for `JsR`.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.InlineShift (EnvSub shiftPs)

/-- Shift, then inline. -/
def ic (n : Nat) (decls : List Decl) (nv nj vo jo : Nat) (c : Code) : Code × Nat × Nat :=
  inlineCode n decls nv nj (shiftCode vo jo c)

/-- Every candidate callee is the module's own declaration of that name. -/
def Canon (progR : ProgEnv) (decls : List Decl) : Prop :=
  ∀ d ∈ decls, progR.decls.find? (·.name == d.name) = some d

/-- Bound variables are renamed below the counter. -/
def DomLt (vo nv : Nat) (env : VarEnv) : Prop := ∀ x v, env.lookup? x = some v → x + vo < nv

/-- An optimized join point outside the frame's window. -/
def Skip (jo JB : Nat) (e : JPEntry) : Prop := e.id < jo ∨ JB ≤ e.id

/-- Jumping to `e` with `vs` reaches `Qo`. -/
def JmpOK (progO : ProgEnv) (e : JPEntry) (vs : List Val) (h : Heap) (Qo : Val → Heap → Prop) : Prop :=
  match e with
  | .mk i ps ce cj b => ∃ env', bindParamList ps vs ce = some env' ∧
      OmniEval progO env' (.mk i ps ce cj b :: cj.filter (·.id != i)) h b Qo

/-- How a returned value resumes the enclosing optimized frame `(envS, jpsS)`. -/
def Resume (progO : ProgEnv) (M : Mode) (L : Nat) (envS : VarEnv) (jpsS : JPEnv)
    (Q Qo : Val → Heap → Prop) : Prop :=
  match M with
  | none => ∀ v h, Q v h → Qo v h
  | some (.inl j) => ∃ e, jpsS.find? (·.id == j) = some e ∧ ∀ v h, Q v h → JmpOK progO e [v] h Qo
  | some (.inr (d, _, k)) => ∀ env' v h, (∀ x < L, VarEnv.lookup? env' x = envS.lookup? x) → Q v h →
      OmniEval progO (VarEnv.bind env' d v) jpsS h k Qo

/-- The current optimized state still sees the enclosing frame. -/
def ModeAt (M : Mode) (L : Nat) (envS : VarEnv) (jpsS : JPEnv) (envO : VarEnv) (jpsO : JPEnv) : Prop :=
  match M with
  | none => True
  | some (.inl j) => jpsO.find? (·.id == j) = jpsS.find? (·.id == j)
  | some (.inr _) => (∀ x < L, envO.lookup? x = envS.lookup? x) ∧ jpsO = jpsS

/-- The return join point is above every id the frame generates. -/
def JFresh (M : Mode) (o : Nat) : Prop := ∀ j, M = some (.inl j) → o ≤ j

mutual
/-- An optimized join point is the renamed, inlined, mode-closed copy of a reference one. -/
def JRel (progR : ProgEnv) (vo jo JB : Nat) (M : Mode) (L : Nat) (envS : VarEnv) (jpsS : JPEnv) :
    JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i' = i + jo ∧ ps' = shiftPs vo ps ∧ i + jo < JB ∧ EnvSub vo capR capO ∧
    ∃ n decls nv nj, Canon progR decls ∧ modeCode M (ic n decls nv nj vo jo bR).1 = some bO ∧
      bR.maxVar + vo < nv ∧ (∀ p ∈ ps, p.id + vo < nv) ∧ DomLt vo nv capR ∧ bR.maxJp + jo < JB ∧
      JB ≤ nj ∧ L ≤ nv ∧ (∀ e ∈ cjO, e.id < nj ∨ (ic n decls nv nj vo jo bR).2.2 ≤ e.id) ∧
      JFresh M (ic n decls nv nj vo jo bR).2.2 ∧ ModeAt M L envS jpsS capO cjO ∧
      JsR progR vo jo JB M L envS jpsS cjR cjO

/-- Reference join points, related in order to optimized ones, skipping out-of-window entries. -/
def JsR (progR : ProgEnv) (vo jo JB : Nat) (M : Mode) (L : Nat) (envS : VarEnv) (jpsS : JPEnv) :
    List JPEntry → List JPEntry → Prop
  | [], [] => True
  | [], eO :: tO => Skip jo JB eO ∧ JsR progR vo jo JB M L envS jpsS [] tO
  | eR :: tR, eO :: tO => (Skip jo JB eO ∧ JsR progR vo jo JB M L envS jpsS (eR :: tR) tO) ∨
      (JRel progR vo jo JB M L envS jpsS eR eO ∧ JsR progR vo jo JB M L envS jpsS tR tO)
  | _ :: _, [] => False
end

/-- `omega` through the `JoinPointId` abbreviation. -/
macro "jomega" : tactic => `(tactic| ((try simp only [JoinPointId, VarId] at *) <;> omega))

section JsR
variable {progR : ProgEnv} {vo jo JB : Nat} {M : Mode} {L : Nat} {envS : VarEnv} {jpsS : JPEnv}

theorem jRel_id : ∀ {eR eO : JPEntry}, JRel progR vo jo JB M L envS jpsS eR eO →
    eO.id = eR.id + jo ∧ eR.id + jo < JB
  | .mk .., .mk .., h => ⟨h.1, h.2.2.1⟩

theorem jsR_ids : ∀ {jR jO : List JPEntry}, JsR progR vo jo JB M L envS jpsS jR jO →
    ∀ e ∈ jR, e.id + jo < JB
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [JsR] at h
  | eR :: tR, eO :: tO, h => by
    rcases h with ⟨_, h⟩ | ⟨hr, h⟩
    · exact jsR_ids h
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact (jRel_id hr).2
      · exact jsR_ids h e he

theorem jsR_nil : ∀ {jO : List JPEntry}, (∀ e ∈ jO, Skip jo JB e) → JsR progR vo jo JB M L envS jpsS [] jO
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (List.mem_cons_self ..), jsR_nil fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem jsR_skip {e : JPEntry} (hs : Skip jo JB e) :
    ∀ {jR jO : List JPEntry}, JsR progR vo jo JB M L envS jpsS jR jO →
      JsR progR vo jo JB M L envS jpsS jR (e :: jO)
  | [], _, h => ⟨hs, h⟩
  | _ :: _, _, h => Or.inl ⟨hs, h⟩

theorem jsR_find {i : JoinPointId} : ∀ {jR jO : List JPEntry} {eR : JPEntry},
    JsR progR vo jo JB M L envS jpsS jR jO → jR.find? (·.id == i) = some eR →
    ∃ eO, jO.find? (·.id == i + jo) = some eO ∧ JRel progR vo jo JB M L envS jpsS eR eO
  | [], _, _, _, hf => by simp at hf
  | _ :: _, [], _, h, _ => by simp [JsR] at h
  | eR :: tR, eO :: tO, e, h, hf => by
    have hids := jsR_ids h
    rcases h with ⟨hs, h⟩ | ⟨hr, h⟩
    · have hne : (eO.id == i + jo) = false := by
        have hi : i + jo < JB := by
          have := List.mem_of_find?_eq_some hf
          have hid : e.id = i := by simpa using List.find?_some hf
          exact hid ▸ hids e this
        simp only [beq_eq_false_iff_ne]; unfold Skip at hs; jomega
      obtain ⟨eO', h1, h2⟩ := jsR_find h hf
      exact ⟨eO', by simpa [hne] using h1, h2⟩
    · have hid := (jRel_id hr).1
      by_cases hi : eR.id = i
      · simp only [List.find?_cons, hi, beq_self_eq_true, Option.some.injEq] at hf
        subst hf
        exact ⟨eO, by simp [hid, hi], hr⟩
      · have hf' : tR.find? (·.id == i) = some e := by simpa [List.find?_cons, hi] using hf
        obtain ⟨eO', h1, h2⟩ := jsR_find h hf'
        have hne : eO.id ≠ i + jo := by jomega
        exact ⟨eO', by simpa [List.find?_cons, hne] using h1, h2⟩

theorem jsR_filter {i : JoinPointId} : ∀ {jR jO : List JPEntry},
    JsR progR vo jo JB M L envS jpsS jR jO →
    JsR progR vo jo JB M L envS jpsS (jR.filter (·.id != i)) (jO.filter (·.id != i + jo))
  | [], [], _ => trivial
  | _ :: _, [], h => by simp [JsR] at h
  | [], eO :: tO, h => by
    obtain ⟨hs, h⟩ := h
    have ih := jsR_filter (i := i) h
    simp only [List.filter_nil, List.filter_cons] at ih ⊢
    split
    · exact jsR_skip hs ih
    · exact ih
  | eR :: tR, eO :: tO, h => by
    rcases h with ⟨hs, h⟩ | ⟨hr, h⟩
    · have ih := jsR_filter (i := i) h
      rw [List.filter_cons (x := eO)]
      split
      · exact jsR_skip hs ih
      · exact ih
    · have ih := jsR_filter (i := i) h
      have hid := (jRel_id hr).1
      simp only [List.filter_cons]
      by_cases he : eR.id = i
      · have : eO.id = i + jo := by jomega
        simp only [he, this, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact ih
      · have : eO.id ≠ i + jo := by jomega
        have h1 : (eR.id != i) = true := by simpa using he
        have h2 : (eO.id != i + jo) = true := by simpa using this
        simp only [h1, h2, ↓reduceIte]
        cases hft : tO.filter (·.id != i + jo) with
        | nil => rw [hft] at ih; exact Or.inr ⟨hr, ih⟩
        | cons a b => rw [hft] at ih; exact Or.inr ⟨hr, ih⟩

end JsR

end LeanNative.Proofs.Passes.InlOwn
