import LeanNative.Proofs.Passes.WordPeepholeRules

/-!
# WordPeephole fact maintenance (`LeanNative.Proofs.Passes.WordPeepholeFacts`)

`FactsSound wenv env` (part 1) is preserved by every fact update `peepholeCode` performs
when the optimized environment binds a variable:

* `factsSound_erase`: `eraseFact wenv x` stays sound after `env.bind x v`, for any `v`;
* `factsSound_bind`: `bindFact wenv x f` is sound after `env.bind x v` when `f` holds for `x`
  in the new environment (needed only if `factSafeForDst x f`, the case where it is kept);
* `factHolds_copy`: the copy rule's propagation of `src`'s fact to `dst`;
* `factHolds_lit`, `factHolds_bxor`, `factHolds_not`, `factHolds_neg`: the facts recorded for
  a word literal, `bxor`, `not` and `neg` results hold.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

theorem lb_ne {env : VarEnv} {x y : VarId} {v : Val} (h : y ≠ x) :
    (env.bind x v).lookup? y = env.lookup? y := by
  rw [lookup_bind]; simp [h]

theorem lb_self {env : VarEnv} {x : VarId} {v : Val} : (env.bind x v).lookup? x = some v := by
  rw [lookup_bind]; simp

theorem mem_eraseFact {wenv : WordEnv} {x : VarId} {p : VarId × WordFact}
    (h : p ∈ eraseFact wenv x) : p ∈ wenv ∧ p.1 ≠ x ∧ factSafeForDst x p.2 = true := by
  unfold eraseFact at h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  rcases p with ⟨y, f⟩
  refine ⟨hm, ?_, ?_⟩
  · intro hy; subst hy; simp at hp
  · cases f <;> simp_all [factSafeForDst]
    · exact ⟨Ne.symm hp.2.1, Ne.symm hp.2.2⟩
    · exact Ne.symm hp.2
    · exact Ne.symm hp.2

theorem factHolds_bind_other {env : VarEnv} {x y : VarId} {v : Val} {f : WordFact}
    (hy : y ≠ x) (hs : factSafeForDst x f = true) (h : FactHolds env y f) :
    FactHolds (env.bind x v) y f := by
  cases f with
  | constWord s bv => simpa [FactHolds, lookup_bind, hy] using h
  | xorPair s a b =>
    simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, vb, ha, hb, hx⟩ := h
    exact ⟨va, vb, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
      by rw [lb_ne (Ne.symm hs.2)]; exact hb, by rw [lb_ne hy]; exact hx⟩
  | bitNot s a =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx⟩ := h
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_ne hy]; exact hx⟩
  | arithNeg s a =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx⟩ := h
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_ne hy]; exact hx⟩

theorem factsSound_nil (env : VarEnv) : FactsSound [] env := fun _ h => absurd h List.not_mem_nil

theorem factsSound_erase {wenv : WordEnv} {env : VarEnv} {x : VarId} (v : Val)
    (hF : FactsSound wenv env) : FactsSound (eraseFact wenv x) (env.bind x v) := by
  intro p hp
  obtain ⟨hm, hy, hs⟩ := mem_eraseFact hp
  exact factHolds_bind_other hy hs (hF p hm)

/-- Erasing facts without rebinding (e.g. for `cases` binders handled elsewhere) keeps
    soundness, since it only drops facts. -/
theorem factsSound_erase_same {wenv : WordEnv} {env : VarEnv} {x : VarId}
    (hF : FactsSound wenv env) : FactsSound (eraseFact wenv x) env :=
  fun p hp => hF p (mem_eraseFact hp).1

theorem factsSound_bind {wenv : WordEnv} {env : VarEnv} {x : VarId} {v : Val} {f : WordFact}
    (hF : FactsSound wenv env) (hf : factSafeForDst x f = true → FactHolds (env.bind x v) x f) :
    FactsSound (bindFact wenv x f) (env.bind x v) := by
  unfold bindFact
  split
  · rename_i hs
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hf hs
    · exact factsSound_erase v hF p hp
  · exact factsSound_erase v hF

theorem factHolds_lit {env : VarEnv} {x : VarId} {s : ScalarTy} {bv : BitVec 64} :
    FactHolds (env.bind x (evalLit (.word s bv))) x (.constWord s (s.clamp bv)) := by
  simp [FactHolds, lookup_bind, evalLit]

theorem factHolds_word {env : VarEnv} {x : VarId} {s : ScalarTy} {bv : BitVec 64} :
    FactHolds (env.bind x (.word s bv)) x (.constWord s bv) := by
  simp [FactHolds, lookup_bind]

/-- The copy rule hands `src`'s fact to `dst`. -/
theorem factHolds_copy {env : VarEnv} {src dst : VarId} {w : Val} {f : WordFact}
    (hsrc : env.lookup? src = some w) (hf : FactHolds env src f)
    (hs : factSafeForDst dst f = true) : FactHolds (env.bind dst w) dst f := by
  cases f with
  | constWord s bv => simp only [FactHolds] at hf ⊢; rw [lb_self, ← hsrc, hf]
  | xorPair s a b =>
    simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, vb, ha, hb, hx⟩ := hf
    exact ⟨va, vb, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
      by rw [lb_ne (Ne.symm hs.2)]; exact hb, by rw [lb_self, ← hsrc, hx]⟩
  | bitNot s a =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx⟩ := hf
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_self, ← hsrc, hx]⟩
  | arithNeg s a =>
    simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
    obtain ⟨va, ha, hx⟩ := hf
    exact ⟨va, by rw [lb_ne (Ne.symm hs)]; exact ha,
      by rw [lb_self, ← hsrc, hx]⟩

theorem factHolds_bxor {env : VarEnv} {a b dst : VarId} {s : ScalarTy} {vs : List Val} {v : Val}
    {h : Heap} (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bxor s) vs h = some v)
    (hs : factSafeForDst dst (.xorPair s a b) = true) :
    FactHolds (env.bind dst v) dst (.xorPair s a b) := by
  simp only [factSafeForDst, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  exact ⟨x, y, by rw [lb_ne (Ne.symm hs.1)]; exact ha,
    by rw [lb_ne (Ne.symm hs.2)]; exact hb, by rw [lb_self]⟩

theorem factHolds_not {env : VarEnv} {a dst : VarId} {s : ScalarTy} {vs : List Val} {v : Val}
    {h : Heap} (hA : [a].mapM env.lookup? = some vs) (hOp : evalPrimOp (.not s) vs h = some v)
    (hs : factSafeForDst dst (.bitNot s a) = true) :
    FactHolds (env.bind dst v) dst (.bitNot s a) := by
  simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, r, ha, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some hA
  simp at hr; subst hr
  obtain ⟨x, rfl⟩ := inv_word1 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  exact ⟨x, by rw [lb_ne (Ne.symm hs)]; exact ha, by rw [lb_self]⟩

theorem factHolds_neg {env : VarEnv} {a dst : VarId} {s : ScalarTy} {vs : List Val} {v : Val}
    {h : Heap} (hA : [a].mapM env.lookup? = some vs) (hOp : evalPrimOp (.neg s) vs h = some v)
    (hs : factSafeForDst dst (.arithNeg s a) = true) :
    FactHolds (env.bind dst v) dst (.arithNeg s a) := by
  simp only [factSafeForDst, bne_iff_ne, ne_eq] at hs
  obtain ⟨va, r, ha, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some hA
  simp at hr; subst hr
  obtain ⟨x, rfl⟩ := inv_word1 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  exact ⟨x, by rw [lb_ne (Ne.symm hs)]; exact ha, by rw [lb_self]⟩

end LeanNative.Proofs.Passes.WordPeepholeRules
