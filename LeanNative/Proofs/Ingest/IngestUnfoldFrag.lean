import LeanNative.Semantics.LCNFEval
import LeanNative.Proofs.Ingest.IngestUnfold

/-!
# Track C (stream C4): `InFragment` unfolding and padding agreement

Fuel monotonicity / unfolding for the checked fragment predicate `inFragAux` (C1, `LCNFEval`), and the
agreement of the constructor scalar-area layout used by `LCNFEval.ctorScalarArea` with ingest's
`ctorPaddingTys` (the `ctorFields` padding, `haveBytes = 0`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest
open LeanNative.Semantics.LCNFImpure

/-! ## Padding: `scalarPaddingTys` (ingest) = `padTys` (semantics) -/

theorem scalarPaddingTys_eq_padTys : ∀ (f n : Nat), scalarPaddingTys f n = padTys f n
  | 0, n => by simp [scalarPaddingTys, padTys]
  | f + 1, n => by
    by_cases hn : n = 0
    · subst hn; simp [scalarPaddingTys, padTys]
    · simp only [scalarPaddingTys, padTys, hn, ↓reduceIte, ge_iff_le, beq_iff_eq]
      rw [scalarPaddingTys_eq_padTys f]

/-- With no explicit scalar arguments (`haveBytes = 0`), ingest pads with `usize` slots followed by
    `padTys c.ssize c.ssize`. -/
theorem ctorPaddingTys_zero (c : Lean.Compiler.LCNF.CtorInfo) :
    ctorPaddingTys c 0 = List.replicate c.usize ScalarTy.usize ++ padTys c.ssize c.ssize := by
  simp [ctorPaddingTys, scalarPaddingTys_eq_padTys]

/-- When `c.ssize ≤ 1` (the scalar-layout-compatible fragment where byte-granular `ctorScalarArea`
    and `LNIR0`'s `padTys` agree identically), `ctorScalarArea c = (ctorPaddingTys c 0).map (·, 0#64)`. -/
theorem ctorScalarArea_eq (c : Lean.Compiler.LCNF.CtorInfo) (hss : c.ssize ≤ 1) :
    ctorScalarArea c = (ctorPaddingTys c 0).map (·, 0#64) := by
  rw [ctorPaddingTys_zero]
  unfold ctorScalarArea
  have hpad : padTys c.ssize c.ssize = List.replicate c.ssize ScalarTy.i8 := by
    have : c.ssize = 0 ∨ c.ssize = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  rw [hpad]

/-! ## `inFragAux`: fuel monotonicity -/

theorem inFragAux_succ : ∀ (n : Nat) (toks : List FVarId) (c : Lean.Compiler.LCNF.Code .impure),
    inFragAux n toks c = true → inFragAux (n + 1) toks c = true
  | 0, _, _, h => by simp [inFragAux] at h
  | n + 1, toks, c, h => by
    have ih := inFragAux_succ n
    cases c with
    | «let» d k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | jp fd k =>
      obtain ⟨_, _, _, _, body⟩ := fd
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨ih _ _ h.1, ih _ _ h.2⟩
    | jmp _ _ => simpa [inFragAux] using h
    | cases cs =>
      obtain ⟨_, _, x, alts⟩ := cs
      simp only [inFragAux, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.1, fun a ha => ih _ _ (h.2 a ha)⟩
    | «return» _ => simpa [inFragAux] using h
    | unreach _ => simp [inFragAux]
    | oset _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | uset _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | sset _ _ _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | setTag _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | inc _ _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | dec _ _ _ _ _ k =>
      simp only [inFragAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    | del _ _ => simp [inFragAux] at h
    | «fun» _ _ _ => simp [inFragAux] at h

theorem inFragAux_mono {n m : Nat} (hnm : n ≤ m) {toks : List FVarId} {c : Lean.Compiler.LCNF.Code .impure}
    (h : inFragAux n toks c = true) : inFragAux m toks c = true := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact inFragAux_succ _ _ _ ih

/-! ## `inFragAux`: per-construct unfolding (the shapes the soundness induction consumes) -/

theorem inFrag_let {n : Nat} {toks} {d : Lean.Compiler.LCNF.LetDecl .impure} {k}
    (h : inFragAux (n + 1) toks (.let d k) = true) :
    letValueOK toks d.type d.value = true ∧
      inFragAux n (if isResetValue d.value then d.fvarId :: toks else toks) k = true := by
  simpa [inFragAux] using h

theorem inFrag_jp {n : Nat} {toks} {jpFv bn params ty body k}
    (h : inFragAux (n + 1) toks (.jp (.mk jpFv bn params ty body) k) = true) :
    inFragAux n toks body = true ∧ inFragAux n toks k = true := by
  simpa [inFragAux] using h

theorem inFrag_cases {n : Nat} {toks} {tn rt x alts}
    (h : inFragAux (n + 1) toks (.cases (.mk tn rt x alts)) = true) :
    tokFree toks x = true ∧ ∀ alt ∈ alts.toList, inFragAux n toks alt.getCode = true := by
  simp only [inFragAux, Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem inFrag_inc {n : Nat} {toks} {y m ch p k}
    (h : inFragAux (n + 1) toks (.inc y m ch p k) = true) :
    p = false ∧ tokFree toks y = true ∧ inFragAux n toks k = true := by
  simp [inFragAux] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem inFrag_dec {n : Nat} {toks} {y m ch p objs k}
    (h : inFragAux (n + 1) toks (.dec y m ch p objs k) = true) :
    p = false ∧ m = 1 ∧ objs = none ∧ inFragAux n toks k = true := by
  simp [inFragAux] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem inFrag_del {n : Nat} {toks} {y k} : inFragAux n toks (.del y k) = false := by
  cases n <;> simp [inFragAux]

/-- Fragment code never contains `pap` (closures are phase 2). -/
theorem letValueOK_pap {toks ty fn args pf} : letValueOK toks ty (.pap fn args pf) = false := rfl

end LeanNative.Proofs.Ingest
