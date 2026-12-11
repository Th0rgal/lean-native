import LeanNative.Proofs.Lowering.LowerDiv

/-!
# Track B: the scalar `cases` comparison

A scalar `cases` lowers to a chain of blocks. Each block compares the scrutinee against one
literal with `icmp eq` and branches. `cases_cmp` shows that this comparison computes exactly the
`matchCases` test `evalLit l.normalized == scrut`, for a normalized scrutinee.
`EnvLL.frameTmp` keeps `EnvLL` across the comparison's fresh temporary.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

theorem val_beq_word (s : ScalarTy) (a b : BitVec 64) : (Val.word s a == Val.word s b) = (s == s && a == b) := rfl

theorem tr_eq_iff {s : ScalarTy} {v bv : BitVec 64} (hv : s.clamp v = v) :
    tr s v = tr s (s.clamp bv) ↔ s.clamp bv = v := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [tr_toNat, tr_toNat, clamp_toNat, Nat.mod_mod] at h1
    apply BitVec.eq_of_toNat_eq
    rw [clamp_toNat, ← h1, ← clamp_toNat, hv]
  · intro h; rw [h]


theorem cases_cmp (R : RunCall) (σ : ExecState) (c : RegName) {s : ScalarTy} (bv v : BitVec 64)
    (scrutOp : Operand) (hv : s.clamp v = v)
    (hs : evalOperand σ scrutOp = .bits (intWidthOfScalar s) (tr s v)) :
    stepInstrBy R σ (.icmp c .eq (.int (intWidthOfScalar s)) scrutOp (constWordOp s bv)) =
      .inr (bindReg σ c (.bits .i1
        (if (evalLit (Lit.word s bv).normalized == Val.word s v) then 1#1 else 0#1))) := by
  have hb : evalOperand σ (constWordOp s bv) = .bits (intWidthOfScalar s) (tr s (s.clamp bv)) := by
    simp only [constWordOp, evalOperand]; rw [tr_ofNat_toNat]
  rw [icmp_bits R σ c .eq _ scrutOp _ _ _ hs hb]
  have : (icmpEval .eq (intWidthOfScalar s) (tr s v) (tr s (s.clamp bv))) =
      (evalLit (Lit.word s bv).normalized == Val.word s v) := by
    simp only [icmpEval, Lit.normalized, evalLit, clamp_idem]
    rw [val_beq_word]
    by_cases h : s.clamp bv = v
    · simp [h]
    · have h' : ¬ tr s v = tr s (s.clamp bv) := fun e => h ((tr_eq_iff hv).1 e)
      have e1 : (tr s v == tr s (s.clamp bv)) = false := beq_eq_false_iff_ne.2 h'
      have e2 : (s.clamp bv == v) = false := beq_eq_false_iff_ne.2 h
      simp only [beq_self_eq_true, Bool.true_and]; rw [e1, e2]
  rw [this]

theorem EnvLL.frameTmp {st env σ m lv} (hE : EnvLL st env σ) (hm : st.nextTmp ≤ m) :
    EnvLL st env (bindReg σ (tmpReg m) lv) := by
  intro x ty op h
  obtain ⟨v, h1, h2, h3, h4⟩ := hE x ty op h
  exact ⟨v, h1, by rw [evalOperand_bindReg_old σ h4 (fun r hr => tmpReg_fresh (hr.mono hm))]; exact h2, h3, h4⟩

end LeanNative.Proofs.Lowering.LowerSim
