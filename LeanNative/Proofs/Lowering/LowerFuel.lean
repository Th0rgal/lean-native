import LeanNative.Backend.LLVMAst.Eval

/-!
# Track B: fuel monotonicity of the `LLVMAst` interpreter

A result other than `outOfFuel` does not change when more fuel is given. This holds for
`stepInstrBy`, `execInstrsBy`, `execBlockBy`, `runCallWith` and `execFn`. The simulation needs it
to combine the fuel of sub-derivations (sequenced blocks, guard and `cases` successors, and
calls) into one fuel for the whole run.

`stepInstrBy` mentions its `runCall` argument only in the `.call` case. So the proof is a
congruence argument over an "extends" relation on call functions, followed by a joint induction
on the fuel of `runCallWith`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.Backend.LLVMAst LeanNative.Backend.TargetIR

/-- Type of the call function threaded through `stepInstrBy`. -/
abbrev RunCall := ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal →
  ExecOutcome ⊕ ExecState

/-- `R'` agrees with `R` wherever `R` does not run out of fuel. -/
def CallExt (R R' : RunCall) : Prop :=
  ∀ st d cc t c a, R st d cc t c a ≠ .inl .outOfFuel → R' st d cc t c a = R st d cc t c a

theorem stepInstrBy_ext {R R' : RunCall} (hR : CallExt R R') (st : ExecState) (i : LLVMInstr)
    (h : stepInstrBy R st i ≠ .inl .outOfFuel) : stepInstrBy R' st i = stepInstrBy R st i := by
  cases i with
  | call dst retTy callee args cc _ _ => exact hR _ _ _ _ _ _ h
  | _ => rfl

theorem execInstrsBy_ext {R R' : RunCall} (hR : CallExt R R') :
    ∀ (st : ExecState) (is : List LLVMInstr), execInstrsBy R st is ≠ .inl .outOfFuel →
      execInstrsBy R' st is = execInstrsBy R st is
  | _, [], _ => rfl
  | st, i :: is, h => by
    unfold execInstrsBy at h ⊢
    have hs : stepInstrBy R st i ≠ .inl .outOfFuel := by
      intro he; rw [he] at h; exact h rfl
    rw [stepInstrBy_ext hR st i hs]
    split
    · rfl
    · rename_i st' _
      rename_i heq
      rw [heq] at h
      exact execInstrsBy_ext hR st' is h

theorem execBlockBy_mono {R R' : RunCall} (hR : CallExt R R') (fn : LLVMFn) :
    ∀ (k k' : Nat) (st : ExecState) (b : LLVMBlock), k ≤ k' →
      execBlockBy R fn k st b ≠ .outOfFuel → execBlockBy R' fn k' st b = execBlockBy R fn k st b
  | 0, _, _, _, _, h => absurd (by rw [execBlockBy]) h
  | k + 1, 0, _, _, hk, _ => absurd hk (by omega)
  | k + 1, k' + 1, st, b, hk, h => by
    have hk' : k ≤ k' := by omega
    unfold execBlockBy at h ⊢
    simp only at h ⊢
    have hi : execInstrsBy R (commitPhis st (evalPhis st st.prevBlock b.phis)) b.body ≠ .inl .outOfFuel := by
      intro he; rw [he] at h; exact h rfl
    rw [execInstrsBy_ext hR _ _ hi]
    split
    · rfl
    · rfl
    · rfl
    · rename_i st' heq
      rw [heq] at h
      simp only at h ⊢
      cases hT : b.term with
      | br lbl =>
        simp only [hT] at h ⊢
        cases hb : findBlock fn lbl <;> simp only [hb] at h ⊢
        exact execBlockBy_mono hR fn k k' _ _ hk' h
      | condBr c tL eL =>
        simp only [hT] at h ⊢
        cases hc : evalOperand st' c <;> simp only [hc] at h ⊢
        rename_i w v
        cases w <;> simp only at h ⊢
        cases hb : findBlock fn (if (v == 1#1) = true then tL else eL) <;> simp only [hb] at h ⊢
        exact execBlockBy_mono hR fn k k' _ _ hk' h
      | switch w sc dl cs =>
        simp only [hT] at h ⊢
        cases hc : evalOperand st' sc <;> simp only [hc] at h ⊢
        rename_i ws sv
        by_cases hw : ws = w
        · subst hw
          simp only [dite_true] at h ⊢
          split
          · rfl
          · rename_i nx hb; simp only [hb] at h; exact execBlockBy_mono hR fn k k' _ _ hk' h
        · simp only [hw, dite_false]
      | ret r => cases r <;> rfl
      | unreachable => rfl

/-- `runCallWith` with more fuel extends `runCallWith` with less. -/
theorem runCallWith_mono (m : LLVMModule) : ∀ n n', n ≤ n' → CallExt (runCallWith m n) (runCallWith m n')
  | 0, n', _ => by
    intro st d cc t c a h
    dsimp only at h ⊢
    cases n' with
    | zero => rfl
    | succ k =>
      unfold runCallWith at h ⊢
      split <;> rename_i hc
      · rfl
      · simp only [hc] at h ⊢
        split
        · rfl
        · rename_i hi; rw [hi] at h; exact absurd rfl h
  | n + 1, 0, hn => absurd hn (by omega)
  | n + 1, n' + 1, hn => by
    intro st d cc t c a h
    dsimp only at h ⊢
    unfold runCallWith at h ⊢
    split
    · rfl
    · rename_i hc; simp only [hc] at h ⊢
      split
      · rfl
      · rename_i hi; simp only [hi] at h ⊢
        split
        · rename_i fn hf; simp only [hf] at h ⊢
          split
          · rfl
          · rename_i hcc; simp only [hcc] at h ⊢
            split
            · rfl
            · rename_i entry rest hbl; simp only [hbl] at h ⊢
              split
              · rfl
              · rename_i cst hba; simp only [hba] at h ⊢
                have hne : execBlockBy (runCallWith m n) fn (n + 1) cst entry ≠ .outOfFuel := by
                  intro he; rw [he] at h; exact h rfl
                rw [execBlockBy_mono (runCallWith_mono m n n' (by omega)) fn (n + 1) (n' + 1) cst entry
                  (by omega) hne]
        · rfl

/-- **Fuel monotonicity of `execFn`.** -/
theorem execFn_mono (m : LLVMModule) (fn : LLVMFn) (args : List LLVMVal) {n n' : Nat} (hn : n ≤ n')
    (h : execFn m fn args n ≠ .outOfFuel) : execFn m fn args n' = execFn m fn args n := by
  unfold execFn at h ⊢
  split
  · rfl
  · rename_i hg; simp only [hg] at h ⊢
    split
    · rfl
    · rename_i entry rest hb; simp only [hb] at h ⊢
      split
      · rfl
      · rename_i st hba; simp only [hba] at h ⊢
        unfold execBlock at h ⊢
        have hne : execBlockBy (runCallWith m n) fn n st entry ≠ .outOfFuel := by
          intro he; rw [he] at h; exact h rfl
        rw [execBlockBy_mono (runCallWith_mono m n n' hn) fn n n' st entry hn hne]

end LeanNative.Proofs.Lowering.LowerSim
