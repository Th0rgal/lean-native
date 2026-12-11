import LeanNative.Proofs.Lowering.LowerSL

/-!
# Track B: guard conditions

`guard_sim` covers `constBool`, `wordEq`, `wordUlt` and `nonZero`. The instructions that
`lowerGuardCond` emits compute an `i1` that matches `evalGuard`. Only a fresh temporary is
allocated, and the invariant `EnvLL` is preserved. `evalGuard` clamps its operands, so this step
does not need `ArgsNorm`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

/-- Binding the next temporary keeps the invariant. -/
theorem EnvLL.bindTmp {st env σ} (lv : LLVMVal) (hE : EnvLL st env σ) :
    EnvLL { st with nextTmp := st.nextTmp + 1 } env (bindReg σ (tmpReg st.nextTmp) lv) := by
  intro x ty op h
  obtain ⟨v, h1, h2, h3, h4⟩ := hE x ty op h
  refine ⟨v, h1, ?_, h3, h4.mono (Nat.le_succ _)⟩
  rw [evalOperand_bindReg_old σ h4 (fun r hr => tmpReg_fresh hr)]
  exact h2

/-- The guard conditions handled here. -/
def gSimple : GuardCond → Bool
  | .constBool _ | .wordEq .. | .wordUlt .. | .nonZero .. => true
  | _ => false

theorem envWord {st env σ x s op} (hE : EnvLL st env σ) (hx : st.lookupVar? x = some (.scalar s, op)) :
    ∃ a, env.lookup? x = some (.word s a) ∧ evalOperand σ op = .bits (intWidthOfScalar s) (tr s a) := by
  obtain ⟨v, h1, h2, -, -⟩ := hE x _ _ hx
  obtain ⟨a, rfl, h⟩ := valLL_scalar h2
  exact ⟨a, h1, h⟩

theorem guard_sim {R st g cop ins st1 env h b σ} (hg : gSimple g = true)
    (hl : lowerGuardCond st g = some (cop, ins, st1)) (hE : EnvLL st env σ)
    (he : evalGuard g env h = some b) :
    ∃ σc, execInstrsBy R σ ins = .inr σc ∧ evalOperand σc cop = .bits .i1 (if b then 1#1 else 0#1) ∧
      EnvLL st1 env σc ∧ st1 = { st with nextTmp := st1.nextTmp } := by
  cases g
  case constBool c =>
    simp [lowerGuardCond] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    simp [evalGuard] at he; subst he
    exact ⟨σ, rfl, by cases c <;> rfl, hE, rfl⟩
  case wordEq s a b' =>
    cases ha : st.lookupVar? a with
    | none => simp [lowerGuardCond, ha] at hl
    | some pa =>
      cases hb : st.lookupVar? b' with
      | none => simp [lowerGuardCond, ha, hb] at hl
      | some pb =>
        obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
        simp [lowerGuardCond, ha, hb, LowerState.freshTmp] at hl
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hl
        obtain ⟨x, hx, hox⟩ := envWord hE ha
        obtain ⟨y, hy, hoy⟩ := envWord hE hb
        simp [evalGuard, hx, hy, clamp_beq] at he; subst he
        refine ⟨bindReg σ (tmpReg st.nextTmp) (.bits .i1 (if icmpEval .eq _ (tr s x) (tr s y) then 1#1 else 0#1)),
          by simp only [execInstrsBy]; rw [icmp_bits R σ _ .eq _ oa ob _ _ hox hoy], ?_,
          EnvLL.bindTmp _ hE, rfl⟩
        simp [evalOperand, lookupReg, bindReg, List.lookup, icmpEval]
  case wordUlt s a b' =>
    cases ha : st.lookupVar? a with
    | none => simp [lowerGuardCond, ha] at hl
    | some pa =>
      cases hb : st.lookupVar? b' with
      | none => simp [lowerGuardCond, ha, hb] at hl
      | some pb =>
        obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
        simp [lowerGuardCond, ha, hb, LowerState.freshTmp] at hl
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hl
        obtain ⟨x, hx, hox⟩ := envWord hE ha
        obtain ⟨y, hy, hoy⟩ := envWord hE hb
        simp [evalGuard, hx, hy, clamp_ult] at he; subst he
        refine ⟨bindReg σ (tmpReg st.nextTmp) (.bits .i1 (if icmpEval .ult _ (tr s x) (tr s y) then 1#1 else 0#1)),
          by simp only [execInstrsBy]; rw [icmp_bits R σ _ .ult _ oa ob _ _ hox hoy], ?_,
          EnvLL.bindTmp _ hE, rfl⟩
        simp [evalOperand, lookupReg, bindReg, List.lookup, icmpEval, BitVec.ult]
  case nonZero s a =>
    cases ha : st.lookupVar? a with
    | none => simp [lowerGuardCond, ha] at hl
    | some pa =>
      obtain ⟨tA, oa⟩ := pa
      simp [lowerGuardCond, ha, LowerState.freshTmp] at hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
      obtain ⟨x, hx, hox⟩ := envWord hE ha
      simp [evalGuard, hx, clamp_ne_zero] at he; subst he
      refine ⟨bindReg σ (tmpReg st.nextTmp) (.bits .i1 (if icmpEval .ne _ (tr s x) (0#_) then 1#1 else 0#1)),
        by simp only [execInstrsBy]; rw [icmp_bits R σ _ .ne _ oa _ _ (0#_) hox rfl], ?_,
        EnvLL.bindTmp _ hE, rfl⟩
      simp [evalOperand, lookupReg, bindReg, List.lookup, icmpEval]
  all_goals simp [gSimple] at hg

/-- Lowering a `gSimple` condition only advances the temporary counter. -/
theorem guard_struct {st g cop ins st1} (hg : gSimple g = true)
    (hl : lowerGuardCond st g = some (cop, ins, st1)) :
    st1 = { st with nextTmp := st1.nextTmp } ∧ st.nextTmp ≤ st1.nextTmp := by
  cases g
  case constBool c =>
    simp [lowerGuardCond] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact ⟨rfl, Nat.le_refl _⟩
  case wordEq s a b' =>
    cases ha : st.lookupVar? a with
    | none => simp [lowerGuardCond, ha] at hl
    | some pa =>
      cases hb : st.lookupVar? b' with
      | none => simp [lowerGuardCond, ha, hb] at hl
      | some pb =>
        obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
        simp [lowerGuardCond, ha, hb, LowerState.freshTmp] at hl
        obtain ⟨-, -, -, rfl⟩ := hl
        exact ⟨rfl, Nat.le_succ _⟩
  case wordUlt s a b' =>
    cases ha : st.lookupVar? a with
    | none => simp [lowerGuardCond, ha] at hl
    | some pa =>
      cases hb : st.lookupVar? b' with
      | none => simp [lowerGuardCond, ha, hb] at hl
      | some pb =>
        obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
        simp [lowerGuardCond, ha, hb, LowerState.freshTmp] at hl
        obtain ⟨-, -, -, rfl⟩ := hl
        exact ⟨rfl, Nat.le_succ _⟩
  case nonZero s a =>
    cases ha : st.lookupVar? a with
    | none => simp [lowerGuardCond, ha] at hl
    | some pa =>
      obtain ⟨tA, oa⟩ := pa
      simp [lowerGuardCond, ha, LowerState.freshTmp] at hl
      obtain ⟨-, -, -, rfl⟩ := hl
      exact ⟨rfl, Nat.le_succ _⟩
  all_goals simp [gSimple] at hg
