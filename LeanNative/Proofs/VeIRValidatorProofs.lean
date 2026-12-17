import LeanNative.Backend.TargetIR
import LeanNative.Backend.LLVMAst
import LeanNative.Backend.VeIRValidator

/-!
# `VeIR` Leaf LLVM Validator Bisimulation & Translation-Validation Proofs (`LeanNative.Proofs.VeIRValidatorProofs`)

Kernel-checked theorems (`0 sorryAx`, `0 native_decide`, `0 trustCompiler`) establishing:
1. Instruction-level agreement between `VeIRValidator.stepVeIRInstr` and `LLVMAst.stepInstr`
   for 64-bit leaf SSA instructions (`veir64_add_agrees_llvmAst`, `veir64_xor_agrees_llvmAst`,
   `veir64_shl_inrange_agrees_llvmAst`, `veir64_shl_overshift_agrees_llvmAst`, and
   `veir64_shl_poison_lhs_agrees_llvmAst` proving poison-operand shifts yield `.poison` rather than UB).
2. Symbolic kernel-checked leaf `LLVMFn` equivalence (`veir_xorDirect_refines_xorViaArith`) across all
   `2^128` 64-bit input pairs `(a, b : BitVec 64)`.
3. Two-sided poison mutant refutation (`veir_unmaskedShiftMutant_not_refines`): proves an unmasked
   `shl i64` mutant introduces LLVM `poison` on `b = 64#64` and fails `VeIRLeafRefines2`!
-/

namespace LeanNative.Proofs

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.VeIRValidator

/-- Registers `r` agree between `VeIREnv` and `LLVMAst.ExecState` at width `.i64`. -/
def RegAgrees64 (venv : VeIREnv) (st : ExecState) (r : RegName) : Prop :=
  (lookupVeIR? venv r = some .poison ∧ (lookupReg st r).getD .poison = .poison) ∨
  ∃ bv : BitVec 64,
    lookupVeIR? venv r = some (.bits .i64 bv) ∧
    (lookupReg st r).getD .poison = .bits .i64 bv

private theorem clampWidth_i64 (x : BitVec 64) : clampWidth .i64 x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

theorem veir64_add_agrees_llvmAst (mod_ : LLVMModule) (fuel : Nat) (st : ExecState)
    (dst ra rb : RegName) (a b : BitVec 64)
    (ha : lookupReg st ra = some (.bits .i64 a))
    (hb : lookupReg st rb = some (.bits .i64 b)) :
    let venv : VeIREnv := [(ra, .bits .i64 a), (rb, .bits .i64 b)]
    let ins : LLVMInstr := .add dst .none .i64 (.reg ra) (.reg rb)
    (∃ venv', stepVeIRInstr venv ins = some venv' ∧ lookupVeIR? venv' dst = some (.bits .i64 (a + b))) ∧
    (∃ st', stepInstr mod_ fuel st ins = .inr st' ∧ lookupReg st' dst = some (.bits .i64 (a + b))) := by
  intro venv ins
  refine ⟨⟨bindVeIR venv dst (.bits .i64 (a + b)), ?_, by simp [lookupVeIR?, bindVeIR]⟩,
          ⟨bindReg st dst (.bits .i64 (a + b)), ?_, by simp [lookupReg, bindReg]⟩⟩
  · by_cases hEq : rb == ra
    · have hSame : rb = ra := eq_of_beq hEq
      subst hSame
      rw [ha] at hb; injection hb with e; injection e with _ eb
      subst eb
      simp [venv, ins, stepVeIRInstr, evalVeIROperand, lookupVeIR?, clampWidth_i64, IntWidth.bits]
    · have hNe : (ra == rb) = false := by
        cases h : ra == rb
        · rfl
        · exfalso; exact hEq (beq_iff_eq.mpr (eq_of_beq h).symm)
      simp [venv, ins, stepVeIRInstr, evalVeIROperand, lookupVeIR?, hNe, clampWidth_i64, IntWidth.bits]
  · simp [ins, stepInstr, stepInstrBy, evalOperand, ha, hb, binResult, flagsOverflow, bindReg]
    rfl

theorem veir64_xor_agrees_llvmAst (mod_ : LLVMModule) (fuel : Nat) (st : ExecState)
    (dst ra rb : RegName) (a b : BitVec 64)
    (ha : lookupReg st ra = some (.bits .i64 a))
    (hb : lookupReg st rb = some (.bits .i64 b)) :
    let venv : VeIREnv := [(ra, .bits .i64 a), (rb, .bits .i64 b)]
    let ins : LLVMInstr := .xor dst .i64 (.reg ra) (.reg rb)
    (∃ venv', stepVeIRInstr venv ins = some venv' ∧ lookupVeIR? venv' dst = some (.bits .i64 (a ^^^ b))) ∧
    (∃ st', stepInstr mod_ fuel st ins = .inr st' ∧ lookupReg st' dst = some (.bits .i64 (a ^^^ b))) := by
  intro venv ins
  refine ⟨⟨bindVeIR venv dst (.bits .i64 (a ^^^ b)), ?_, by simp [lookupVeIR?, bindVeIR]⟩,
          ⟨bindReg st dst (.bits .i64 (a ^^^ b)), ?_, by simp [lookupReg, bindReg]⟩⟩
  · by_cases hEq : rb == ra
    · have hSame : rb = ra := eq_of_beq hEq
      subst hSame
      rw [ha] at hb; injection hb with e; injection e with _ eb
      subst eb
      simp [venv, ins, stepVeIRInstr, evalVeIROperand, lookupVeIR?, clampWidth_i64, IntWidth.bits]
    · have hNe : (ra == rb) = false := by
        cases h : ra == rb
        · rfl
        · exfalso; exact hEq (beq_iff_eq.mpr (eq_of_beq h).symm)
      simp [venv, ins, stepVeIRInstr, evalVeIROperand, lookupVeIR?, hNe, clampWidth_i64, IntWidth.bits]
  · simp [ins, stepInstr, stepInstrBy, evalOperand, ha, hb, binResult, flagsOverflow, bindReg]
    rfl

theorem veir64_shl_inrange_agrees_llvmAst (mod_ : LLVMModule) (fuel : Nat) (st : ExecState)
    (dst ra rb : RegName) (a b : BitVec 64)
    (hNeReg : ra ≠ rb)
    (hbIn : b.toNat < 64)
    (ha : lookupReg st ra = some (.bits .i64 a))
    (hb : lookupReg st rb = some (.bits .i64 b)) :
    let venv : VeIREnv := [(ra, .bits .i64 a), (rb, .bits .i64 b)]
    let ins : LLVMInstr := .shl dst .none .i64 (.reg ra) (.reg rb)
    (∃ venv', stepVeIRInstr venv ins = some venv' ∧ lookupVeIR? venv' dst = some (.bits .i64 (a <<< b))) ∧
    (∃ st', stepInstr mod_ fuel st ins = .inr st' ∧ lookupReg st' dst = some (.bits .i64 (a <<< b))) := by
  intro venv ins
  have hNe : (ra == rb) = false := beq_false_of_ne hNeReg
  have hUlt : b.ult 64#64 = true := by simp [BitVec.ult]; omega
  have hNotLe : ¬ (64 ≤ b.toNat) := by omega
  refine ⟨⟨bindVeIR venv dst (.bits .i64 (a <<< b)), ?_, by simp [lookupVeIR?, bindVeIR]⟩,
          ⟨bindReg st dst (.bits .i64 (a <<< b)), ?_, by simp [lookupReg, bindReg]⟩⟩
  · simp [venv, ins, stepVeIRInstr, evalVeIROperand, lookupVeIR?, hNe, clampWidth_i64, widthBound64, IntWidth.bits, hUlt]
  · simp [ins, stepInstr, stepInstrBy, evalOperand, ha, hb, shiftResult, IntWidth.bits, hNotLe, flagsOverflow, bindReg]
    rfl

theorem veir64_shl_overshift_agrees_llvmAst (mod_ : LLVMModule) (fuel : Nat) (st : ExecState)
    (dst ra rb : RegName) (a b : BitVec 64)
    (hNeReg : ra ≠ rb)
    (hbOver : 64 ≤ b.toNat)
    (ha : lookupReg st ra = some (.bits .i64 a))
    (hb : lookupReg st rb = some (.bits .i64 b)) :
    let venv : VeIREnv := [(ra, .bits .i64 a), (rb, .bits .i64 b)]
    let ins : LLVMInstr := .shl dst .none .i64 (.reg ra) (.reg rb)
    (∃ venv', stepVeIRInstr venv ins = some venv' ∧ lookupVeIR? venv' dst = some .poison) ∧
    (∃ st', stepInstr mod_ fuel st ins = .inr st' ∧ lookupReg st' dst = some .poison) := by
  intro venv ins
  have hNe : (ra == rb) = false := beq_false_of_ne hNeReg
  have hUlt : b.ult 64#64 = false := by simp [BitVec.ult]; omega
  refine ⟨⟨bindVeIR venv dst .poison, ?_, by simp [lookupVeIR?, bindVeIR]⟩,
          ⟨bindReg st dst .poison, ?_, by simp [lookupReg, bindReg]⟩⟩
  · simp [venv, ins, stepVeIRInstr, evalVeIROperand, lookupVeIR?, hNe, clampWidth_i64, widthBound64, IntWidth.bits, hUlt]
  · simp [ins, stepInstr, stepInstrBy, evalOperand, ha, hb, shiftResult, IntWidth.bits, hbOver, bindReg]

theorem veir64_shl_poison_lhs_agrees_llvmAst (mod_ : LLVMModule) (fuel : Nat) (st : ExecState)
    (dst ra rb : RegName) (b : BitVec 64)
    (hNeReg : ra ≠ rb)
    (ha : lookupReg st ra = some .poison)
    (hb : lookupReg st rb = some (.bits .i64 b)) :
    let venv : VeIREnv := [(ra, .poison), (rb, .bits .i64 b)]
    let ins : LLVMInstr := .shl dst .none .i64 (.reg ra) (.reg rb)
    (∃ venv', stepVeIRInstr venv ins = some venv' ∧ lookupVeIR? venv' dst = some .poison) ∧
    (∃ st', stepInstr mod_ fuel st ins = .inr st' ∧ lookupReg st' dst = some .poison) := by
  intro venv ins
  have hNe : (ra == rb) = false := beq_false_of_ne hNeReg
  refine ⟨⟨bindVeIR venv dst .poison, ?_, by simp [lookupVeIR?, bindVeIR]⟩,
          ⟨bindReg st dst .poison, ?_, by simp [lookupReg, bindReg]⟩⟩
  · simp [venv, ins, stepVeIRInstr, evalVeIROperand, lookupVeIR?, hNe, clampWidth_i64, IntWidth.bits]
  · simp [ins, stepInstr, stepInstrBy, evalOperand, ha, hb, shiftResult, bindReg]

/-! ## Symbolic Kernel-Checked Leaf `LLVMFn` Equivalence & Two-Sided Overshift-Poison Mutant -/

theorem or_add_and (a b : Nat) : a ||| b = (a ^^^ b) + (a &&& b) := by
  have hg : ∀ (x y p q : Nat), p < 2 → q < 2 →
      (2*x + p) ||| (2*y + q) = 2*(x ||| y) + (p ||| q) := by
    intro x y p q hp hq
    have h3 : (p ||| q) < 2 := by
      have := Nat.or_lt_two_pow (n := 1) hp hq; simpa using this
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      have h1 : (2*x + p) % 2 = p % 2 := by omega
      have h2 : (2*y + q) % 2 = q % 2 := by omega
      have h4 : (2*(x|||y) + (p|||q)) % 2 = (p|||q) % 2 := by omega
      have h5 : (p|||q) % 2 = p % 2 ||| q % 2 := Nat.or_mod_two
      have hpq : (2*x + p ||| 2*y + q) % 2 = (p ||| q) % 2 := by
        rw [Nat.or_mod_two, h1, h2, ← h5]
      rw [Nat.testBit_zero, Nat.testBit_zero, hpq, h4]
    | succ k =>
      have h1 : (2*x + p)/2 = x := by omega
      have h2 : (2*y + q)/2 = y := by omega
      have h4 : (2*(x|||y) + (p|||q))/2 = x|||y := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.or_div_two, h1, h2, h4]
  have hx : ∀ (x y p q : Nat), p < 2 → q < 2 →
      (2*x + p) ^^^ (2*y + q) = 2*(x ^^^ y) + (p ^^^ q) := by
    intro x y p q hp hq
    have h3 : (p ^^^ q) < 2 := by
      have := Nat.xor_lt_two_pow (n := 1) hp hq; simpa using this
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      have h1 : (2*x + p) % 2 = p % 2 := by omega
      have h2 : (2*y + q) % 2 = q % 2 := by omega
      have h4 : (2*(x^^^y) + (p^^^q)) % 2 = (p^^^q) % 2 := by omega
      have h5 : (p^^^q) % 2 = p % 2 ^^^ q % 2 := by simpa using Nat.xor_mod_two_pow (a := p) (b := q) (n := 1)
      have hpq : (2*x + p ^^^ 2*y + q) % 2 = (p ^^^ q) % 2 := by
        have h6 : (2*x + p ^^^ 2*y + q) % 2 = ((2*x + p) % 2 ^^^ (2*y + q) % 2) := by
          simpa using Nat.xor_mod_two_pow (a := 2*x + p) (b := 2*y + q) (n := 1)
        rw [h6, h1, h2, ← h5]
      rw [Nat.testBit_zero, Nat.testBit_zero, hpq, h4]
    | succ k =>
      have h1 : (2*x + p)/2 = x := by omega
      have h2 : (2*y + q)/2 = y := by omega
      have h4 : (2*(x^^^y) + (p^^^q))/2 = x^^^y := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.xor_div_two, h1, h2, h4]
  have ha : ∀ (x y p q : Nat), p < 2 → q < 2 →
      (2*x + p) &&& (2*y + q) = 2*(x &&& y) + (p &&& q) := by
    intro x y p q hp hq
    have h3 : (p &&& q) < 2 := by
      have := Nat.and_lt_two_pow p (n := 1) hq; simpa using this
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      have h1 : (2*x + p) % 2 = p % 2 := by omega
      have h2 : (2*y + q) % 2 = q % 2 := by omega
      have h4 : (2*(x&&&y) + (p&&&q)) % 2 = (p&&&q) % 2 := by omega
      have h5 : (p&&&q) % 2 = p % 2 &&& q % 2 := by simpa using Nat.and_mod_two_pow (a := p) (b := q) (n := 1)
      have hpq : (2*x + p &&& 2*y + q) % 2 = (p &&& q) % 2 := by
        have h6 : (2*x + p &&& 2*y + q) % 2 = ((2*x + p) % 2 &&& (2*y + q) % 2) := by
          simpa using Nat.and_mod_two_pow (a := 2*x + p) (b := 2*y + q) (n := 1)
        rw [h6, h1, h2, ← h5]
      rw [Nat.testBit_zero, Nat.testBit_zero, hpq, h4]
    | succ k =>
      have h1 : (2*x + p)/2 = x := by omega
      have h2 : (2*y + q)/2 = y := by omega
      have h4 : (2*(x&&&y) + (p&&&q))/2 = x&&&y := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.and_div_two, h1, h2, h4]
  have hmain : ∀ s a b : Nat, a + b = s → a ||| b = (a ^^^ b) + (a &&& b) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro a b hs
      obtain rfl | ha0 := Nat.eq_zero_or_pos a
      · simp
      obtain rfl | hb0 := Nat.eq_zero_or_pos b
      · simp
      have hp : a % 2 < 2 := Nat.mod_lt a (by decide)
      have hq : b % 2 < 2 := Nat.mod_lt b (by decide)
      have hsum : a/2 + b/2 < s := by omega
      have ih' := ih (a/2 + b/2) hsum (a/2) (b/2) rfl
      have hpq : (a%2) ||| (b%2) = (a%2 ^^^ b%2) + (a%2 &&& b%2) := by
        rcases Nat.mod_two_eq_zero_or_one a with h1|h1 <;> rcases Nat.mod_two_eq_zero_or_one b with h2|h2 <;>
          (rw [h1,h2]; decide)
      rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hg _ _ _ _ hp hq, ih', hx _ _ _ _ hp hq, ha _ _ _ _ hp hq, hpq]
      omega
  exact hmain (a+b) a b rfl


private theorem or_sub_and_eq_xor (a b : BitVec 64) :
    (a ||| b) - (a &&& b) = a ^^^ b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_xor]
  have ha := a.isLt
  have hb := b.isLt
  have hor : (a.toNat ||| b.toNat) < 2^64 := Nat.or_lt_two_pow ha hb
  have h1 := or_add_and a.toNat b.toNat
  have hxor : (a.toNat ^^^ b.toNat) < 2^64 := Nat.xor_lt_two_pow ha hb
  have hand : (a.toNat &&& b.toNat) < 2^64 := by
    have := Nat.and_le_right (m := a.toNat) (n := b.toNat); omega
  omega

/-- Reference leaf `LLVMFn`: `((a | b) - (a & b))` (arithmetic identity for bitwise XOR!). -/
def llvmXorViaArithFn : LLVMFn := {
  name := "xor_via_arith"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [
      .or_ "or_ab" .i64 (.reg "a") (.reg "b"),
      .and_ "and_ab" .i64 (.reg "a") (.reg "b"),
      .sub "res" .none .i64 (.reg "or_ab") (.reg "and_ab")
    ]
    term := .ret (some (.int .i64, .reg "res"))
  }]
}

/-- Optimized leaf `LLVMFn`: single `xor i64 %a, %b`. -/
def llvmXorDirectFn : LLVMFn := {
  name := "xor_direct"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [
      .xor "res" .i64 (.reg "a") (.reg "b")
    ]
    term := .ret (some (.int .i64, .reg "res"))
  }]
}

/-- `LeanNative.Proofs`-namespace alias for the poison-aware leaf LLVM refinement predicate. -/
abbrev VeIRLeafRefines2 := LeanNative.Backend.VeIRValidator.VeIRLeafRefines2

/-- Positive `VeIR` leaf LLVM translation-validation certificate proved for ALL `2^128` 64-bit pairs in the Lean kernel. -/
theorem veir_xorDirect_refines_xorViaArith :
    VeIRLeafRefines2 llvmXorViaArithFn llvmXorDirectFn := by
  intro a b
  have hRef : evalVeIRLeafFn llvmXorViaArithFn [a, b] = .ok (.bits .i64 ((a ||| b) - (a &&& b))) := by
    simp [llvmXorViaArithFn, evalVeIRLeafFn, bindVeIRParams, bindVeIR,
          evalVeIRInstrs, stepVeIRInstr, evalVeIROperand, lookupVeIR?, clampWidth_i64, IntWidth.bits]
  have hOpt : evalVeIRLeafFn llvmXorDirectFn [a, b] = .ok (.bits .i64 (a ^^^ b)) := by
    simp [llvmXorDirectFn, evalVeIRLeafFn, bindVeIRParams, bindVeIR,
          evalVeIRInstrs, stepVeIRInstr, evalVeIROperand, lookupVeIR?, clampWidth_i64, IntWidth.bits]
  rw [hRef, hOpt]
  dsimp only
  rw [or_sub_and_eq_xor]

/-- Safe shift leaf `LLVMFn` emitted by `LLVMLower.emitSafeShift`: masks shift amount by `63`. -/
def llvmMaskedShiftFn : LLVMFn := {
  name := "safe_shl64"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [
      .and_ "masked" .i64 (.reg "b") (.constInt .i64 63#64),
      .shl "res" .none .i64 (.reg "a") (.reg "masked")
    ]
    term := .ret (some (.int .i64, .reg "res"))
  }]
}

/-- Buggy unmasked shift mutant: omits `& 63`, producing LLVM `poison` whenever `b >= 64`! -/
def llvmUnmaskedShiftMutantFn : LLVMFn := {
  name := "unmasked_shl64_mutant"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [
      .shl "res" .none .i64 (.reg "a") (.reg "b")
    ]
    term := .ret (some (.int .i64, .reg "res"))
  }]
}

/-- Negative side (two-sided poison mutant): `llvmUnmaskedShiftMutantFn` produces `.ok .poison`
    on `(a = 1, b = 64)` whereas `llvmMaskedShiftFn` produces `.ok (.bits .i64 1)`, refuting `VeIRLeafRefines2`! -/
theorem veir_unmaskedShiftMutant_not_refines :
    ¬ VeIRLeafRefines2 llvmMaskedShiftFn llvmUnmaskedShiftMutantFn := by
  intro hRef
  have hAt := hRef 1#64 64#64
  have hSafe : evalVeIRLeafFn llvmMaskedShiftFn [1#64, 64#64] = .ok (.bits .i64 1#64) := by
    decide
  have hMut : evalVeIRLeafFn llvmUnmaskedShiftMutantFn [1#64, 64#64] = .ok .poison := by
    decide
  rw [hSafe] at hAt
  dsimp only at hAt
  rw [hMut] at hAt
  exact nomatch hAt

end LeanNative.Proofs
