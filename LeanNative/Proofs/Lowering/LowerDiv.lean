import LeanNative.Proofs.Lowering.LowerOps

/-!
# Track B: guarded unsigned division and remainder

Lowering guards `udiv` and `urem` against a zero divisor. It emits `icmp eq b 0`, then selects a
safe divisor of `1`, divides, and selects the `LNIR0` fallback (`0` for `udiv`, `a` for `urem`).
`udiv_step` and `urem_step` prove the `OpStep` contract for both. `opOK` and `op_step` collect
every verified `letOp`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

theorem tr_zero_iff {s : ScalarTy} {b : BitVec 64} : tr s b = 0#(W s) ↔ s.clamp b = 0#64 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rw [tr_toNat] at this; apply BitVec.eq_of_toNat_eq; rw [clamp_toNat]; simpa using this
  · intro h; have := congrArg BitVec.toNat h
    rw [clamp_toNat] at this; apply BitVec.eq_of_toNat_eq; rw [tr_toNat]; simpa using this

theorem ev_frame {n op} (hop : OpOld n op) (σ : ExecState) (m : Nat) (v : LLVMVal) (hm : n ≤ m) :
    evalOperand (bindReg σ (tmpReg m) v) op = evalOperand σ op :=
  evalOperand_bindReg_old σ hop (fun r hr => tmpReg_fresh (hr.mono hm))

theorem ev_self (σ : ExecState) (r : RegName) (v : LLVMVal) : evalOperand (bindReg σ r v) (.reg r) = v := by
  simp [evalOperand, lookupReg, bindReg]

theorem ev_tmp_ne (σ : ExecState) (m k : Nat) (v : LLVMVal) (h : m ≠ k) :
    evalOperand (bindReg σ (tmpReg m) v) (.reg (tmpReg k)) = evalOperand σ (.reg (tmpReg k)) := by
  have : tmpReg k ≠ tmpReg m := fun e => h (tmpReg_inj e).symm
  have e : (tmpReg k == tmpReg m) = false := beq_eq_false_iff_ne.2 this
  simp [evalOperand, lookupReg, bindReg, List.lookup, e]

theorem evT_old {n op} (hop : OpOld n op) (σ : ExecState) (w : IntWidth) :
    evalTypedOperand σ (.int w) op = evalOperand σ op := by
  rcases hop with ⟨r, rfl, -⟩ | ⟨w', b, rfl⟩ <;> rfl

theorem evT_reg (σ : ExecState) (ty : LLVMType) (r : RegName) :
    evalTypedOperand σ ty (.reg r) = evalOperand σ (.reg r) := rfl

theorem urem_step {st d ty s a b ins st1}
    (hl : lowerPrimOp st d ty (.urem s) [a, b] = some (ins, st1)) : OpStep st st1 d (.urem s) [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      simp [lowerPrimOp, ha, hb, emitSafeDivRem, LowerState.freshTmp] at hl
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
      refine ⟨Nat.le_add_right _ 4, rfl, rfl, rfl, rfl, ?_⟩
      intro R env σ h vals v hE hargs hev
      obtain ⟨a', hea, hA⟩ := envWord hE ha
      obtain ⟨b', heb, hB⟩ := envWord hE hb
      obtain ⟨-, -, -, -, hoa⟩ := hE a _ _ ha
      obtain ⟨-, -, -, -, hob⟩ := hE b _ _ hb
      simp [hea, heb] at hargs; subst hargs
      simp [evalPrimOp] at hev; subst hev
      have h0 := icmp_bits R σ (tmpReg st.nextTmp) .eq (intWidthOfScalar s) ob (.constInt (intWidthOfScalar s) 0#_) (tr s b') 0#_ hB rfl
      have hn1 : st.nextTmp ≤ st.nextTmp + 1 := by omega
      have hn2 : st.nextTmp ≤ st.nextTmp + 1 + 1 := by omega
      have hn3 : st.nextTmp ≤ st.nextTmp + 1 + 1 + 1 := by omega
      have hfr : ∀ (L1 L2 L3 L4 : LLVMVal) op, OpOld st.nextTmp op →
          evalOperand (bindReg (bindReg (bindReg (bindReg σ (tmpReg st.nextTmp) L1) (tmpReg (st.nextTmp + 1)) L2)
            (tmpReg (st.nextTmp + 1 + 1)) L3) (tmpReg (st.nextTmp + 1 + 1 + 1)) L4) op = evalOperand σ op := by
        intro L1 L2 L3 L4 op hop
        rw [ev_frame hop _ _ _ hn3, ev_frame hop _ _ _ hn2, ev_frame hop _ _ _ hn1, ev_frame hop _ _ _ (Nat.le_refl _)]
      have hne10 : st.nextTmp + 1 ≠ st.nextTmp := by omega
      have hne20 : st.nextTmp + 1 + 1 ≠ st.nextTmp := by omega
      have hne21 : st.nextTmp + 1 + 1 ≠ st.nextTmp + 1 := by omega
      have hnorm : ValNorm (Val.word s (if s.clamp b' = 0#64 then s.clamp a' else s.clamp (s.clamp a' % s.clamp b'))) := by
        simp only [ValNorm]; split <;> simp [clamp_idem]
      by_cases hz : tr s b' = 0#(W s)
      · have hc : icmpEval .eq (intWidthOfScalar s) (tr s b') 0#_ = true := by simp [icmpEval, hz]
        rw [hc] at h0
        have hz' := tr_zero_iff.1 hz
        refine ⟨bindReg (bindReg (bindReg (bindReg σ (tmpReg st.nextTmp) (.bits .i1 1#1))
            (tmpReg (st.nextTmp + 1)) (.bits (intWidthOfScalar s) 1#_)) (tmpReg (st.nextTmp + 1 + 1))
            (.bits (intWidthOfScalar s) (tr s a' % 1#_))) (tmpReg (st.nextTmp + 1 + 1 + 1))
            (.bits (intWidthOfScalar s) (tr s a')), ?_,
          EnvLL.bindNew (n := st.nextTmp + 1 + 1 + 1 + 1) hE (by omega)
          (Or.inr ⟨st.nextTmp + 1 + 1 + 1, by omega, rfl⟩) (fun op hop => hfr _ _ _ _ op hop) ?_ hnorm⟩
        · simp only [execInstrsBy, h0, ite_true]
          simp only [stepInstrBy, ev_self, evT_old hoa, evT_old hob, ev_frame hoa _ _ _ hn1, ev_frame hoa _ _ _ hn2,
            ev_frame hoa _ _ _ (Nat.le_refl _), ev_tmp_ne _ _ _ _ hne10, ev_tmp_ne _ _ _ _ hne20,
            ev_tmp_ne _ _ _ _ hne21, hA]
          have e1 : evalTypedOperand (bindReg σ (tmpReg st.nextTmp) (LLVMVal.bits IntWidth.i1 (if True then 1#1 else 0#1)))
              (LLVMType.int (intWidthOfScalar s)) (Operand.constInt (intWidthOfScalar s) 1#(intWidthOfScalar s).bits) =
              .bits (intWidthOfScalar s) 1#_ := rfl
          simp only [ite_true, beq_self_eq_true, e1, ev_self, ev_frame hoa _ _ _ hn1, ev_frame hoa _ _ _ (Nat.le_refl _),
            ev_tmp_ne _ _ _ _ hne10, ev_tmp_ne _ _ _ _ hne20, hA]
          have hW : (1#(intWidthOfScalar s).bits == 0#_) = false := by
            apply beq_eq_false_iff_ne.2; intro e
            have h1 := congrArg BitVec.toNat e
            have h2 : 1 < 2 ^ W s := Nat.one_lt_two_pow (by have := W_pos s; omega)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt h2] at h1
            exact absurd h1 (by decide)
          simp [divOrRem, hW, ev_self, ev_tmp_ne _ _ _ _ hne10, ev_tmp_ne _ _ _ _ hne20, ev_tmp_ne _ _ _ _ hne21,
            ev_frame hoa _ _ _ hn2, ev_frame hoa _ _ _ hn1, ev_frame hoa _ _ _ (Nat.le_refl _), hA]
        · simp only [ev_self, hz', ite_true]
          exact valLL_word.2 (by rw [tr_clamp])
      · have hc : icmpEval .eq (intWidthOfScalar s) (tr s b') 0#_ = false := by simp [icmpEval, hz]
        rw [hc] at h0
        have hz' : ¬ s.clamp b' = 0#64 := fun e => hz (tr_zero_iff.2 e)
        have hW : (tr s b' == 0#_) = false := beq_eq_false_iff_ne.2 hz
        refine ⟨bindReg (bindReg (bindReg (bindReg σ (tmpReg st.nextTmp) (.bits .i1 0#1))
            (tmpReg (st.nextTmp + 1)) (.bits (intWidthOfScalar s) (tr s b'))) (tmpReg (st.nextTmp + 1 + 1))
            (.bits (intWidthOfScalar s) (tr s a' % tr s b'))) (tmpReg (st.nextTmp + 1 + 1 + 1))
            (.bits (intWidthOfScalar s) (tr s a' % tr s b')), ?_,
          EnvLL.bindNew (n := st.nextTmp + 1 + 1 + 1 + 1) hE (by omega)
          (Or.inr ⟨st.nextTmp + 1 + 1 + 1, by omega, rfl⟩) (fun op hop => hfr _ _ _ _ op hop) ?_ hnorm⟩
        · simp only [execInstrsBy, h0]
          simp only [stepInstrBy, ev_self, evT_old hoa, evT_old hob, evT_reg, ev_frame hob _ _ _ (Nat.le_refl _), hB]
          simp [divOrRem, hW, ev_self, evT_reg, ev_tmp_ne _ _ _ _ hne10, ev_tmp_ne _ _ _ _ hne20,
            ev_tmp_ne _ _ _ _ hne21, ev_frame hoa _ _ _ hn1, ev_frame hoa _ _ _ (Nat.le_refl _), hA]
        · simp only [ev_self, hz', ite_false]
          exact valLL_word.2 (by rw [tr_umod])

theorem udiv_step {st d ty s a b ins st1}
    (hl : lowerPrimOp st d ty (.udiv s) [a, b] = some (ins, st1)) : OpStep st st1 d (.udiv s) [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      simp [lowerPrimOp, ha, hb, emitSafeDivRem, LowerState.freshTmp] at hl
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
      refine ⟨Nat.le_add_right _ 4, rfl, rfl, rfl, rfl, ?_⟩
      intro R env σ h vals v hE hargs hev
      obtain ⟨a', hea, hA⟩ := envWord hE ha
      obtain ⟨b', heb, hB⟩ := envWord hE hb
      obtain ⟨-, -, -, -, hoa⟩ := hE a _ _ ha
      obtain ⟨-, -, -, -, hob⟩ := hE b _ _ hb
      simp [hea, heb] at hargs; subst hargs
      simp [evalPrimOp] at hev; subst hev
      have h0 := icmp_bits R σ (tmpReg st.nextTmp) .eq (intWidthOfScalar s) ob (.constInt (intWidthOfScalar s) 0#_) (tr s b') 0#_ hB rfl
      have hn1 : st.nextTmp ≤ st.nextTmp + 1 := by omega
      have hn2 : st.nextTmp ≤ st.nextTmp + 1 + 1 := by omega
      have hn3 : st.nextTmp ≤ st.nextTmp + 1 + 1 + 1 := by omega
      have hfr : ∀ (L1 L2 L3 L4 : LLVMVal) op, OpOld st.nextTmp op →
          evalOperand (bindReg (bindReg (bindReg (bindReg σ (tmpReg st.nextTmp) L1) (tmpReg (st.nextTmp + 1)) L2)
            (tmpReg (st.nextTmp + 1 + 1)) L3) (tmpReg (st.nextTmp + 1 + 1 + 1)) L4) op = evalOperand σ op := by
        intro L1 L2 L3 L4 op hop
        rw [ev_frame hop _ _ _ hn3, ev_frame hop _ _ _ hn2, ev_frame hop _ _ _ hn1, ev_frame hop _ _ _ (Nat.le_refl _)]
      have hne10 : st.nextTmp + 1 ≠ st.nextTmp := by omega
      have hne20 : st.nextTmp + 1 + 1 ≠ st.nextTmp := by omega
      have hne21 : st.nextTmp + 1 + 1 ≠ st.nextTmp + 1 := by omega
      have hnorm : ValNorm (Val.word s (if s.clamp b' = 0#64 then 0#64 else s.clamp (s.clamp a' / s.clamp b'))) := by
        simp only [ValNorm]; split
        · simp [ScalarTy.clamp]
        · exact clamp_idem _ _
      by_cases hz : tr s b' = 0#(W s)
      · have hc : icmpEval .eq (intWidthOfScalar s) (tr s b') 0#_ = true := by simp [icmpEval, hz]
        rw [hc] at h0
        have hz' := tr_zero_iff.1 hz
        refine ⟨bindReg (bindReg (bindReg (bindReg σ (tmpReg st.nextTmp) (.bits .i1 1#1))
            (tmpReg (st.nextTmp + 1)) (.bits (intWidthOfScalar s) 1#_)) (tmpReg (st.nextTmp + 1 + 1))
            (.bits (intWidthOfScalar s) (tr s a' / 1#_))) (tmpReg (st.nextTmp + 1 + 1 + 1))
            (.bits (intWidthOfScalar s) 0#_), ?_,
          EnvLL.bindNew (n := st.nextTmp + 1 + 1 + 1 + 1) hE (by omega)
          (Or.inr ⟨st.nextTmp + 1 + 1 + 1, by omega, rfl⟩) (fun op hop => hfr _ _ _ _ op hop) ?_ hnorm⟩
        · simp only [execInstrsBy, h0, ite_true]
          simp only [stepInstrBy, ev_self, evT_old hoa, evT_old hob, ev_frame hoa _ _ _ hn1, ev_frame hoa _ _ _ hn2,
            ev_frame hoa _ _ _ (Nat.le_refl _), ev_tmp_ne _ _ _ _ hne10, ev_tmp_ne _ _ _ _ hne20,
            ev_tmp_ne _ _ _ _ hne21, hA]
          have e1 : evalTypedOperand (bindReg σ (tmpReg st.nextTmp) (LLVMVal.bits IntWidth.i1 (if True then 1#1 else 0#1)))
              (LLVMType.int (intWidthOfScalar s)) (Operand.constInt (intWidthOfScalar s) 1#(intWidthOfScalar s).bits) =
              .bits (intWidthOfScalar s) 1#_ := rfl
          simp only [ite_true, beq_self_eq_true, e1, ev_self, ev_frame hoa _ _ _ hn1, ev_frame hoa _ _ _ (Nat.le_refl _),
            ev_tmp_ne _ _ _ _ hne10, ev_tmp_ne _ _ _ _ hne20, hA]
          have hW : (1#(intWidthOfScalar s).bits == 0#_) = false := by
            apply beq_eq_false_iff_ne.2; intro e
            have h1 := congrArg BitVec.toNat e
            have h2 : 1 < 2 ^ W s := Nat.one_lt_two_pow (by have := W_pos s; omega)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt h2] at h1
            exact absurd h1 (by decide)
          simp [divOrRem, hW, ev_self, ev_tmp_ne _ _ _ _ hne10, ev_tmp_ne _ _ _ _ hne20, ev_tmp_ne _ _ _ _ hne21,
            ev_frame hoa _ _ _ hn2, ev_frame hoa _ _ _ hn1, ev_frame hoa _ _ _ (Nat.le_refl _), hA]
          rfl
        · simp only [ev_self, hz', ite_true]
          exact valLL_word.2 (by rw [show tr s 0#64 = 0#_ from BitVec.eq_of_toNat_eq (by simp [tr_toNat])])
      · have hc : icmpEval .eq (intWidthOfScalar s) (tr s b') 0#_ = false := by simp [icmpEval, hz]
        rw [hc] at h0
        have hz' : ¬ s.clamp b' = 0#64 := fun e => hz (tr_zero_iff.2 e)
        have hW : (tr s b' == 0#_) = false := beq_eq_false_iff_ne.2 hz
        refine ⟨bindReg (bindReg (bindReg (bindReg σ (tmpReg st.nextTmp) (.bits .i1 0#1))
            (tmpReg (st.nextTmp + 1)) (.bits (intWidthOfScalar s) (tr s b'))) (tmpReg (st.nextTmp + 1 + 1))
            (.bits (intWidthOfScalar s) (tr s a' / tr s b'))) (tmpReg (st.nextTmp + 1 + 1 + 1))
            (.bits (intWidthOfScalar s) (tr s a' / tr s b')), ?_,
          EnvLL.bindNew (n := st.nextTmp + 1 + 1 + 1 + 1) hE (by omega)
          (Or.inr ⟨st.nextTmp + 1 + 1 + 1, by omega, rfl⟩) (fun op hop => hfr _ _ _ _ op hop) ?_ hnorm⟩
        · simp only [execInstrsBy, h0]
          simp only [stepInstrBy, ev_self, evT_old hoa, evT_old hob, evT_reg, ev_frame hob _ _ _ (Nat.le_refl _), hB]
          simp [divOrRem, hW, ev_self, evT_reg, ev_tmp_ne _ _ _ _ hne10, ev_tmp_ne _ _ _ _ hne20,
            ev_tmp_ne _ _ _ _ hne21, ev_frame hoa _ _ _ hn1, ev_frame hoa _ _ _ (Nat.le_refl _), hA]
        · simp only [ev_self, hz', ite_false]
          exact valLL_word.2 (by rw [tr_udiv])

/-! ## The verified operations -/

/-- The `letOp`s whose lowering is proved: unsigned arithmetic and bitwise ops, `not`, `copy`,
    masked `shl`/`lshr`, guarded `udiv`/`urem`, `zext`, and `eq`/`ne`/`ult`/`ule` into `i1`. -/
def opOK (op : PrimOp) (args : List VarId) : Bool :=
  match op, args with
  | .not _, [_] | .copy, [_] | .zext _ _, [_] => true
  | .shl _, [_, _] | .lshr _, [_, _] | .udiv _, [_, _] | .urem _, [_, _] => true
  | .eq _, [_, _] | .ne _, [_, _] | .ult _, [_, _] | .ule _, [_, _] => true
  | op, [_, _] => isBin op
  | _, _ => false

theorem op_step {st d ty op args ins st1} (hok : opOK op args = true)
    (hl : lowerPrimOp st d ty op args = some (ins, st1)) : OpStep st st1 d op args ins := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  · cases op <;> simp [opOK] at hok
  · cases op <;> simp [opOK] at hok
    case not => exact not_step hl
    case copy => exact copy_step hl
    case zext => exact zext_step hl
  · cases op <;> simp [opOK, isBin] at hok
    case add | sub | mul | band | bor | bxor => exact bin_step rfl hl
    case shl => exact shl_step hl
    case lshr => exact lshr_step hl
    case udiv => exact udiv_step hl
    case urem => exact urem_step hl
    case eq => exact cmp_step (Or.inl ⟨rfl, rfl⟩) hl
    case ne => exact cmp_step (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl
    case ult => exact cmp_step (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hl
    case ule => exact cmp_step (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hl
  · cases op <;> simp [opOK] at hok

end LeanNative.Proofs.Lowering.LowerSim
