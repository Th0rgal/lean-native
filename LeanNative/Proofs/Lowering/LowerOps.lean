import LeanNative.Proofs.Lowering.LowerGuard

/-!
# Track B: one simulation interface for every verified `PrimOp`

`OpStep` bundles what the tree simulation needs from lowering one `letOp`. Structurally, the
temporary counter only grows and blocks and JPs are untouched. Semantically, the emitted
instructions run and re-establish `EnvLL` with the destination bound to the `evalPrimOp` result.
`op_step` proves `OpStep` for every op accepted by `opOK`.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

/-- The contract of one lowered `letOp`. -/
def OpStep (st st1 : LowerState) (d : VarId) (op : PrimOp) (args : List VarId) (ins : List LLVMInstr) : Prop :=
  st.nextTmp ≤ st1.nextTmp ∧ st1.blocks = st.blocks ∧ st1.allJps = st.allJps ∧
  ∀ (R : RunCall) env σ h vals v, EnvLL st env σ → args.mapM env.lookup? = some vals →
    evalPrimOp op vals h = some v → ∃ σ', execInstrsBy R σ ins = .inr σ' ∧ EnvLL st1 (env.bind d v) σ'

/-- Binding `d` to a register allocated below `n`, after instructions that only touch fresh
    registers. -/
theorem EnvLL.bindNew {st env σ σ' d ty v n r} (hE : EnvLL st env σ) (hn : st.nextTmp ≤ n)
    (hr : RegBelow n r) (hfr : ∀ op, OpOld st.nextTmp op → evalOperand σ' op = evalOperand σ op)
    (hv : ValLL ty v (evalOperand σ' (.reg r))) (hN : ValNorm v) :
    EnvLL (({ st with nextTmp := n } : LowerState).bindVar d ty (.reg r)) (env.bind d v) σ' := by
  intro x ty' op h
  rw [lookupVar_bindVar] at h
  by_cases hx : x = d
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v, by simp [lookup_bind, hx], hv, hN, Or.inl ⟨r, rfl, hr⟩⟩
  · simp only [hx, ite_false] at h
    obtain ⟨v', h1, h2, h3, h4⟩ := hE x ty' op h
    exact ⟨v', by simp [lookup_bind, hx, h1], by rw [hfr op h4]; exact h2, h3, h4.mono hn⟩

/-- Binding `d` to an existing old operand (`copy`). -/
theorem EnvLL.bindOld {st env σ d ty v op} (hE : EnvLL st env σ) (hv : ValLL ty v (evalOperand σ op))
    (hN : ValNorm v) (ho : OpOld st.nextTmp op) : EnvLL (st.bindVar d ty op) (env.bind d v) σ := by
  intro x ty' op' h
  rw [lookupVar_bindVar] at h
  by_cases hx : x = d
  · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v, by simp [lookup_bind, hx], hv, hN, ho⟩
  · simp only [hx, ite_false] at h
    obtain ⟨v', h1, h2, h3, h4⟩ := hE x ty' op' h
    exact ⟨v', by simp [lookup_bind, hx, h1], h2, h3, h4⟩

theorem bin_step {st d ty op a b ins st1} (hop : isBin op = true)
    (hl : lowerPrimOp st d ty op [a, b] = some (ins, st1)) : OpStep st st1 d op [a, b] ins := by
  obtain ⟨oa, ob, hla, hlb, rfl, rfl, rfl⟩ := lowerPrimOp_bin hop hl
  refine ⟨Nat.le_succ _, rfl, rfl, ?_⟩
  intro R env σ h vals v hE hargs hev
  obtain ⟨a', hea, hA⟩ := envWord hE hla
  obtain ⟨b', heb, hB⟩ := envWord hE hlb
  simp [hea, heb] at hargs; subst hargs
  obtain ⟨c, lv, hev', hstep, hvl⟩ := bin_sim (R := R) (dst := varReg d st.nextTmp) hop h hA hB
  rw [hev'] at hev; cases hev
  exact ⟨_, by simp [execInstrsBy, hstep], EnvLL.bindFresh hE hvl (bin_norm hop h hev')⟩

theorem not_step {st d ty s a ins st1}
    (hl : lowerPrimOp st d ty (.not s) [a] = some (ins, st1)) : OpStep st st1 d (.not s) [a] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    obtain ⟨tA, oa⟩ := pa
    simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hl
    refine ⟨Nat.le_succ _, rfl, rfl, ?_⟩
    intro R env σ h vals v hE hargs hev
    obtain ⟨a', hea, hA⟩ := envWord hE ha
    simp [hea] at hargs; subst hargs
    simp [evalPrimOp] at hev; subst hev
    refine ⟨_, by simp only [execInstrsBy, stepInstrBy, hA, evalOperand, binResult_bits]; rfl, ?_⟩
    refine EnvLL.bindFresh hE (valLL_word.2 ?_) (by simp [ValNorm, clamp_idem])
    rw [tr_not]; simp [binRes]

theorem copy_step {st d ty a ins st1}
    (hl : lowerPrimOp st d ty .copy [a] = some (ins, st1)) : OpStep st st1 d .copy [a] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    obtain ⟨tA, oa⟩ := pa
    simp [lowerPrimOp, ha] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine ⟨Nat.le_refl _, rfl, rfl, ?_⟩
    intro R env σ h vals v hE hargs hev
    obtain ⟨v', h1, h2, h3, h4⟩ := hE a _ _ ha
    simp [h1] at hargs; subst hargs
    simp [evalPrimOp] at hev
    obtain ⟨-, rfl⟩ := hev
    exact ⟨σ, rfl, EnvLL.bindOld hE h2 h3 h4⟩

/-! ## Masked shifts -/

theorem and_mod_pow (x m W : Nat) (hm : m < 2 ^ W) : (x % 2 ^ W) &&& m = x &&& m := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < W
  · simp [hi]
  · have : m.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 hi)))
    simp [this]
theorem shiftMask_toNat (s : ScalarTy) : s.shiftMask64.toNat = W s - 1 := by cases s <;> rfl
theorem Wm1_lt (s : ScalarTy) : W s - 1 < 2 ^ W s := by cases s <;> decide
theorem amt_toNat (s : ScalarTy) (b : BitVec 64) :
    (tr s b &&& BitVec.ofNat (W s) (W s - 1)).toNat = (b &&& s.shiftMask64).toNat := by
  simp only [BitVec.toNat_and, tr_toNat, BitVec.toNat_ofNat, shiftMask_toNat, Nat.mod_eq_of_lt (Wm1_lt s)]
  exact and_mod_pow _ _ _ (Wm1_lt s)
theorem amt_lt (s : ScalarTy) (b : BitVec 64) : (tr s b &&& BitVec.ofNat (W s) (W s - 1)).toNat < W s := by
  have h1 := Nat.and_le_right (n := (tr s b).toNat) (m := (BitVec.ofNat (W s) (W s - 1)).toNat)
  rw [← BitVec.toNat_and] at h1
  have : (BitVec.ofNat (W s) (W s - 1)).toNat = W s - 1 := by simp [Nat.mod_eq_of_lt (Wm1_lt s)]
  have := W_pos s
  omega
theorem tr_shl (s : ScalarTy) (a b : BitVec 64) :
    tr s (s.clamp (s.clamp a <<< (b.toNat &&& s.shiftMask64.toNat))) =
      tr s a <<< (tr s b &&& BitVec.ofNat (W s) (W s - 1)) := by
  rw [tr_clamp]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', amt_toNat, BitVec.toNat_and]
  simp only [tr_toNat, BitVec.toNat_shiftLeft, clamp_toNat, Nat.shiftLeft_eq]
  exact Nat.mod_mod_of_dvd _ (pow_W_dvd s)
theorem tr_lshr (s : ScalarTy) (a b : BitVec 64) :
    tr s (s.clamp (s.clamp a >>> (b.toNat &&& s.shiftMask64.toNat))) =
      tr s a >>> (tr s b &&& BitVec.ofNat (W s) (W s - 1)) := by
  rw [tr_clamp]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', amt_toNat, BitVec.toNat_and]
  simp only [tr_toNat, BitVec.toNat_ushiftRight, clamp_toNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem frame2 {n σ op} (l0 l1 : LLVMVal) (hop : OpOld n op) :
    evalOperand (bindReg (bindReg σ (tmpReg n) l0) (tmpReg (n + 1)) l1) op = evalOperand σ op := by
  rw [evalOperand_bindReg_old _ (hop.mono (Nat.le_succ n)) (fun r hr => tmpReg_fresh hr),
    evalOperand_bindReg_old _ hop (fun r hr => tmpReg_fresh hr)]

theorem shl_step {st d ty s a b ins st1}
    (hl : lowerPrimOp st d ty (.shl s) [a, b] = some (ins, st1)) : OpStep st st1 d (.shl s) [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      simp [lowerPrimOp, ha, hb, emitSafeShift, LowerState.freshTmp] at hl
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
      refine ⟨Nat.le_add_right _ 2, rfl, rfl, ?_⟩
      intro R env σ h vals v hE hargs hev
      obtain ⟨a', hea, hA⟩ := envWord hE ha
      obtain ⟨b', heb, hB⟩ := envWord hE hb
      have hoa := (hE a _ _ ha).choose_spec.2.2.2
      simp [hea, heb] at hargs; subst hargs
      simp [evalPrimOp] at hev; subst hev
      have hA1 : evalOperand (bindReg σ (tmpReg st.nextTmp) (.bits (intWidthOfScalar s)
          (tr s b' &&& BitVec.ofNat (W s) (W s - 1)))) oa = .bits (intWidthOfScalar s) (tr s a') := by
        rw [evalOperand_bindReg_old _ hoa (fun r hr => tmpReg_fresh hr)]; exact hA
      have hamt := amt_lt s b'
      refine ⟨_, ?_, EnvLL.bindNew (n := st.nextTmp + 1 + 1) hE (by omega) (Or.inr ⟨st.nextTmp + 1, by omega, rfl⟩)
        (fun op hop => frame2 (.bits (intWidthOfScalar s) (tr s b' &&& BitVec.ofNat (W s) (W s - 1)))
          (.bits (intWidthOfScalar s) (tr s a' <<< (tr s b' &&& BitVec.ofNat (W s) (W s - 1)))) hop)
        ?_ (by simp [ValNorm, clamp_idem])⟩
      · simp only [execInstrsBy, stepInstrBy, hB, evalOperand, binResult_bits]
        have hand : ∀ x y : BitVec (intWidthOfScalar s).bits, binRes "and" x y = x &&& y := fun _ _ => rfl
        simp only [hand]
        rw [hA1]
        simp only [lookupReg, bindReg, List.lookup, beq_self_eq_true, Option.getD_some,
          shiftResult, dite_true]
        rw [if_neg (Nat.not_le.2 hamt)]
        rfl
      · simp only [evalOperand, lookupReg, bindReg, List.lookup, beq_self_eq_true]
        exact valLL_word.2 (by rw [tr_shl]; rfl)

theorem lshr_step {st d ty s a b ins st1}
    (hl : lowerPrimOp st d ty (.lshr s) [a, b] = some (ins, st1)) : OpStep st st1 d (.lshr s) [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      simp [lowerPrimOp, ha, hb, emitSafeShift, LowerState.freshTmp] at hl
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
      refine ⟨Nat.le_add_right _ 2, rfl, rfl, ?_⟩
      intro R env σ h vals v hE hargs hev
      obtain ⟨a', hea, hA⟩ := envWord hE ha
      obtain ⟨b', heb, hB⟩ := envWord hE hb
      have hoa := (hE a _ _ ha).choose_spec.2.2.2
      simp [hea, heb] at hargs; subst hargs
      simp [evalPrimOp] at hev; subst hev
      have hA1 : evalOperand (bindReg σ (tmpReg st.nextTmp) (.bits (intWidthOfScalar s)
          (tr s b' &&& BitVec.ofNat (W s) (W s - 1)))) oa = .bits (intWidthOfScalar s) (tr s a') := by
        rw [evalOperand_bindReg_old _ hoa (fun r hr => tmpReg_fresh hr)]; exact hA
      have hamt := amt_lt s b'
      refine ⟨_, ?_, EnvLL.bindNew (n := st.nextTmp + 1 + 1) hE (by omega) (Or.inr ⟨st.nextTmp + 1, by omega, rfl⟩)
        (fun op hop => frame2 (.bits (intWidthOfScalar s) (tr s b' &&& BitVec.ofNat (W s) (W s - 1)))
          (.bits (intWidthOfScalar s) (tr s a' >>> (tr s b' &&& BitVec.ofNat (W s) (W s - 1)))) hop)
        ?_ (by simp [ValNorm, clamp_idem])⟩
      · simp only [execInstrsBy, stepInstrBy, hB, evalOperand, binResult_bits]
        have hand : ∀ x y : BitVec (intWidthOfScalar s).bits, binRes "and" x y = x &&& y := fun _ _ => rfl
        simp only [hand]
        rw [hA1]
        simp only [lookupReg, bindReg, List.lookup, beq_self_eq_true, Option.getD_some,
          shiftResult, dite_true]
        rw [if_neg (Nat.not_le.2 hamt)]
        rfl
      · simp only [evalOperand, lookupReg, bindReg, List.lookup, beq_self_eq_true]
        exact valLL_word.2 (by rw [tr_lshr]; rfl)

/-! ## Zero extension -/

theorem W_mono {s1 s2 : ScalarTy} (h : s1.bits ≤ s2.bits) : W s1 ≤ W s2 := by
  cases s1 <;> cases s2 <;> simp_all [ScalarTy.bits] <;> decide
theorem bits_heq {w1 w2 : IntWidth} (h : w1 = w2) (v1 : BitVec w1.bits) (v2 : BitVec w2.bits)
    (hn : v1.toNat = v2.toNat) : LLVMVal.bits w1 v1 = LLVMVal.bits w2 v2 := by
  subst h; rw [BitVec.eq_of_toNat_eq hn]
theorem zext_toNat {s1 s2 : ScalarTy} (h : s1.bits ≤ s2.bits) (a : BitVec 64) :
    (tr s2 (s2.clamp (s1.clamp a))).toNat = (tr s1 a).toNat := by
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (W_mono h)
  have : a.toNat % 2 ^ W s1 < 2 ^ W s2 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hl
  simp only [tr_toNat, clamp_toNat, Nat.mod_eq_of_lt this]
theorem zext_step {st d ty s1 s2 a ins st1}
    (hl : lowerPrimOp st d ty (.zext s1 s2) [a] = some (ins, st1)) : OpStep st st1 d (.zext s1 s2) [a] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    obtain ⟨tA, oa⟩ := pa
    simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
    obtain ⟨⟨⟨rfl, rfl⟩, hle⟩, hl⟩ := hl
    split at hl
    · rename_i hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨Nat.le_refl _, rfl, rfl, ?_⟩
      intro R env σ h vals v hE hargs hev
      obtain ⟨a', hea, hA⟩ := envWord hE ha
      obtain ⟨v', h1, -, -, hoa⟩ := hE a _ _ ha
      simp [hea] at hargs; subst hargs
      simp [evalPrimOp, hle] at hev; subst hev
      refine ⟨σ, rfl, EnvLL.bindOld hE (valLL_word.2 ?_) (by simp [ValNorm, clamp_idem]) hoa⟩
      rw [hA]; exact bits_heq hw _ _ (zext_toNat hle a').symm
    · split at hl
      · rename_i hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        refine ⟨Nat.le_succ _, rfl, rfl, ?_⟩
        intro R env σ h vals v hE hargs hev
        obtain ⟨a', hea, hA⟩ := envWord hE ha
        simp [hea] at hargs; subst hargs
        simp [evalPrimOp, hle] at hev; subst hev
        refine ⟨_, ?_, EnvLL.bindFresh hE (valLL_word.2 rfl) (by simp [ValNorm, clamp_idem])⟩
        simp only [execInstrsBy, stepInstrBy, hA, dite_true, if_pos (Nat.le_of_lt hlt)]
        congr 3
        apply BitVec.eq_of_toNat_eq
        rw [zext_toNat hle, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
        exact Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlt))
      · simp at hl

/-! ## Unsigned comparisons into `i1` -/

theorem cmp_core {st d} {op : PrimOp} {p : ICmpPred} {s a b oa ob}
    (hop : (op = .eq s ∧ p = .eq) ∨ (op = .ne s ∧ p = .ne) ∨ (op = .ult s ∧ p = .ult) ∨ (op = .ule s ∧ p = .ule))
    (ha : st.lookupVar? a = some (.scalar s, oa)) (hb : st.lookupVar? b = some (.scalar s, ob)) :
    OpStep st (({ st with nextTmp := st.nextTmp + 1 } : LowerState).bindVar d (.scalar .i1) (.reg (tmpReg st.nextTmp)))
      d op [a, b] [.icmp (tmpReg st.nextTmp) p (.int (intWidthOfScalar s)) oa ob] := by
  refine ⟨Nat.le_succ _, rfl, rfl, ?_⟩
  intro R env σ h vals v hE hargs hev
  obtain ⟨a', hea, hA⟩ := envWord hE ha
  obtain ⟨b', heb, hB⟩ := envWord hE hb
  simp [hea, heb] at hargs; subst hargs
  obtain ⟨c, hev', hstep⟩ := cmp_sim (R := R) (dst := tmpReg st.nextTmp) h hA hB op p hop
  rw [hev'] at hev; cases hev
  refine ⟨bindReg σ (tmpReg st.nextTmp) (.bits .i1 (if c then 1#1 else 0#1)), by simp [execInstrsBy, hstep],
    EnvLL.bindNew (n := st.nextTmp + 1) hE (Nat.le_succ _)
    (Or.inr ⟨st.nextTmp, Nat.lt_succ_self _, rfl⟩)
    (fun op hop => evalOperand_bindReg_old _ hop (fun r hr => tmpReg_fresh hr)) ?_ ?_⟩
  · simp only [evalOperand, lookupReg, bindReg, List.lookup, beq_self_eq_true, Option.getD_some]
    exact valLL_bool c
  · cases c <;> rfl

theorem cmp_step {st d ty} {op : PrimOp} {p : ICmpPred} {s a b ins st1}
    (hop : (op = .eq s ∧ p = .eq) ∨ (op = .ne s ∧ p = .ne) ∨ (op = .ult s ∧ p = .ult) ∨ (op = .ule s ∧ p = .ule))
    (hl : lowerPrimOp st d ty op [a, b] = some (ins, st1)) : OpStep st st1 d op [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp [lowerPrimOp, ha, hb, emitCmpToTy, LowerState.freshTmp] at hl
        obtain ⟨⟨rfl, rfl⟩, hl⟩ := hl
        split at hl
        · simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact cmp_core (by simp) ha hb
        · simp at hl

/-! ## The verified operations -/

/-- The `letOp`s whose lowering is proved: unsigned arithmetic and bitwise ops, `not`, `copy`,
    masked `shl`/`lshr`, `zext`, and `eq`/`ne`/`ult`/`ule` into `i1`. -/
def opOK (op : PrimOp) (args : List VarId) : Bool :=
  match op, args with
  | .not _, [_] | .copy, [_] | .zext _ _, [_] => true
  | .shl _, [_, _] | .lshr _, [_, _] => true
  | .eq _, [_, _] | .ne _, [_, _] | .ult _, [_, _] | .ule _, [_, _] => true
  | op, [_, _] => isBin op
  | _, _ => false

theorem op_step {st d ty op args ins st1} (hok : opOK op args = true)
    (hl : lowerPrimOp st d ty op args = some (ins, st1)) : OpStep st st1 d op args ins := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  · cases op <;> simp [opOK] at hok
  · cases op <;> simp [opOK] at hok <;>
      first
      | exact not_step hl
      | exact copy_step hl
      | exact zext_step hl
  · cases op <;> simp [opOK] at hok <;>
      first
      | (simp [isBin] at hok; done)
      | exact bin_step hok hl
      | exact shl_step hl
      | exact lshr_step hl
      | exact cmp_step (Or.inl ⟨rfl, rfl⟩) hl
      | exact cmp_step (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl
      | exact cmp_step (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hl
      | exact cmp_step (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hl
  · cases op <;> simp [opOK] at hok

end LeanNative.Proofs.Lowering.LowerSim
