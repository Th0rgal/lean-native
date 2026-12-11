import LeanNative.Proofs.Lowering.ObjEnv
import LeanNative.Proofs.Lowering.LowerDiv

/-!
# Track B (object lowering 25/n): scalar `letOp`s under the object environment invariant

The scalar `OpStep` lemmas (`LowerOps`) are stated over `EnvLL`, which cannot hold once an object
variable is in scope. The optimized `___boxed` wrappers inline their scalar worker, so their
bodies mix object `letOp`s with scalar ones (`copy`, `not`, `zext`, `shl`, `lshr`, and the ring
and bitwise ops). `OpStepL` is the `EnvLLO` contract for those scalar ops, for every `RunCall`,
with memory and globals unchanged. The proofs follow `LowerOps` step for step, using the
`EnvLLO` binding lemmas (`bindFreshS`, `bindNewS`, `bindOldS`).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

/-- The `EnvLLO` contract of one lowered scalar `letOp`. -/
def OpStepL (st st1 : LowerState) (d : VarId) (op : PrimOp) (args : List VarId) (ins : List LLVMInstr) : Prop :=
  st.nextTmp ≤ st1.nextTmp ∧ st1.blocks = st.blocks ∧ st1.allJps = st.allJps ∧
  st1.localSigs = st.localSigs ∧ st1.externSigs = st.externSigs ∧
  ∀ (R : RunCall) φ env σ h vals v, EnvLLO φ st env σ → args.mapM env.lookup? = some vals →
    evalPrimOp op vals h = some v → ∃ σ', execInstrsBy R σ ins = .inr σ' ∧
      (EnvLLO φ st1 (env.bind d v) σ' ∧ σ'.mem = σ.mem ∧ σ'.globals = σ.globals)

theorem envWordO {φ st env σ x s op} (hE : EnvLLO φ st env σ) (hx : st.lookupVar? x = some (.scalar s, op)) :
    ∃ a, env.lookup? x = some (.word s a) ∧ evalOperand σ op = .bits (intWidthOfScalar s) (tr s a) := by
  obtain ⟨v, h1, h2, -⟩ := hE x _ _ hx
  obtain ⟨a, rfl, h⟩ := valLL_scalar h2.1
  exact ⟨a, h1, h⟩

theorem EnvLLO.bindFreshS {φ st env σ d ty v lv} (hE : EnvLLO φ st env σ) (hv : ValLL ty v lv) (hN : ValNorm v) :
    EnvLLO φ ((st.freshVarReg d).2.bindVar d ty (.reg (varReg d st.nextTmp))) (env.bind d v)
      (bindReg σ (varReg d st.nextTmp) lv) ∧
    (bindReg σ (varReg d st.nextTmp) lv).mem = σ.mem ∧ (bindReg σ (varReg d st.nextTmp) lv).globals = σ.globals :=
  ⟨hE.bindFresh (vrel_of_valLL hv hN), rfl, rfl⟩

theorem EnvLLO.bindNewS {φ st env σ σ' d ty v n r} (hE : EnvLLO φ st env σ) (hn : st.nextTmp ≤ n)
    (hr : RegBelow n r) (hfr : ∀ op, OpOld st.nextTmp op → evalOperand σ' op = evalOperand σ op)
    (hv : ValLL ty v (evalOperand σ' (.reg r))) (hN : ValNorm v)
    (hm : σ'.mem = σ.mem := by rfl) (hg : σ'.globals = σ.globals := by rfl) :
    EnvLLO φ (({ st with nextTmp := n } : LowerState).bindVar d ty (.reg r)) (env.bind d v) σ' ∧
      σ'.mem = σ.mem ∧ σ'.globals = σ.globals :=
  ⟨hE.bindNew hn hr hfr (vrel_of_valLL hv hN), hm, hg⟩

theorem EnvLLO.bindOldS {φ st env σ d ty v op} (hE : EnvLLO φ st env σ) (hv : ValLL ty v (evalOperand σ op))
    (hN : ValNorm v) (ho : OpOld st.nextTmp op) :
    EnvLLO φ (st.bindVar d ty op) (env.bind d v) σ :=
  hE.bindOld (vrel_of_valLL hv hN) ho

theorem bin_stepL {st d ty op a b ins st1} (hop : isBin op = true)
    (hl : lowerPrimOp st d ty op [a, b] = some (ins, st1)) : OpStepL st st1 d op [a, b] ins := by
  obtain ⟨oa, ob, hla, hlb, rfl, rfl, rfl⟩ := lowerPrimOp_bin hop hl
  refine ⟨Nat.le_succ _, rfl, rfl, rfl, rfl, ?_⟩
  intro R φ env σ h vals v hE hargs hev
  obtain ⟨a', hea, hA⟩ := envWordO hE hla
  obtain ⟨b', heb, hB⟩ := envWordO hE hlb
  simp [hea, heb] at hargs; subst hargs
  obtain ⟨c, lv, hev', hstep, hvl⟩ := bin_sim (R := R) (dst := varReg d st.nextTmp) hop h hA hB
  rw [hev'] at hev; cases hev
  exact ⟨_, by simp [execInstrsBy, hstep], EnvLLO.bindFreshS hE hvl (bin_norm hop h hev')⟩

theorem copy_stepL {st d ty a ins st1}
    (hl : lowerPrimOp st d ty .copy [a] = some (ins, st1)) : OpStepL st st1 d .copy [a] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    obtain ⟨tA, oa⟩ := pa
    simp [lowerPrimOp, ha] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    refine ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, ?_⟩
    intro R φ env σ h vals v hE hargs hev
    obtain ⟨v', h1, h2, h3⟩ := hE a _ _ ha
    simp [h1] at hargs; subst hargs
    simp [evalPrimOp] at hev
    obtain ⟨-, rfl⟩ := hev
    exact ⟨σ, rfl, EnvLLO.bindOld hE h2 h3, rfl, rfl⟩

theorem not_stepL {st d ty s a ins st1}
    (hl : lowerPrimOp st d ty (.not s) [a] = some (ins, st1)) : OpStepL st st1 d (.not s) [a] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    obtain ⟨tA, oa⟩ := pa
    simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hl
    refine ⟨Nat.le_succ _, rfl, rfl, rfl, rfl, ?_⟩
    intro R φ env σ h vals v hE hargs hev
    obtain ⟨a', hea, hA⟩ := envWordO hE ha
    simp [hea] at hargs; subst hargs
    simp [evalPrimOp] at hev; subst hev
    refine ⟨_, by simp only [execInstrsBy, stepInstrBy, hA, evalOperand, binResult_bits]; rfl, ?_⟩
    refine EnvLLO.bindFreshS hE (valLL_word.2 ?_) (by simp [ValNorm, clamp_idem])
    rw [tr_not]; simp [binRes]

theorem shl_stepL {st d ty s a b ins st1}
    (hl : lowerPrimOp st d ty (.shl s) [a, b] = some (ins, st1)) : OpStepL st st1 d (.shl s) [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      simp [lowerPrimOp, ha, hb, emitSafeShift, LowerState.freshTmp] at hl
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
      refine ⟨Nat.le_add_right _ 2, rfl, rfl, rfl, rfl, ?_⟩
      intro R φ env σ h vals v hE hargs hev
      obtain ⟨a', hea, hA⟩ := envWordO hE ha
      obtain ⟨b', heb, hB⟩ := envWordO hE hb
      have hoa := (hE a _ _ ha).choose_spec.2.2
      simp [hea, heb] at hargs; subst hargs
      simp [evalPrimOp] at hev; subst hev
      have hA1 : evalOperand (bindReg σ (tmpReg st.nextTmp) (.bits (intWidthOfScalar s)
          (tr s b' &&& BitVec.ofNat (W s) (W s - 1)))) oa = .bits (intWidthOfScalar s) (tr s a') := by
        rw [evalOperand_bindReg_old _ hoa (fun r hr => tmpReg_fresh hr)]; exact hA
      have hamt := amt_lt s b'
      refine ⟨_, ?_, EnvLLO.bindNewS (n := st.nextTmp + 1 + 1) hE (by omega) (Or.inr ⟨st.nextTmp + 1, by omega, rfl⟩)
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

theorem lshr_stepL {st d ty s a b ins st1}
    (hl : lowerPrimOp st d ty (.lshr s) [a, b] = some (ins, st1)) : OpStepL st st1 d (.lshr s) [a, b] ins := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at hl
  | some pa =>
    cases hb : st.lookupVar? b with
    | none => simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa; obtain ⟨tB, ob⟩ := pb
      simp [lowerPrimOp, ha, hb, emitSafeShift, LowerState.freshTmp] at hl
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
      refine ⟨Nat.le_add_right _ 2, rfl, rfl, rfl, rfl, ?_⟩
      intro R φ env σ h vals v hE hargs hev
      obtain ⟨a', hea, hA⟩ := envWordO hE ha
      obtain ⟨b', heb, hB⟩ := envWordO hE hb
      have hoa := (hE a _ _ ha).choose_spec.2.2
      simp [hea, heb] at hargs; subst hargs
      simp [evalPrimOp] at hev; subst hev
      have hA1 : evalOperand (bindReg σ (tmpReg st.nextTmp) (.bits (intWidthOfScalar s)
          (tr s b' &&& BitVec.ofNat (W s) (W s - 1)))) oa = .bits (intWidthOfScalar s) (tr s a') := by
        rw [evalOperand_bindReg_old _ hoa (fun r hr => tmpReg_fresh hr)]; exact hA
      have hamt := amt_lt s b'
      refine ⟨_, ?_, EnvLLO.bindNewS (n := st.nextTmp + 1 + 1) hE (by omega) (Or.inr ⟨st.nextTmp + 1, by omega, rfl⟩)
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

theorem zext_stepL {st d ty s1 s2 a ins st1}
    (hl : lowerPrimOp st d ty (.zext s1 s2) [a] = some (ins, st1)) : OpStepL st st1 d (.zext s1 s2) [a] ins := by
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
      refine ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, ?_⟩
      intro R φ env σ h vals v hE hargs hev
      obtain ⟨a', hea, hA⟩ := envWordO hE ha
      obtain ⟨v', h1, -, hoa⟩ := hE a _ _ ha
      simp [hea] at hargs; subst hargs
      simp [evalPrimOp, hle] at hev; subst hev
      refine ⟨σ, rfl, EnvLLO.bindOldS hE (valLL_word.2 ?_) (by simp [ValNorm, clamp_idem]) hoa, rfl, rfl⟩
      rw [hA]; exact bits_heq hw _ _ (zext_toNat hle a').symm
    · split at hl
      · rename_i hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        refine ⟨Nat.le_succ _, rfl, rfl, rfl, rfl, ?_⟩
        intro R φ env σ h vals v hE hargs hev
        obtain ⟨a', hea, hA⟩ := envWordO hE ha
        simp [hea] at hargs; subst hargs
        simp [evalPrimOp, hle] at hev; subst hev
        refine ⟨_, ?_, EnvLLO.bindFreshS hE (valLL_word.2 rfl) (by simp [ValNorm, clamp_idem])⟩
        simp only [execInstrsBy, stepInstrBy, hA, dite_true, if_pos (Nat.le_of_lt hlt)]
        congr 3
        apply BitVec.eq_of_toNat_eq
        rw [zext_toNat hle, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
        exact Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlt))
      · simp at hl

/-- The scalar `letOp`s admitted next to object variables. -/
def opL (op : PrimOp) (args : List VarId) : Bool :=
  match op, args with
  | .not _, [_] | .copy, [_] | .zext _ _, [_] => true
  | .shl _, [_, _] | .lshr _, [_, _] => true
  | op, [_, _] => isBin op
  | _, _ => false

theorem op_stepL {st d ty op args ins st1} (hok : opL op args = true)
    (hl : lowerPrimOp st d ty op args = some (ins, st1)) : OpStepL st st1 d op args ins := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
  · cases op <;> simp [opL] at hok
  · cases op <;> simp [opL] at hok
    case not => exact not_stepL hl
    case copy => exact copy_stepL hl
    case zext => exact zext_stepL hl
  · cases op <;> simp [opL, isBin] at hok
    case add | sub | mul | band | bor | bxor => exact bin_stepL rfl hl
    case shl => exact shl_stepL hl
    case lshr => exact lshr_stepL hl
  · cases op <;> simp [opL] at hok

end LeanNative.Proofs.Lowering.ObjRel
