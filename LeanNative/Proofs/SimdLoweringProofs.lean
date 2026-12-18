import LeanNative.Proofs.SimdCandidates
import LeanNative.Backend.SimdChoose
import LeanNative.Semantics.Wave2Specs

/-!
# S1 SIMD Lowering Proofs (`LeanNative.Proofs.SimdLoweringProofs`)

The five frozen S1 contracts of `LeanNative.Semantics.Wave2Specs`, instantiated
with the real LLVM-vector lowering of `LeanNative.Backend.SimdLower`:

* `lanewiseCand_contract : simdLanewiseContract lanewiseCand` — one `vbin`;
* `shiftCand_contract : simdShiftContract shiftCand` — splat
  (`insertelement` + zero-mask `shufflevector`), `vbin and`, `vbin shl/lshr/ashr`;
* `extractInsertCand_contract : simdExtractInsertContract extractCand insertCand`;
* `shuffleCand_contract : simdShuffleContract shuffleCand` — one `shufflevector`;
* `reduceCand_contract : simdReduceContract reduceCand` — `extractelement` +
  scalar-op left fold seeded with lane `0`.

Five implementation mutants are refuted against the same contracts
(`carryAddMutant_not_contract`, `unmaskedShiftMutant_not_contract`,
`wrapExtractMutant_not_contract`, `wrapShuffleMutant_not_contract`,
`dropLaneReduceMutant_not_contract`).

Every candidate runs the LLVM evaluator (`execInstrsBy`) on the emitted
instructions; the proofs simulate those runs lane by lane. All theorems are
pure-kernel (no `native_decide`): the shift-lane identity
`shiftLane_facts` is proved bit by bit (`shlLane`, `lshrLane`, `ashrLane`,
`signExtendTo64_eq`).
-/

namespace LeanNative.Proofs.SimdLowering

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.SimdLower
open LeanNative.Semantics.Wave2Specs

/-! ## Portable shapes -/

theorem portable_spec {s : VecShape} (hs : s ∈ portableShapes) :
    (s.elem = .i64 ∧ (s.lanes = 2 ∨ s.lanes = 4)) ∨
    (s.elem = .i32 ∧ (s.lanes = 4 ∨ s.lanes = 8)) ∨
    (s.elem = .i8 ∧ (s.lanes = 16 ∨ s.lanes = 32)) := by
  simp only [portableShapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [v2i64, v4i64, v4i32, v8i32, v16i8, v32i8]

theorem elemWidth_of_portable {s : VecShape} (hs : s ∈ portableShapes) :
    ∃ w, elemWidth s.elem = some w ∧ w.bits = s.elem.bits := by
  rcases portable_spec hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact ⟨_, rfl, rfl⟩

theorem lanes_bounds_of_portable {s : VecShape} (hs : s ∈ portableShapes) :
    0 < s.lanes ∧ s.lanes ≤ 32 := by
  rcases portable_spec hs with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rcases h with h | h <;> omega

/-! ## Register file and sequencing -/

theorem lookup_bind_self (st : ExecState) (r : RegName) (v : LLVMVal) :
    lookupReg (bindReg st r v) r = some v := by
  simp [lookupReg, bindReg]

theorem lookup_bind_ne {r r' : RegName} (h : r ≠ r') (st : ExecState) (v : LLVMVal) :
    lookupReg (bindReg st r v) r' = lookupReg st r' := by
  have hbeq : (r' == r) = false := beq_false_of_ne (Ne.symm h)
  simp [lookupReg, bindReg, List.lookup_cons, hbeq]

theorem tmpName_length (k : Nat) : (tmpName k).length = 16 + (k + 1) := by
  have e : (tmpName k).toList = "ln.simd.tmpname.".toList ++ List.replicate (k + 1) 'x' := by
    simp [tmpName]
  have h := congrArg List.length e
  simp only [List.length_append, List.length_replicate] at h
  rw [String.length, h]; rfl

theorem tmpName_ne_fixed (k : Nat) :
    tmpName k ≠ aReg ∧ tmpName k ≠ bReg ∧ tmpName k ≠ outReg ∧
    tmpName k ≠ splatReg ∧ tmpName k ≠ maskedReg := by
  have hlen : ∀ (r : RegName), r.length < (tmpName k).length → tmpName k ≠ r := by
    intro r hr h; exact absurd (congrArg String.length h) (by omega)
  have htmp := tmpName_length k
  have hbound : String.length aReg ≤ 15 ∧ String.length bReg ≤ 15 ∧
      String.length outReg ≤ 15 ∧ String.length splatReg ≤ 15 ∧
      String.length maskedReg ≤ 15 := by decide
  refine ⟨hlen _ ?_, hlen _ ?_, hlen _ ?_, hlen _ ?_, hlen _ ?_⟩ <;> omega

theorem tmpName_inj {a b : Nat} (h : tmpName a = tmpName b) : a = b := by
  have h1 : (tmpName a).length = (tmpName b).length := congrArg String.length h
  rw [tmpName_length, tmpName_length] at h1
  omega

theorem fixed_regs_ne :
    aReg ≠ bReg ∧ splatReg ≠ aReg ∧ splatReg ≠ bReg ∧ maskedReg ≠ aReg ∧
    maskedReg ≠ splatReg ∧ outReg ≠ aReg := by
  decide

theorem runSeq_nil (st : ExecState) : runSeq st [] = some st := rfl

theorem runSeq_cons {st st' : ExecState} {i : LLVMInstr} (rest : List LLVMInstr)
    (h : stepInstrBy noCall st i = .inr st') : runSeq st (i :: rest) = runSeq st' rest := by
  simp [runSeq, execInstrsBy, h]

/-! ## Values -/

theorem agg_eq_ofList (vs : List LLVMVal) : LLVMVal.agg vs = LLVMVal.ofList vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => show LLVMVal.aggCons v (LLVMVal.agg vs) = _; rw [ih]; rfl

theorem toList_agg (vs : List LLVMVal) : (LLVMVal.agg vs).toList? = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [LLVMVal.agg, LLVMVal.toList?] at ih ⊢; simp [ih]

theorem isPoison_agg (vs : List LLVMVal) : isPoison (LLVMVal.agg vs) = false := by
  cases vs <;> rfl

theorem vecPoison_agg (vs : List LLVMVal) (h : ∀ v ∈ vs, vecPoison v = false) :
    vecPoison (LLVMVal.agg vs) = false := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv := h v (List.mem_cons_self ..)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    show (vecPoison v || vecPoison (LLVMVal.agg vs)) = false
    simp [hv, ih']

theorem laneVal_eq (w : IntWidth) (x : BitVec 64) :
    laneVal w x = .bits w (x.setWidth w.bits) := by
  simp [laneVal, BitVec.ofNat_toNat]

theorem vecPoison_lanes {α : Type} (f : α → BitVec 64) (w : IntWidth) (xs : List α) :
    vecPoison (LLVMVal.agg (xs.map fun x => laneVal w (f x))) = false := by
  apply vecPoison_agg
  intro v hv
  rw [List.mem_map] at hv
  obtain ⟨x, -, rfl⟩ := hv
  rfl

theorem clamp_clamp (t : ScalarTy) (z : BitVec 64) : t.clamp (t.clamp z) = t.clamp z := by
  simp [ScalarTy.clamp, BitVec.and_assoc]

theorem laneOfVal_laneVal {t : ScalarTy} {w : IntWidth} (hw : w.bits = t.bits)
    {x : BitVec 64} (hx : t.clamp x = x) : laneOfVal t (laneVal w x) = some x := by
  have hlt : x.toNat < 2 ^ w.bits := by rw [hw]; exact toNat_lt_of_clamp hx
  simp [laneOfVal, laneVal, Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat]

theorem mapM_laneOfVal {t : ScalarTy} {w : IntWidth} (hw : w.bits = t.bits)
    (xs : List (BitVec 64)) (hcl : ∀ x ∈ xs, t.clamp x = x) :
    (xs.map (laneVal w)).mapM (laneOfVal t) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, laneOfVal_laneVal hw (hcl x (List.mem_cons_self ..)),
      ih (fun y hy => hcl y (List.mem_cons_of_mem _ hy))]

theorem lanesOfVal_vecVal {t : ScalarTy} {w : IntWidth} (hw : w.bits = t.bits)
    (xs : List (BitVec 64)) (hcl : ∀ x ∈ xs, t.clamp x = x) :
    lanesOfVal t (vecVal w xs) = some xs := by
  simp [lanesOfVal, vecVal, toList_agg, mapM_laneOfVal hw xs hcl]

theorem mapM_none_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {a : α}, a ∈ l → f a = none → l.mapM f = none
  | b :: l, a, hm, hf => by
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [List.mapM_cons, hf]
    · cases hb : f b with
      | none => simp [List.mapM_cons, hb]
      | some y => simp [List.mapM_cons, hb, mapM_none_of_mem hm hf]

theorem readVec_of {t : ScalarTy} {w : IntWidth} (hw : w.bits = t.bits) {st : ExecState}
    {zs : List (BitVec 64)} (hl : lookupReg st outReg = some (vecVal w zs))
    (hcl : ∀ z ∈ zs, t.clamp z = z) : readVec t st = some zs := by
  simp [readVec, hl, lanesOfVal_vecVal hw zs hcl]

/-! ## Single-instruction steps -/

theorem toNat_ofNat_small {k : Nat} (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem step_extract (st : ExecState) (d : RegName) (n : Nat) (w : IntWidth) (a : Operand)
    (vs : List LLVMVal) (k : Nat) (hk64 : k < 2 ^ 64)
    (hv : evalTypedOperand st (.vec n (.int w)) a = LLVMVal.agg vs) :
    stepInstrBy noCall st
        (.extractelement d n (.int w) a .i64 (.constInt .i64 (BitVec.ofNat 64 k))) =
      .inr (bindReg st d (if n ≤ k then .poison else vs.getD k .poison)) := by
  simp only [stepInstrBy, evalOperand, dite_true]
  erw [toNat_ofNat_small hk64]
  by_cases h : n ≤ k
  · simp [h]
  · simp [h, hv, isPoison_agg, toList_agg]

theorem step_insert (st : ExecState) (d : RegName) (n : Nat) (w : IntWidth) (a e : Operand)
    (vs : List LLVMVal) (k : Nat) (hk64 : k < 2 ^ 64)
    (hv : evalTypedOperand st (.vec n (.int w)) a = LLVMVal.agg vs) :
    stepInstrBy noCall st
        (.insertelement d n (.int w) a e .i64 (.constInt .i64 (BitVec.ofNat 64 k))) =
      .inr (bindReg st d (if n ≤ k then .poison
        else LLVMVal.agg (vs.set k (evalTypedOperand st (.int w) e)))) := by
  simp only [stepInstrBy, evalOperand, dite_true]
  erw [toNat_ofNat_small hk64]
  by_cases h : n ≤ k
  · simp [h]
  · simp [h, hv, isPoison_agg, toList_agg]

theorem step_shuffle (st : ExecState) (d : RegName) (n m : Nat) (et : LLVMType) (a b : Operand)
    (va vb : List LLVMVal) (mask : List Nat)
    (ha : evalTypedOperand st (.vec n et) a = LLVMVal.agg va)
    (hb : evalTypedOperand st (.vec m et) b = LLVMVal.agg vb) :
    stepInstrBy noCall st (.shufflevector d n m et a b mask) =
      .inr (bindReg st d (LLVMVal.agg (mask.map fun i => (va ++ vb).getD i .poison))) := by
  simp [stepInstrBy, ha, hb, isPoison_agg, toList_agg]

theorem evalTyped_reg (st : ExecState) (ty : LLVMType) (r : RegName) :
    evalTypedOperand st ty (.reg r) = (lookupReg st r).getD .poison := rfl

theorem seqOpt_zip {α β γ : Type} (F : LLVMVal → LLVMVal → Option LLVMVal)
    (L : α → LLVMVal) (L' : β → LLVMVal) (L'' : γ → LLVMVal) (g : α → β → γ)
    (h : ∀ a b, F (L a) (L' b) = some (L'' (g a b))) :
    ∀ (xs : List α) (ys : List β),
      seqOpt (List.zipWith F (xs.map L) (ys.map L')) = some ((List.zipWith g xs ys).map L'')
  | [], _ => by simp [seqOpt]
  | _ :: _, [] => by simp [seqOpt]
  | x :: xs, y :: ys => by
    have ih := seqOpt_zip F L L' L'' g h xs ys
    simp only [List.map_cons, List.zipWith_cons_cons, seqOpt, h, ih, Option.map_some]

theorem step_vbin (st : ExecState) (d : RegName) (op : VBinOp) (n : Nat) (w : IntWidth)
    (A B : Operand) (as bs cs : List LLVMVal)
    (hA : evalTypedOperand st (.vec n (.int w)) A = LLVMVal.agg as)
    (hB : evalTypedOperand st (.vec n (.int w)) B = LLVMVal.agg bs)
    (hpa : vecPoison (LLVMVal.agg as) = false) (hpb : vecPoison (LLVMVal.agg bs) = false)
    (hc : seqOpt (List.zipWith (vbinLane? op w) as bs) = some cs) :
    stepInstrBy noCall st (.vbin d op n w A B) = .inr (bindReg st d (LLVMVal.agg cs)) := by
  simp [stepInstrBy, vbinValue, hA, hB, hpa, hpb, toList_agg, hc]

/-! ## Lane identities -/

theorem elemWidth_le {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w) :
    w.bits ≤ 64 ∧ t.mask64 = BitVec.ofNat 64 (2 ^ t.bits - 1) ∧ w.bits = t.bits := by
  cases t <;> simp [elemWidth] at hw <;> subst hw <;> decide

theorem setWidth_clamp {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w)
    (z : BitVec 64) : (t.clamp z).setWidth w.bits = z.setWidth w.bits := by
  obtain ⟨hle, hm, hb⟩ := elemWidth_le hw
  apply BitVec.eq_of_toNat_eq
  simp only [ScalarTy.clamp, BitVec.toNat_setWidth, BitVec.toNat_and, hm, BitVec.toNat_ofNat]
  have hlt : 2 ^ t.bits - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (hb ▸ hle : t.bits ≤ 64); omega
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- One `vbin` lane equals the lane function of `evalPrimOp` (pure kernel). -/
theorem lanewiseLane (op : LaneOp) {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w)
    (x y : BitVec 64) :
    vbinLane? (laneOpToVBinOp op) w (laneVal w x) (laneVal w y) =
      some (laneVal w (laneFn op t x y)) := by
  have hle := (elemWidth_le hw).1
  rw [laneVal_eq, laneVal_eq, laneVal_eq]
  cases op <;> simp only [laneOpToVBinOp, laneFn, vbinLane?, dite_true, setWidth_clamp hw] <;>
    simp [BitVec.setWidth_add _ _ hle, BitVec.setWidth_mul _ _ hle, BitVec.setWidth_and,
      BitVec.setWidth_or, BitVec.setWidth_xor, BitVec.sub_eq_add_neg,
      BitVec.setWidth_neg_of_le hle]

theorem clamp_eq_setWidth {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w)
    (z : BitVec 64) : t.clamp z = (z.setWidth w.bits).setWidth 64 := by
  obtain ⟨hle, hm, hb⟩ := elemWidth_le hw
  apply BitVec.eq_of_toNat_eq
  simp only [ScalarTy.clamp, BitVec.toNat_setWidth, BitVec.toNat_and, hm, BitVec.toNat_ofNat]
  have hlt : 2 ^ t.bits - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (hb ▸ hle : t.bits ≤ 64); omega
  have hlt2 : z.toNat % 2 ^ w.bits < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hle
    have := Nat.mod_lt z.toNat (Nat.two_pow_pos w.bits); omega
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt2, hb]

theorem bits_cases {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w) :
    w.bits = 8 ∨ w.bits = 32 ∨ w.bits = 64 := by
  cases t <;> simp [elemWidth] at hw <;> subst hw <;> decide

theorem sext_gen (x m : BitVec 64) (b : Nat) (hb : b + 1 < 64)
    (hm : ∀ i, m.getLsbD i = decide (i ≤ b)) :
    (if ((x &&& m) >>> BitVec.ofNat 64 b &&& 1#64) == 0#64 then x &&& m
      else (x &&& m) ||| 18446744073709551615#64 <<< BitVec.ofNat 64 (b + 1)) =
    (x.setWidth (b + 1)).signExtend 64 := by
  have hb' : (BitVec.ofNat 64 b).toNat = b := by simp [BitVec.toNat_ofNat]; omega
  have hb1 : (BitVec.ofNat 64 (b + 1)).toNat = b + 1 := by simp [BitVec.toNat_ofNat]; omega
  have key : (((x &&& m) >>> BitVec.ofNat 64 b &&& 1#64) == 0#64) = !x.getLsbD b := by
    cases h : x.getLsbD b
    · simp only [Bool.not_false, beq_iff_eq]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq', hb', BitVec.getLsbD_ushiftRight, hm,
        BitVec.getLsbD_zero]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp [h]
      · simp [show ¬ b + i ≤ b by omega]
    · simp only [Bool.not_true, beq_eq_false_iff_ne, ne_eq]
      intro heq
      have := congrArg (fun v => v.getLsbD 0) heq
      simp [BitVec.ushiftRight_eq', hb', hm, h] at this
  rw [key]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_signExtend]
  have hmsb : (x.setWidth (b + 1)).msb = x.getLsbD b := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]; simp
  rw [hmsb]
  have hm' : ∀ j (hj : j < 64), m[j] = decide (j ≤ b) := fun j hj => by
    rw [← BitVec.getLsbD_eq_getElem]; exact hm j
  have hao : ∀ j (hj : j < 64), (18446744073709551615#64)[j] = true := fun j hj => by
    have := BitVec.getElem_allOnes (v := 64) (i := j) hj; exact this
  by_cases hib : i < b + 1
  · have hib' : i ≤ b := by omega
    cases h : x.getLsbD b <;> simp [hm, hib, hib', hi, BitVec.shiftLeft_eq', hb1]
  · have hib' : ¬ i ≤ b := by omega
    cases h : x.getLsbD b <;> simp [hib, hi, BitVec.shiftLeft_eq', hb1] <;> simp [hm', hao, hib']

theorem mask_bits (k : Nat) (hk : k ≤ 64) (i : Nat) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < k <;> simp [h] <;> omega

theorem signExtendTo64_eq {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w)
    (x : BitVec 64) : t.signExtendTo64 x = (x.setWidth w.bits).signExtend 64 := by
  cases t <;> simp [elemWidth] at hw <;> subst hw
  · exact sext_gen x _ 7 (by decide) fun i => by
      rw [show ScalarTy.i8.mask64 = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, mask_bits 8 (by decide)]
      simp; omega
  · exact sext_gen x _ 31 (by decide) fun i => by
      rw [show ScalarTy.i32.mask64 = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, mask_bits 32 (by decide)]
      simp; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [ScalarTy.signExtendTo64, ScalarTy.clamp, ScalarTy.mask64, ScalarTy.bits, IntWidth.bits, hi]
    intro _; exact (BitVec.getElem_allOnes (i := i) hi).trans (by simp)

theorem shlLane {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w) (x : BitVec 64)
    (k : Nat) :
    x.setWidth w.bits <<< k = (t.clamp (t.clamp x <<< k)).setWidth w.bits := by
  have hle := (elemWidth_le hw).1
  rw [clamp_eq_setWidth hw, clamp_eq_setWidth hw]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i < k <;> simp [h1, hi, show i < 64 by omega] <;> omega

theorem lshrLane {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w) (x : BitVec 64)
    (k : Nat) :
    x.setWidth w.bits >>> k = (t.clamp (t.clamp x >>> k)).setWidth w.bits := by
  have hle := (elemWidth_le hw).1
  rw [clamp_eq_setWidth hw, clamp_eq_setWidth hw]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  by_cases h1 : k + i < w.bits <;> simp [h1, hi, show i < 64 by omega] <;> omega

theorem ashrLane {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w) (x : BitVec 64)
    (k : Nat) (hk : k < w.bits) :
    (x.setWidth w.bits).sshiftRight k =
      (t.clamp ((t.signExtendTo64 x).sshiftRight k)).setWidth w.bits := by
  have hle := (elemWidth_le hw).1
  rw [signExtendTo64_eq hw, clamp_eq_setWidth hw]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last]
  have hw1 : w.bits - 1 < w.bits := by omega
  have hcs := bits_cases hw
  have hi1 : ¬ w.bits ≤ i := by omega
  have hi2 : ¬ 64 ≤ i := by omega
  have hi3 : i < 64 := by omega
  by_cases h1 : k + i < w.bits
  · simp [h1, hi, hi1, hi2, hi3, show k + i < 64 by omega]
  · by_cases h2 : k + i < 64
    · simp [h1, h2, hi, hi1, hi2, hi3, hw1]
    · have h3 : w.bits = 64 := by omega
      simp [h2, hi2, hi3, h3]

/-- `laneFn .band` of the shift mask is the amount mod the lane width. -/
theorem maskedAmt {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w) (y : BitVec 64) :
    ((laneFn .band t y t.shiftMask64).setWidth w.bits).toNat = (y &&& t.shiftMask64).toNat ∧
      (y &&& t.shiftMask64).toNat < w.bits := by
  cases t <;> simp [elemWidth] at hw <;> subst hw <;>
    simp only [laneFn, ScalarTy.clamp, BitVec.toNat_setWidth, BitVec.toNat_and,
      ScalarTy.shiftMask64, ScalarTy.mask64, IntWidth.bits, BitVec.toNat_ofNat] <;>
    refine ⟨?_, ?_⟩ <;>
    first
    | (rw [Nat.mod_eq_of_lt]; · rw [Nat.and_assoc]; congr 1
       exact Nat.lt_of_le_of_lt Nat.and_le_left
         (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)))
    | exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    | skip

/-- Masked shift amounts are in range and the LLVM vector shift of the masked
amount is the scalar reference, per element width (pure kernel). -/
theorem shiftLane_facts (op : ShiftOp) {t : ScalarTy} {w : IntWidth}
    (hw : elemWidth t = some w) (x y : BitVec 64) :
    ((laneFn .band t y t.shiftMask64).setWidth w.bits).toNat < w.bits ∧
    (match op with
     | .shl => x.setWidth w.bits <<< (laneFn .band t y t.shiftMask64).setWidth w.bits
     | .lshr => x.setWidth w.bits >>> (laneFn .band t y t.shiftMask64).setWidth w.bits
     | .ashr => (x.setWidth w.bits).sshiftRight
          ((laneFn .band t y t.shiftMask64).setWidth w.bits).toNat) =
      (shiftFn op t x y).setWidth w.bits := by
  obtain ⟨hk, hlt⟩ := maskedAmt hw y
  refine ⟨hk ▸ hlt, ?_⟩
  cases op <;> simp only [shiftFn, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.sshiftRight_eq', hk]
  · exact shlLane hw x _
  · exact lshrLane hw x _
  · exact ashrLane hw x _ hlt

theorem shiftLane (op : ShiftOp) {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w)
    (x y : BitVec 64) :
    vbinLane? (shiftOpToVBinOp op) w (laneVal w x) (laneVal w (laneFn .band t y t.shiftMask64)) =
      some (laneVal w (shiftFn op t x y)) := by
  obtain ⟨hlt, heq⟩ := shiftLane_facts op hw x y
  rw [laneVal_eq, laneVal_eq, laneVal_eq]
  have hn : ¬ w.bits ≤ ((laneFn .band t y t.shiftMask64).setWidth w.bits).toNat := by omega
  cases op <;> simp only [shiftOpToVBinOp, vbinLane?, dite_true] <;>
    simp only [hn, ite_false] <;> rw [← heq] <;> rfl

theorem laneFn_clamped (op : LaneOp) (t : ScalarTy) (a b : BitVec 64) :
    t.clamp (laneFn op t a b) = laneFn op t a b := by
  cases op <;> exact clamp_clamp _ _

theorem shiftFn_clamped (op : ShiftOp) (t : ScalarTy) (a b : BitVec 64) :
    t.clamp (shiftFn op t a b) = shiftFn op t a b := by
  cases op <;> exact clamp_clamp _ _

theorem zipWith_clamped {g : BitVec 64 → BitVec 64 → BitVec 64} {t : ScalarTy}
    (hg : ∀ a b, t.clamp (g a b) = g a b) (xs ys : List (BitVec 64)) :
    ∀ z ∈ List.zipWith g xs ys, t.clamp z = z := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  simp [hg]

/-! ## Initial states -/

theorem binInitial_a (w : IntWidth) (xs ys : List (BitVec 64)) :
    lookupReg (binInitial w xs ys) aReg = some (vecVal w xs) := by
  simp [binInitial, lookupReg]

theorem binInitial_b (w : IntWidth) (xs ys : List (BitVec 64)) :
    lookupReg (binInitial w xs ys) bReg = some (vecVal w ys) := by
  have : (bReg == aReg) = false := by decide
  simp [binInitial, lookupReg, List.lookup_cons, this]

theorem unaryInitial_a (w : IntWidth) (xs : List (BitVec 64)) :
    lookupReg (unaryInitial w xs) aReg = some (vecVal w xs) := by
  simp [unaryInitial, lookupReg]

theorem evalTyped_vecReg {st : ExecState} {r : RegName} {w : IntWidth} {xs : List (BitVec 64)}
    (h : lookupReg st r = some (vecVal w xs)) (n : Nat) :
    evalTypedOperand st (.vec n (.int w)) (.reg r) = LLVMVal.agg (xs.map (laneVal w)) := by
  rw [evalTyped_reg, h]; rfl

/-! ## Lanewise -/

theorem lanewise_run (op : LaneOp) {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w)
    (n : Nat) (xs ys : List (BitVec 64)) :
    runSeq (binInitial w xs ys) (lanewiseInstrs (laneOpToVBinOp op) w n) =
      some (bindReg (binInitial w xs ys) outReg (vecVal w (List.zipWith (laneFn op t) xs ys))) := by
  rw [lanewiseInstrs, runSeq_cons [] (step_vbin _ _ _ _ _ _ _ _ _ _
    (evalTyped_vecReg (binInitial_a w xs ys) n) (evalTyped_vecReg (binInitial_b w xs ys) n)
    (vecPoison_lanes id w xs) (vecPoison_lanes id w ys)
    (seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn op t) (lanewiseLane op hw) xs ys))]
  rfl

theorem lanewiseCand_contract : simdLanewiseContract lanewiseCand := by
  intro op s xs ys hs hx hy
  obtain ⟨w, hw, hwb⟩ := elemWidth_of_portable hs
  refine ⟨List.zipWith (laneFn op s.elem) xs ys, ?_,
    zipWith_agrees _ (laneRef_laneFn op s.elem) hx hy⟩
  have hr := readVec_of hwb (st := bindReg (binInitial w xs ys) outReg
      (vecVal w (List.zipWith (laneFn op s.elem) xs ys)))
    (lookup_bind_self _ outReg _) (zipWith_clamped (laneFn_clamped op s.elem) xs ys)
  simp [lanewiseCand, hw, lanewise_run op hw, hr]

/-! ## Masked shifts -/

theorem zipWith_replicate_right {α β γ : Type} (f : α → β → γ) (c : β) :
    ∀ (xs : List α), List.zipWith f xs (List.replicate xs.length c) = xs.map (f · c)
  | [] => rfl
  | x :: xs => by simp [List.replicate_succ, zipWith_replicate_right f c xs]

theorem replicate_set_zero {α : Type} (n : Nat) (z x : α) :
    (List.replicate (n + 1) z).set 0 x = x :: List.replicate n z := by
  simp [List.replicate_succ]

theorem zeroOf_vec (n : Nat) (w : IntWidth) :
    LLVMVal.zeroOf (.vec n (.int w)) =
      LLVMVal.agg (List.replicate n (.bits w (BitVec.ofNat w.bits 0))) := by
  simp [LLVMVal.zeroOf, agg_eq_ofList]

theorem splat_run (st : ExecState) (w : IntWidth) (n : Nat) (hn : 0 < n) (m : BitVec 64)
    (rest : List LLVMInstr) :
    runSeq st (splatInstrs splatReg w n m ++ rest) =
      runSeq (bindReg (bindReg st (tmpName 0)
          (LLVMVal.agg ((List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0))).set 0
            (laneVal w m))))
        splatReg (LLVMVal.agg ((List.replicate n m).map (laneVal w)))) rest := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := step_insert st (tmpName 0) (n + 1) w .constZero (laneOp w m)
    (List.replicate (n + 1) (LLVMVal.bits w (BitVec.ofNat w.bits 0))) 0 (by decide)
    (by simp only [evalTypedOperand]; exact zeroOf_vec _ _)
  simp only [show ¬ n + 1 ≤ 0 by omega, ite_false] at h1
  have hv : evalTypedOperand st (.int w) (laneOp w m) = laneVal w m := rfl
  rw [hv] at h1
  have hl : evalTypedOperand (bindReg st (tmpName 0)
      (LLVMVal.agg ((List.replicate (n + 1) (LLVMVal.bits w (BitVec.ofNat w.bits 0))).set 0
        (laneVal w m)))) (.vec (n + 1) (.int w)) (.reg (tmpName 0)) =
      LLVMVal.agg (laneVal w m :: List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0))) := by
    rw [evalTyped_reg, lookup_bind_self, replicate_set_zero]; rfl
  have h2 := step_shuffle _ splatReg (n + 1) (n + 1) (.int w) _ _ _ _
    (List.replicate (n + 1) 0) hl hl
  have hmap : (List.replicate (n + 1) 0).map (fun i =>
      ((laneVal w m :: List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0))) ++
        (laneVal w m :: List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0)))).getD i
          .poison) = (List.replicate (n + 1) m).map (laneVal w) := by
    simp [List.map_replicate]
  rw [hmap] at h2
  rw [splatInstrs, List.cons_append, runSeq_cons _ h1, List.cons_append, runSeq_cons _ h2]
  rfl

theorem shift_run (op : ShiftOp) {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w)
    (n : Nat) (hn : 0 < n) (xs ys : List (BitVec 64)) (hys : ys.length = n) :
    ∃ st', runSeq (binInitial w xs ys) (shiftInstrs (shiftOpToVBinOp op) t w n) = some st' ∧
      lookupReg st' outReg = some (vecVal w (List.zipWith (shiftFn op t) xs ys)) := by
  obtain ⟨hta, htb, -, hts, -⟩ := tmpName_ne_fixed 0
  obtain ⟨hab, hsa, hsb, hma, hms, -⟩ := fixed_regs_ne
  rw [shiftInstrs, splat_run _ w n hn]
  generalize hst2 : bindReg (bindReg (binInitial w xs ys) (tmpName 0)
    (LLVMVal.agg ((List.replicate n (LLVMVal.bits w (BitVec.ofNat w.bits 0))).set 0
      (laneVal w t.shiftMask64))))
    splatReg (LLVMVal.agg ((List.replicate n t.shiftMask64).map (laneVal w))) = st2
  have h2b : lookupReg st2 bReg = some (vecVal w ys) := by
    rw [← hst2, lookup_bind_ne hsb, lookup_bind_ne htb]; exact binInitial_b w xs ys
  have h2a : lookupReg st2 aReg = some (vecVal w xs) := by
    rw [← hst2, lookup_bind_ne hsa, lookup_bind_ne hta]; exact binInitial_a w xs ys
  have h2s : evalTypedOperand st2 (.vec n (.int w)) (.reg splatReg) =
      LLVMVal.agg ((List.replicate n t.shiftMask64).map (laneVal w)) := by
    rw [← hst2, evalTyped_reg, lookup_bind_self]; rfl
  have hband := seqOpt_zip _ (laneVal w) (laneVal w) (laneVal w) (laneFn .band t)
    (lanewiseLane .band hw) ys (List.replicate n t.shiftMask64)
  rw [← hys, zipWith_replicate_right, hys] at hband
  have hstep1 := step_vbin st2 maskedReg .and_ n w _ _ _ _ _
    (evalTyped_vecReg h2b n) h2s (vecPoison_lanes id w ys)
    (vecPoison_lanes id w (List.replicate n t.shiftMask64)) hband
  have h3a : lookupReg (bindReg st2 maskedReg
      (LLVMVal.agg (List.map (laneVal w) (ys.map (laneFn .band t · t.shiftMask64))))) aReg =
      some (vecVal w xs) := by
    rw [lookup_bind_ne hma]; exact h2a
  have h3m : evalTypedOperand (bindReg st2 maskedReg
      (LLVMVal.agg (List.map (laneVal w) (ys.map (laneFn .band t · t.shiftMask64)))))
      (.vec n (.int w)) (.reg maskedReg) =
      LLVMVal.agg (ys.map fun y => laneVal w (laneFn .band t y t.shiftMask64)) := by
    rw [evalTyped_reg, lookup_bind_self, List.map_map]; rfl
  have hshift := seqOpt_zip _ (laneVal w) (fun y => laneVal w (laneFn .band t y t.shiftMask64))
    (laneVal w) (shiftFn op t) (shiftLane op hw) xs ys
  have hstep2 := step_vbin _ outReg (shiftOpToVBinOp op) n w _ _ _ _ _
    (evalTyped_vecReg h3a n) h3m (vecPoison_lanes id w xs)
    (vecPoison_lanes (fun y => laneFn .band t y t.shiftMask64) w ys) hshift
  exact ⟨_, by rw [runSeq_cons _ hstep1, runSeq_cons _ hstep2]; rfl, lookup_bind_self _ _ _⟩

theorem shiftCand_contract : simdShiftContract shiftCand := by
  intro op s xs ys hs hx hy
  obtain ⟨w, hw, hwb⟩ := elemWidth_of_portable hs
  obtain ⟨st', hrun, hout⟩ := shift_run op hw s.lanes (lanes_bounds_of_portable hs).1 xs ys hy.1
  refine ⟨List.zipWith (shiftFn op s.elem) xs ys, ?_,
    zipWith_agrees _ (laneRef_shiftFn op s.elem) hx hy⟩
  have hr := readVec_of hwb hout (zipWith_clamped (shiftFn_clamped op s.elem) xs ys)
  simp [shiftCand, hw, hrun, hr]

/-! ## Extract / insert -/

theorem getD_map_laneVal (w : IntWidth) (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length) :
    (xs.map (laneVal w)).getD i .poison = laneVal w xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem extractInsertCand_contract : simdExtractInsertContract extractCand insertCand := by
  intro s xs i v hs hx hv
  obtain ⟨w, hw, hwb⟩ := elemWidth_of_portable hs
  have hb := lanes_bounds_of_portable hs
  have ha := evalTyped_vecReg (unaryInitial_a w xs) s.lanes
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have hi64 : i < 2 ^ 64 := by
      have : (32 : Nat) < 2 ^ 64 := by decide
      omega
    have hix : i < xs.length := by rw [hx.1]; exact hi
    have hn : ¬ s.lanes ≤ i := by omega
    have he := step_extract (unaryInitial w xs) outReg s.lanes w (.reg aReg) _ i hi64 ha
    have hins := step_insert (unaryInitial w xs) outReg s.lanes w (.reg aReg) (laneOp w v) _ i
      hi64 ha
    simp only [hn, ite_false, getD_map_laneVal w xs i hix] at he hins
    constructor
    · have hcl : s.elem.clamp xs[i] = xs[i] := hx.2 _ (List.getElem_mem hix)
      simp [extractCand, hw, show ¬ 2 ^ 64 ≤ i by omega, extractInstr, runSeq_cons [] he,
        runSeq_nil, readScalar, readScalarAt, lookup_bind_self, scalarLaneOfVal,
        laneOfVal_laneVal hwb hcl, List.getElem?_eq_getElem hix]
    · have hset : (xs.map (laneVal w)).set i (laneVal w v) = (xs.set i v).map (laneVal w) :=
        (List.map_set ..).symm
      have hev : evalTypedOperand (unaryInitial w xs) (.int w) (laneOp w v) = laneVal w v := rfl
      simp only [hev, hset] at hins
      have hcl : ∀ z ∈ xs.set i v, s.elem.clamp z = z := by
        intro z hz
        rcases List.mem_or_eq_of_mem_set hz with hz | rfl
        · exact hx.2 z hz
        · exact hv
      have hr := readVec_of hwb (st := bindReg (unaryInitial w xs) outReg (vecVal w (xs.set i v)))
        (lookup_bind_self _ _ _) hcl
      simp only [vecVal, ← hset] at hr
      simp [insertCand, hw, show ¬ 2 ^ 64 ≤ i by omega, insertInstrs, runSeq_cons [] hins,
        runSeq_nil, hr]
  · constructor
    · by_cases h64 : 2 ^ 64 ≤ i
      · simp [extractCand, hw, h64]
      · have he := step_extract (unaryInitial w xs) outReg s.lanes w (.reg aReg) _ i
          (by omega) ha
        simp only [hi, ite_true] at he
        simp [extractCand, hw, h64, extractInstr, runSeq_cons [] he, runSeq_nil, readScalar,
          readScalarAt, lookup_bind_self, scalarLaneOfVal, laneOfVal]
    · by_cases h64 : 2 ^ 64 ≤ i
      · simp [insertCand, hw, h64]
      · have hins := step_insert (unaryInitial w xs) outReg s.lanes w (.reg aReg) (laneOp w v) _
          i (by omega) ha
        simp only [hi, ite_true] at hins
        simp [insertCand, hw, h64, insertInstrs, runSeq_cons [] hins, runSeq_nil, readVec,
          lookup_bind_self, lanesOfVal, LLVMVal.toList?]

/-! ## Shuffle -/

theorem shuffleCand_eq (s : VecShape) (xs ys : List (BitVec 64)) (mask : List Nat) :
    shuffleCand s xs ys mask = (elemWidth s.elem).bind fun w =>
      (shuffleInstr w s.lanes mask).bind fun ins =>
        (runSeq (binInitial w xs ys) ins).bind (readVec s.elem) := rfl

theorem shuffleInstr_of_lt {w : IntWidth} {n : Nat} {mask : List Nat}
    (h : ∀ j ∈ mask, j < 2 ^ 32) :
    shuffleInstr w n mask =
      some [.shufflevector outReg n n (.int w) (.reg aReg) (.reg bReg) mask] := by
  have hall : mask.all (fun j => decide (j < 2 ^ 32)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]; exact h
  simp [shuffleInstr, hall]

theorem shuffleCand_contract : simdShuffleContract shuffleCand := by
  intro s xs ys mask hs hx hy
  obtain ⟨w, hw, hwb⟩ := elemWidth_of_portable hs
  have hLen : (xs ++ ys).length = 2 * s.lanes := by simp [hx.1, hy.1]; omega
  have ha := evalTyped_vecReg (binInitial_a w xs ys) s.lanes
  have hb := evalTyped_vecReg (binInitial_b w xs ys) s.lanes
  have hst := step_shuffle (binInitial w xs ys) outReg s.lanes s.lanes (.int w) _ _ _ _ mask ha hb
  rw [← List.map_append] at hst
  have h32 := (lanes_bounds_of_portable hs).2
  have hrun : runSeq (binInitial w xs ys)
      [.shufflevector outReg s.lanes s.lanes (.int w) (.reg aReg) (.reg bReg) mask] =
      some (bindReg (binInitial w xs ys) outReg (LLVMVal.agg (mask.map fun i =>
        ((xs ++ ys).map (laneVal w)).getD i .poison))) := by
    rw [runSeq_cons [] hst]; rfl
  refine ⟨fun hAll => ?_, fun ⟨j, hj, hge⟩ => ?_⟩
  · have hmap : (mask.map fun i => ((xs ++ ys).map (laneVal w)).getD i .poison) =
        (mask.map fun j => (xs ++ ys).getD j 0).map (laneVal w) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j hj
      have hjl : j < (xs ++ ys).length := by have := hAll j hj; omega
      simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some]
    have hcl : ∀ z ∈ mask.map (fun j => (xs ++ ys).getD j 0), s.elem.clamp z = z := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      have hjl : j < (xs ++ ys).length := by have := hAll j hj; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
      rcases List.mem_append.mp (List.getElem_mem hjl) with hm | hm
      · exact hx.2 _ hm
      · exact hy.2 _ hm
    have hr := readVec_of hwb (st := bindReg (binInitial w xs ys) outReg
      (vecVal w (mask.map fun j => (xs ++ ys).getD j 0))) (lookup_bind_self _ _ _) hcl
    refine ⟨mask.map fun j => (xs ++ ys).getD j 0, ?_, by simp, fun k j hk => ?_⟩
    · have hg := shuffleInstr_of_lt (w := w) (n := s.lanes) (mask := mask)
        (fun j hj => by have := hAll j hj; omega)
      rw [shuffleCand_eq, hw]
      simp only [Option.bind, hg, hrun, hmap]
      exact hr
    · have hjlt : j < 2 * s.lanes := hAll j (List.mem_of_getElem? hk)
      have hjl : j < (xs ++ ys).length := by omega
      simp [hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
  · have hpoisonJ : ((xs ++ ys).map (laneVal w)).getD j .poison = .poison := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; omega)]
      rfl
    have hpos : (mask.map fun i => ((xs ++ ys).map (laneVal w)).getD i .poison).mapM
        (laneOfVal s.elem) = none :=
      mapM_none_of_mem (a := LLVMVal.poison) (List.mem_map.mpr ⟨j, hj, hpoisonJ⟩) rfl
    by_cases hall : ∀ j ∈ mask, j < 2 ^ 32
    · rw [shuffleCand_eq, hw]
      simp only [Option.bind, shuffleInstr_of_lt hall, hrun, readVec, lookup_bind_self,
        lanesOfVal, toList_agg, hpos]
    · have hne : mask.all (fun j => decide (j < 2 ^ 32)) = false :=
        Bool.eq_false_iff.mpr fun hb => hall (by simpa only [List.all_eq_true, decide_eq_true_eq] using hb)
      have hg : shuffleInstr w s.lanes mask = none := by simp [shuffleInstr, hne]
      rw [shuffleCand_eq, hw]
      simp only [Option.bind, hg]

/-! ## Reductions -/

theorem step_reduceScalar (op : ReduceOp) {t : ScalarTy} {w : IntWidth}
    (hw : elemWidth t = some w) (st : ExecState) (d : RegName) (A B : Operand) (a b : BitVec 64)
    (hA : evalOperand st A = laneVal w a) (hB : evalOperand st B = laneVal w b) :
    stepInstrBy noCall st (reduceScalarInstr (reduceOpToVBinOp op) d w A B) =
      .inr (bindReg st d (laneVal w (laneFn op.toLaneOp t a b))) := by
  have hle := (elemWidth_le hw).1
  rw [laneVal_eq] at hA hB
  rw [laneVal_eq]
  cases op <;>
    simp [reduceScalarInstr, reduceOpToVBinOp, laneOpToVBinOp, stepInstrBy, hA, hB, binResult, flagsOverflow, ReduceOp.toLaneOp,
      laneFn, setWidth_clamp hw, BitVec.setWidth_add _ _ hle, BitVec.setWidth_mul _ _ hle,
      BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor]

theorem extReg_ne_accReg (j k : Nat) : extReg j ≠ accReg k := by
  intro h; have := tmpName_inj h; omega

theorem accReg_ne_aReg (k : Nat) : accReg k ≠ aReg := (tmpName_ne_fixed _).1

theorem extReg_ne_aReg (k : Nat) : extReg k ≠ aReg := (tmpName_ne_fixed _).1

theorem reduceGo_sim (op : ReduceOp) {t : ScalarTy} {w : IntWidth} (hw : elemWidth t = some w)
    (n : Nat) (hn64 : n < 2 ^ 64) (xs : List (BitVec 64)) (hxs : xs.length = n) :
    ∀ (m k : Nat) (st : ExecState) (acc : BitVec 64), 1 ≤ k → k + m = n →
      lookupReg st aReg = some (vecVal w xs) →
      lookupReg st (accReg (k - 1)) = some (laneVal w acc) →
      ∃ st', runSeq st (reduceGo (reduceOpToVBinOp op) w n k m) = some st' ∧
        lookupReg st' (accReg (k + m - 1)) =
          some (laneVal w ((xs.drop k).foldl (laneFn op.toLaneOp t) acc))
  | 0, k, st, acc, _, hkm, _, hacc => by
    refine ⟨st, rfl, ?_⟩
    have : xs.drop k = [] := List.drop_eq_nil_of_le (by omega)
    simpa [this] using hacc
  | m + 1, k, st, acc, hk1, hkm, ha, hacc => by
    have hkx : k < xs.length := by omega
    have he := step_extract st (extReg k) n w (.reg aReg) _ k (by omega)
      (evalTyped_vecReg ha n)
    simp only [show ¬ n ≤ k by omega, ite_false, getD_map_laneVal w xs k hkx] at he
    have hA : evalOperand (bindReg st (extReg k) (laneVal w xs[k])) (.reg (accReg (k - 1))) =
        laneVal w acc := by
      show (lookupReg _ (accReg (k - 1))).getD .poison = _
      rw [lookup_bind_ne (extReg_ne_accReg _ _), hacc]; rfl
    have hB : evalOperand (bindReg st (extReg k) (laneVal w xs[k])) (.reg (extReg k)) =
        laneVal w xs[k] := by
      show (lookupReg _ (extReg k)).getD .poison = _
      rw [lookup_bind_self]; rfl
    have hs := step_reduceScalar op hw _ (accReg k) _ _ _ _ hA hB
    have h2a : lookupReg (bindReg (bindReg st (extReg k) (laneVal w xs[k])) (accReg k)
        (laneVal w (laneFn op.toLaneOp t acc xs[k]))) aReg = some (vecVal w xs) := by
      rw [lookup_bind_ne (accReg_ne_aReg _), lookup_bind_ne (extReg_ne_aReg _), ha]
    have h2acc : lookupReg (bindReg (bindReg st (extReg k) (laneVal w xs[k])) (accReg k)
        (laneVal w (laneFn op.toLaneOp t acc xs[k]))) (accReg (k + 1 - 1)) =
        some (laneVal w (laneFn op.toLaneOp t acc xs[k])) := by
      rw [Nat.add_sub_cancel, lookup_bind_self]
    obtain ⟨st', hrun, hres⟩ := reduceGo_sim op hw n hn64 xs hxs m (k + 1) _ _ (by omega)
      (by omega) h2a h2acc
    refine ⟨st', ?_, ?_⟩
    · rw [reduceGo, runSeq_cons _ he, runSeq_cons _ hs]; exact hrun
    · rw [show k + (m + 1) - 1 = k + 1 + m - 1 by omega, hres, List.drop_eq_getElem_cons hkx]
      rfl

theorem foldlM_total {f : BitVec 64 → BitVec 64 → Option (BitVec 64)}
    {g : BitVec 64 → BitVec 64 → BitVec 64} (h : ∀ a b, f a b = some (g a b)) :
    ∀ (l : List (BitVec 64)) (a : BitVec 64), l.foldlM f a = some (l.foldl g a)
  | [], _ => rfl
  | x :: l, a => by simp [List.foldlM, h, foldlM_total h l]

theorem foldl_clamped {t : ScalarTy} {g : BitVec 64 → BitVec 64 → BitVec 64}
    (hg : ∀ a b, t.clamp (g a b) = g a b) :
    ∀ (l : List (BitVec 64)) (a : BitVec 64), t.clamp a = a → t.clamp (l.foldl g a) = l.foldl g a
  | [], _, ha => ha
  | _ :: l, _, _ => foldl_clamped hg l _ (hg _ _)

theorem reduceCand_contract : simdReduceContract reduceCand := by
  intro op s xs hs hx
  obtain ⟨w, hw, hwb⟩ := elemWidth_of_portable hs
  obtain ⟨hpos, h32⟩ := lanes_bounds_of_portable hs
  have hn64 : s.lanes < 2 ^ 64 := by
    have : (32 : Nat) < 2 ^ 64 := by decide
    omega
  obtain ⟨x0, rest, rfl⟩ : ∃ x0 rest, xs = x0 :: rest := by
    cases xs with
    | nil => have := hx.1; simp at this; omega
    | cons a l => exact ⟨a, l, rfl⟩
  have ha := evalTyped_vecReg (unaryInitial_a w (x0 :: rest)) s.lanes
  have he := step_extract (unaryInitial w (x0 :: rest)) (accReg 0) s.lanes w (.reg aReg) _ 0
    (by decide) ha
  simp only [show ¬ s.lanes ≤ 0 by omega, ite_false,
    getD_map_laneVal w (x0 :: rest) 0 (by simp), List.getElem_cons_zero] at he
  have h1a : lookupReg (bindReg (unaryInitial w (x0 :: rest)) (accReg 0) (laneVal w x0)) aReg =
      some (vecVal w (x0 :: rest)) := by
    rw [lookup_bind_ne (accReg_ne_aReg _)]; exact unaryInitial_a w _
  have h1acc : lookupReg (bindReg (unaryInitial w (x0 :: rest)) (accReg 0) (laneVal w x0))
      (accReg (1 - 1)) = some (laneVal w x0) := lookup_bind_self _ _ _
  obtain ⟨st', hrun, hres⟩ := reduceGo_sim op hw s.lanes hn64 (x0 :: rest) hx.1 (s.lanes - 1) 1
    _ x0 (Nat.le_refl _) (by omega) h1a h1acc
  rw [show 1 + (s.lanes - 1) - 1 = s.lanes - 1 by omega] at hres
  have hcl : s.elem.clamp (rest.foldl (laneFn op.toLaneOp s.elem) x0) =
      rest.foldl (laneFn op.toLaneOp s.elem) x0 :=
    foldl_clamped (laneFn_clamped _ _) rest x0 (hx.2 x0 (List.mem_cons_self ..))
  have hrun' : runSeq (unaryInitial w (x0 :: rest)) (reduceInstrs (reduceOpToVBinOp op) w s.lanes) = some st' := by
    rw [reduceInstrs, runSeq_cons _ he]; exact hrun
  simp [reduceCand, hw, hrun', readScalarAt, hres, scalarLaneOfVal, laneOfVal_laneVal hwb hcl,
    reduceRef?, foldlM_total (laneRef_laneFn op.toLaneOp s.elem)]

/-! ## Implementation mutants (CONTRIBUTING rule 4)

Each mutant perturbs the lowering and is refuted in the kernel against the frozen
contract it breaks. The shift, extract, shuffle and reduction mutants run the real
emitted LLVM sequences through the evaluator. -/
/-- `<2 x i64>` add as one 128-bit add: lane `0` carries into lane `1`. -/
def carryAddMutant (op : LaneOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) :=
  match op, xs, ys with
  | .add, [x0, x1], [y0, y1] =>
    let r : BitVec 128 := (x1 ++ x0) + (y1 ++ y0)
    some [r.extractLsb' 0 64, r.extractLsb' 64 64]
  | _, _, _ => lanewiseCand op s xs ys

theorem carryAddMutant_not_contract : ¬ simdLanewiseContract carryAddMutant := by
  intro hC
  obtain ⟨zs, hz, _, hLane⟩ :=
    hC .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] (by decide) (by vec_wf) (by vec_wf)
  have hMut : carryAddMutant .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] =
      some [0#64, 1#64] := by decide
  rw [hMut] at hz
  cases hz
  have h1 := hLane 1 (by decide)
  revert h1
  decide

/-- Vector shift without the `bits-1` mask: an over-wide lane amount is `poison`. -/
def unmaskedShiftMutant (op : ShiftOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) := do
  let w ← elemWidth s.elem
  let st ← runSeq (binInitial w xs ys)
    [.vbin outReg (shiftOpToVBinOp op) s.lanes w (.reg aReg) (.reg bReg)]
  readVec s.elem st

theorem unmaskedShiftMutant_not_contract : ¬ simdShiftContract unmaskedShiftMutant := by
  intro hC
  obtain ⟨zs, hz, _⟩ :=
    hC .shl v2i64 [1#64, 1#64] [64#64, 0#64] (by decide) (by vec_wf) (by vec_wf)
  have hMut : unmaskedShiftMutant .shl v2i64 [1#64, 1#64] [64#64, 0#64] = none := by decide
  rw [hMut] at hz
  cases hz

/-- Extract wraps an out-of-range index modulo the lane count. -/
def wrapExtractMutant (s : VecShape) (xs : List (BitVec 64)) (i : Nat) : Option (BitVec 64) :=
  extractCand s xs (i % s.lanes)

theorem wrapExtractMutant_not_contract :
    ¬ simdExtractInsertContract wrapExtractMutant insertCand := by
  intro hC
  have h := ((hC v2i64 [5#64, 6#64] 3 0#64 (by decide) (by vec_wf)
    (by simp [ScalarTy.clamp, ScalarTy.mask64, v2i64])).2 (by decide)).1
  revert h
  decide

/-- Shuffle wraps mask entries modulo `2 * lanes`. -/
def wrapShuffleMutant (s : VecShape) (xs ys : List (BitVec 64)) (mask : List Nat) :
    Option (List (BitVec 64)) :=
  shuffleCand s xs ys (mask.map (· % (2 * s.lanes)))

theorem wrapShuffleMutant_not_contract : ¬ simdShuffleContract wrapShuffleMutant := by
  intro hC
  have h := (hC v2i64 [5#64, 6#64] [7#64, 8#64] [5] (by decide) (by vec_wf) (by vec_wf)).2
    ⟨5, by simp, by decide⟩
  revert h
  decide

/-- Reduction chain that folds only `lanes - 1` lanes (drops the last). -/
def dropLaneReduceMutant (op : ReduceOp) (s : VecShape) (xs : List (BitVec 64)) :
    Option (BitVec 64) := do
  let w ← elemWidth s.elem
  let st ← runSeq (unaryInitial w xs) (reduceInstrs (reduceOpToVBinOp op) w (s.lanes - 1))
  readScalarAt s.elem (accReg (s.lanes - 2)) st

theorem dropLaneReduceMutant_not_contract : ¬ simdReduceContract dropLaneReduceMutant := by
  intro hC
  have h := hC .add v2i64 [1#64, 2#64] (by decide) (by vec_wf)
  revert h
  decide

/-! ## F2 lane emission needs the Wave2 contract

A lane-wise `vbin xor` meets `simdLanewiseContract`, so it agrees with the scalar
`evalPrimOp` reference. The same lowering emitting `vbin or` for `xor` runs through the
LLVM evaluator and disagrees on lane `0` of `[1, 0] ^ [1, 0]`. -/

/-- `xor` lowered to `vbin or` at shape `s`; every other op is the contracted lowering. -/
def wrongVBinXorMutant (op : LaneOp) (s : VecShape) (xs ys : List (BitVec 64)) :
    Option (List (BitVec 64)) :=
  match op with
  | .bxor => do
    let w ← elemWidth s.elem
    let st ← runSeq (binInitial w xs ys) (lanewiseInstrs .or_ w s.lanes)
    readVec s.elem st
  | _ => lanewiseCand op s xs ys

theorem wrongVBinXorMutant_not_contract : ¬ simdLanewiseContract wrongVBinXorMutant := by
  intro hC
  obtain ⟨zs, hz, _, hLane⟩ :=
    hC .bxor v2i64 [1#64, 0#64] [1#64, 0#64] (by decide) (by vec_wf) (by vec_wf)
  have hMut : wrongVBinXorMutant .bxor v2i64 [1#64, 0#64] [1#64, 0#64] = some [1#64, 0#64] := by
    decide
  rw [hMut] at hz
  cases hz
  have h0 := hLane 0 (by decide)
  revert h0
  decide

/-- The contracted lane-wise `vbin xor` agrees with the scalar reference on that vector. -/
theorem lanewise_vbin_agrees_unit :
    lanewiseCand .bxor v2i64 [1#64, 0#64] [1#64, 0#64] = some [0#64, 0#64] ∧
      laneAt (.bxor .i64) .i64 [1#64, 0#64] [1#64, 0#64] 0 = some 0#64 := by
  decide

end LeanNative.Proofs.SimdLowering
