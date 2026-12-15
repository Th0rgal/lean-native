import LeanNative.Semantics.RV32SymWord

set_option autoImplicit false

namespace LeanNative.RV32Anf

open RV32Leaf

/-! ### Symbolic 32-bit Shifts and `RV32Leaf.Op` Dispatch -/

def wBit (b0 b1 b2 b3 : SymByte) (i : Nat) : Anf :=
  if i < 8 then b0.bit i else if i < 16 then b1.bit (i - 8)
  else if i < 24 then b2.bit (i - 16) else if i < 32 then b3.bit (i - 24) else .zero

def mkShlByte (b0 b1 b2 b3 : SymByte) (k base : Nat) : SymByte :=
  let f (m : Nat) : Anf := let i := base + m; if i < k then .zero else wBit b0 b1 b2 b3 (i - k)
  SymByte.ofBits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

def mkShrByte (b0 b1 b2 b3 : SymByte) (k base : Nat) : SymByte :=
  let f (m : Nat) : Anf := let i := base + m + k; if i < 32 then wBit b0 b1 b2 b3 i else .zero
  SymByte.ofBits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

def SymWord.shl? (a : SymWord) (sh : UInt32) : Option SymWord :=
  let k := (sh &&& 31).toNat
  match a with
  | .const x => some (.const (x <<< (sh &&& 31)))
  | .saved id => if k == 0 then some (.saved id) else none
  | .sym b0 b1 b2 b3 =>
    match k with
    | 0 => some (.sym b0 b1 b2 b3)
    | 8 => some (.ofBytes .zero b0 b1 b2)
    | 16 => some (.ofBytes .zero .zero b0 b1)
    | 24 => some (.ofBytes .zero .zero .zero b0)
    | _ => some (.ofBytes (mkShlByte b0 b1 b2 b3 k 0) (mkShlByte b0 b1 b2 b3 k 8)
                          (mkShlByte b0 b1 b2 b3 k 16) (mkShlByte b0 b1 b2 b3 k 24))

def SymWord.shr? (a : SymWord) (sh : UInt32) : Option SymWord :=
  let k := (sh &&& 31).toNat
  match a with
  | .const x => some (.const (x >>> (sh &&& 31)))
  | .saved id => if k == 0 then some (.saved id) else none
  | .sym b0 b1 b2 b3 =>
    match k with
    | 0 => some (.sym b0 b1 b2 b3)
    | 8 => some (.ofBytes b1 b2 b3 .zero)
    | 16 => some (.ofBytes b2 b3 .zero .zero)
    | 24 => some (.ofBytes b3 .zero .zero .zero)
    | _ => some (.ofBytes (mkShrByte b0 b1 b2 b3 k 0) (mkShrByte b0 b1 b2 b3 k 8)
                          (mkShrByte b0 b1 b2 b3 k 16) (mkShrByte b0 b1 b2 b3 k 24))

def SymWord.evalOp? (op : Op) (a b : SymWord) : Option SymWord :=
  match op, a, b with
  | _, .const x, .const y => some (.const (op.eval x y))
  | .add, .const 0, y => some y | .add, x, .const 0 => some x | .sub, x, .const 0 => some x
  | .xor, x, y => x.xor? y | .and, x, y => x.and? y | .or, x, y => x.or? y
  | .sll, x, .const s => x.shl? s | .srl, x, .const s => x.shr? s
  | _, _, _ => none

private theorem eval_wBit (env : Nat → Bool) (b0 b1 b2 b3 : SymByte) (i : Nat) (hi : i < 32) :
    (wBit b0 b1 b2 b3 i).eval env =
      (pack4 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env)).toBitVec.getLsbD i := by
  rw [pack4_getLsbD _ _ _ _ i hi]; unfold wBit
  by_cases c0 : i < 8; · simp only [c0, ite_true, SymByte.eval_bit env b0 i c0]
  · by_cases c1 : i < 16; · simp only [c0, c1, ite_false, ite_true, SymByte.eval_bit env b1 (i - 8) (by omega)]
    · by_cases c2 : i < 24; · simp only [c0, c1, c2, ite_false, ite_true, SymByte.eval_bit env b2 (i - 16) (by omega)]
      · simp only [c0, c1, c2, ite_false, hi, ite_true, SymByte.eval_bit env b3 (i - 24) (by omega)]

private theorem eval_shlBit (env : Nat → Bool) (b0 b1 b2 b3 : SymByte) (k i : Nat) (hi : i < 32) :
    (if i < k then Anf.zero else wBit b0 b1 b2 b3 (i - k)).eval env =
      (decide (k ≤ i) &&
        (pack4 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env)).toBitVec.getLsbD (i - k)) := by
  by_cases hlt : i < k
  · simp [hlt, show ¬(k ≤ i) by omega, Anf.eval_zero]
  · have hle : k ≤ i := by omega
    simp only [hlt, ite_false, hle, decide_true, Bool.true_and]
    exact eval_wBit env b0 b1 b2 b3 (i - k) (by omega)

private theorem eval_shrBit (env : Nat → Bool) (b0 b1 b2 b3 : SymByte) (k i : Nat) :
    (if i + k < 32 then wBit b0 b1 b2 b3 (i + k) else Anf.zero).eval env =
      (pack4 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env)).toBitVec.getLsbD (k + i) := by
  by_cases hlt : i + k < 32
  · simp only [hlt, ite_true, eval_wBit env b0 b1 b2 b3 (i + k) hlt]; congr 1; omega
  · simp only [hlt, ite_false, Anf.eval_zero]; exact (bv_ge _ (by omega)).symm

private theorem eval_mkShlByte_lsb (env : Nat → Bool) (b0 b1 b2 b3 : SymByte) (k base m : Nat)
    (hm : m < 8) (hb : base + m < 32) :
    ((mkShlByte b0 b1 b2 b3 k base).eval env).toBitVec.getLsbD m =
      (decide (k ≤ base + m) &&
        (pack4 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env)).toBitVec.getLsbD (base + m - k)) := by
  rw [mkShlByte, SymByte.eval_ofBits, pack8_getLsbD _ _ _ _ _ _ _ _ m hm]
  match m, hm, hb with
  | 0, _, hb | 1, _, hb | 2, _, hb | 3, _, hb | 4, _, hb | 5, _, hb | 6, _, hb | 7, _, hb =>
    exact eval_shlBit env b0 b1 b2 b3 k _ hb

private theorem eval_mkShrByte_lsb (env : Nat → Bool) (b0 b1 b2 b3 : SymByte) (k base m : Nat) (hm : m < 8) :
    ((mkShrByte b0 b1 b2 b3 k base).eval env).toBitVec.getLsbD m =
      (pack4 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env)).toBitVec.getLsbD (k + (base + m)) := by
  rw [mkShrByte, SymByte.eval_ofBits, pack8_getLsbD _ _ _ _ _ _ _ _ m hm]
  match m, hm with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    exact eval_shrBit env b0 b1 b2 b3 k _

private theorem sh_and_31_lt (sh : UInt32) : (sh &&& 31).toNat < 32 := by
  have hle : (sh &&& 31).toNat ≤ 31 := by
    have h1 : (sh &&& 31).toNat = sh.toNat &&& 31 := UInt32.toNat_and sh 31
    rw [h1]; exact Nat.and_le_right
  omega

theorem SymWord.eval_shl? (env : Nat → Bool) (sav : Nat → UInt32) {a c : SymWord} (sh : UInt32)
    (h : a.shl? sh = some c) : c.eval env sav = a.eval env sav <<< (sh &&& 31) := by
  have hklt := sh_and_31_lt sh; have hmod : (sh &&& 31).toNat % 32 = (sh &&& 31).toNat := Nat.mod_eq_of_lt hklt
  cases a with
  | const _ => cases h; rfl
  | saved id =>
    unfold SymWord.shl? at h; dsimp only at h
    cases hk0 : ((sh &&& 31).toNat == 0) with
    | false => simp only [hk0, Bool.false_eq_true, ite_false] at h; cases h
    | true =>
      simp only [hk0, ite_true, Option.some.injEq] at h; subst h
      have h0 : (sh &&& 31).toNat = 0 := Nat.eq_of_beq_eq_true hk0
      apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [uint32_shl_getLsbD _ _ i hi, hmod, h0]; simp
  | sym b0 b1 b2 b3 =>
    simp only [SymWord.shl?] at h; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [SymWord.eval, uint32_shl_getLsbD _ _ i hi, hmod]; generalize hk : (sh &&& 31).toNat = k at h hklt ⊢
    split at h <;> cases h
    · simp [SymWord.eval]
    · rw [SymWord.eval_ofBytes, pack4_getLsbD _ _ _ _ i hi, pack4_getLsbD _ _ _ _ (i - 8) (by omega)]
      by_cases c0 : i < 8; · simp [c0, show ¬(8 ≤ i) by omega, SymByte.zero, SymByte.eval]
      · by_cases c1 : i < 16; · simp [c0, c1, show 8 ≤ i by omega, show i - 8 < 8 by omega]
        · by_cases c2 : i < 24
          · simp [c0, c1, c2, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega, show i - 8 < 16 by omega, show i - 8 - 8 = i - 16 by omega]
          · simp [c0, c1, c2, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 < 16) by omega, show i - 8 < 24 by omega, show i - 8 - 16 = i - 24 by omega]
    · rw [SymWord.eval_ofBytes, pack4_getLsbD _ _ _ _ i hi, pack4_getLsbD _ _ _ _ (i - 16) (by omega)]
      by_cases c0 : i < 8; · simp [c0, show ¬(16 ≤ i) by omega, SymByte.zero, SymByte.eval]
      · by_cases c1 : i < 16; · simp [c0, c1, show ¬(16 ≤ i) by omega, SymByte.zero, SymByte.eval]
        · by_cases c2 : i < 24; · simp [c0, c1, c2, show 16 ≤ i by omega, show i - 16 < 8 by omega]
          · simp [c0, c1, c2, show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega, show i - 16 < 16 by omega, show i - 16 - 8 = i - 24 by omega]
    · rw [SymWord.eval_ofBytes, pack4_getLsbD _ _ _ _ i hi, pack4_getLsbD _ _ _ _ (i - 24) (by omega)]
      by_cases c0 : i < 8; · simp [c0, show ¬(24 ≤ i) by omega, SymByte.zero, SymByte.eval]
      · by_cases c1 : i < 16; · simp [c0, c1, show ¬(24 ≤ i) by omega, SymByte.zero, SymByte.eval]
        · by_cases c2 : i < 24; · simp [c0, c1, c2, show ¬(24 ≤ i) by omega, SymByte.zero, SymByte.eval]
          · simp [c0, c1, c2, show 24 ≤ i by omega, show i - 24 < 8 by omega]
    · rw [SymWord.eval_ofBytes, pack4_getLsbD _ _ _ _ i hi]
      by_cases c0 : i < 8; · simp only [c0, ite_true, eval_mkShlByte_lsb env b0 b1 b2 b3 k 0 i c0 (by omega), Nat.zero_add]
      · by_cases c1 : i < 16; · simp only [c0, c1, ite_false, ite_true, eval_mkShlByte_lsb env b0 b1 b2 b3 k 8 (i - 8) (by omega) (by omega), show 8 + (i - 8) = i by omega]
        · by_cases c2 : i < 24; · simp only [c0, c1, c2, ite_false, ite_true, eval_mkShlByte_lsb env b0 b1 b2 b3 k 16 (i - 16) (by omega) (by omega), show 16 + (i - 16) = i by omega]
          · simp only [c0, c1, c2, ite_false, eval_mkShlByte_lsb env b0 b1 b2 b3 k 24 (i - 24) (by omega) (by omega), show 24 + (i - 24) = i by omega]

theorem SymWord.eval_shr? (env : Nat → Bool) (sav : Nat → UInt32) {a c : SymWord} (sh : UInt32)
    (h : a.shr? sh = some c) : c.eval env sav = a.eval env sav >>> (sh &&& 31) := by
  have hklt := sh_and_31_lt sh; have hmod : (sh &&& 31).toNat % 32 = (sh &&& 31).toNat := Nat.mod_eq_of_lt hklt
  cases a with
  | const _ => cases h; rfl
  | saved id =>
    unfold SymWord.shr? at h; dsimp only at h
    cases hk0 : ((sh &&& 31).toNat == 0) with
    | false => simp only [hk0, Bool.false_eq_true, ite_false] at h; cases h
    | true =>
      simp only [hk0, ite_true, Option.some.injEq] at h; subst h
      have h0 : (sh &&& 31).toNat = 0 := Nat.eq_of_beq_eq_true hk0
      apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
      rw [uint32_shr_getLsbD, hmod, h0, Nat.zero_add]
  | sym b0 b1 b2 b3 =>
    simp only [SymWord.shr?] at h; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [SymWord.eval, uint32_shr_getLsbD, hmod]; generalize hk : (sh &&& 31).toNat = k at h hklt ⊢
    split at h <;> cases h
    · simp [SymWord.eval]
    · rw [SymWord.eval_ofBytes, pack4_getLsbD _ _ _ _ i hi]
      by_cases c0 : i < 8; · simp only [c0, ite_true, pack4_getLsbD _ _ _ _ (8 + i) (by omega), show ¬(8 + i < 8) by omega, show 8 + i < 16 by omega, ite_false, Nat.add_sub_cancel_left]
      · by_cases c1 : i < 16; · simp only [c0, c1, ite_false, ite_true, pack4_getLsbD _ _ _ _ (8 + i) (by omega), show ¬(8 + i < 8) by omega, show ¬(8 + i < 16) by omega, show 8 + i < 24 by omega, show 8 + i - 16 = i - 8 by omega]
        · by_cases c2 : i < 24; · simp only [c0, c1, c2, ite_false, ite_true, pack4_getLsbD _ _ _ _ (8 + i) (by omega), show ¬(8 + i < 8) by omega, show ¬(8 + i < 16) by omega, show ¬(8 + i < 24) by omega, show 8 + i - 24 = i - 16 by omega]
          · simp [c0, c1, c2, bv_ge _ (by omega : 32 ≤ 8 + i), SymByte.zero, SymByte.eval]
    · rw [SymWord.eval_ofBytes, pack4_getLsbD _ _ _ _ i hi]
      by_cases c0 : i < 8; · simp only [c0, ite_true, pack4_getLsbD _ _ _ _ (16 + i) (by omega), show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega, show 16 + i < 24 by omega, ite_false, Nat.add_sub_cancel_left]
      · by_cases c1 : i < 16; · simp only [c0, c1, ite_false, ite_true, pack4_getLsbD _ _ _ _ (16 + i) (by omega), show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega, show ¬(16 + i < 24) by omega, show 16 + i - 24 = i - 8 by omega]
        · by_cases c2 : i < 24 <;> simp [c0, c1, c2, bv_ge _ (by omega : 32 ≤ 16 + i), SymByte.zero, SymByte.eval]
    · rw [SymWord.eval_ofBytes, pack4_getLsbD _ _ _ _ i hi]
      by_cases c0 : i < 8; · simp only [c0, ite_true, pack4_getLsbD _ _ _ _ (24 + i) (by omega), show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega, show ¬(24 + i < 24) by omega, ite_false, Nat.add_sub_cancel_left]
      · by_cases c1 : i < 16 <;> simp [c0, c1, bv_ge _ (by omega : 32 ≤ 24 + i), SymByte.zero, SymByte.eval]
    · rw [SymWord.eval_ofBytes, pack4_getLsbD _ _ _ _ i hi]
      by_cases c0 : i < 8; · simp only [c0, ite_true, eval_mkShrByte_lsb env b0 b1 b2 b3 k 0 i c0, Nat.zero_add]
      · by_cases c1 : i < 16; · simp only [c0, c1, ite_false, ite_true, eval_mkShrByte_lsb env b0 b1 b2 b3 k 8 (i - 8) (by omega), show 8 + (i - 8) = i by omega]
        · by_cases c2 : i < 24; · simp only [c0, c1, c2, ite_false, ite_true, eval_mkShrByte_lsb env b0 b1 b2 b3 k 16 (i - 16) (by omega), show 16 + (i - 16) = i by omega]
          · simp only [c0, c1, c2, ite_false, eval_mkShrByte_lsb env b0 b1 b2 b3 k 24 (i - 24) (by omega), show 24 + (i - 24) = i by omega]

theorem SymWord.eval_evalOp? (env : Nat → Bool) (sav : Nat → UInt32) (op : Op) {a b c : SymWord}
    (h : evalOp? op a b = some c) : c.eval env sav = op.eval (a.eval env sav) (b.eval env sav) := by
  unfold SymWord.evalOp? at h; split at h
  · cases h; rfl
  · cases h; simp [Op.eval, SymWord.eval]
  · cases h; simp [Op.eval, SymWord.eval]
  · cases h; simp [Op.eval, SymWord.eval]
  · exact SymWord.eval_xor? env sav h
  · exact SymWord.eval_and? env sav h
  · exact SymWord.eval_or? env sav h
  · exact SymWord.eval_shl? env sav _ h
  · exact SymWord.eval_shr? env sav _ h
  · cases h

end LeanNative.RV32Anf
