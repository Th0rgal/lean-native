import LeanNative.Semantics.RV32Leaf
import LeanNative.Semantics.RV32SymByte

set_option autoImplicit false

namespace LeanNative.RV32Anf

open RV32Leaf

/-! ### 32-bit Little-Endian Byte Packing and Symbolic Words (`SymWord`) -/

def pack4 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

def byteOf (v : UInt32) (j : Nat) : UInt8 := (v >>> UInt32.ofNat (8 * j)).toUInt8

inductive SymWord where
  | const (v : UInt32)
  | saved (id : Nat)
  | sym (b0 b1 b2 b3 : SymByte)
  deriving DecidableEq, Repr

def SymWord.eval (env : Nat → Bool) (sav : Nat → UInt32) : SymWord → UInt32
  | .const v => v
  | .saved id => sav id
  | .sym b0 b1 b2 b3 => pack4 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env)

def SymWord.ofBytes (b0 b1 b2 b3 : SymByte) : SymWord :=
  match b0, b1, b2, b3 with
  | .const v0, .const v1, .const v2, .const v3 => .const (pack4 v0 v1 v2 v3)
  | _, _, _, _ => .sym b0 b1 b2 b3

def SymWord.ofByte (b : SymByte) : SymWord :=
  match b with | .const v => .const v.toUInt32 | _ => .sym b .zero .zero .zero

def SymWord.toByte? : SymWord → Option SymByte
  | .const v => some (.const v.toUInt8) | .sym b0 _ _ _ => some b0 | .saved _ => none

def SymWord.toBytes? : SymWord → Option (SymByte × SymByte × SymByte × SymByte)
  | .const v => some (.const (byteOf v 0), .const (byteOf v 1), .const (byteOf v 2), .const (byteOf v 3))
  | .sym b0 b1 b2 b3 => some (b0, b1, b2, b3)
  | .saved _ => none

def SymWord.xor? (a b : SymWord) : Option SymWord :=
  match a, b with
  | .const x, .const y => some (.const (x ^^^ y))
  | .const 0, y => some y | x, .const 0 => some x
  | _, _ => do
    let (a0, a1, a2, a3) ← a.toBytes?; let (b0, b1, b2, b3) ← b.toBytes?
    return .ofBytes (a0.xor b0) (a1.xor b1) (a2.xor b2) (a3.xor b3)

def SymWord.and? (a b : SymWord) : Option SymWord :=
  match a, b with
  | .const x, .const y => some (.const (x &&& y))
  | .const 0, _ => some (.const 0) | _, .const 0 => some (.const 0)
  | .const 0xffffffff, y => some y | x, .const 0xffffffff => some x
  | _, _ => do
    let (a0, a1, a2, a3) ← a.toBytes?; let (b0, b1, b2, b3) ← b.toBytes?
    let r0 ← a0.and? b0; let r1 ← a1.and? b1; let r2 ← a2.and? b2; let r3 ← a3.and? b3
    return .ofBytes r0 r1 r2 r3

def SymWord.or? (a b : SymWord) : Option SymWord :=
  match a, b with
  | .const x, .const y => some (.const (x ||| y))
  | .const 0, y => some y | x, .const 0 => some x
  | .const 0xffffffff, _ => some (.const 0xffffffff) | _, .const 0xffffffff => some (.const 0xffffffff)
  | _, _ => do
    let (a0, a1, a2, a3) ← a.toBytes?; let (b0, b1, b2, b3) ← b.toBytes?
    let r0 ← a0.or? b0; let r1 ← a1.or? b1; let r2 ← a2.or? b2; let r3 ← a3.or? b3
    return .ofBytes r0 r1 r2 r3

/-! ### Bit-Level Packing Lemmas -/

theorem bv_ge {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) : x.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))

theorem toUInt32_getLsbD (b : UInt8) (i : Nat) :
    b.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && b.toBitVec.getLsbD i) := by
  have h : b.toUInt32.toBitVec = b.toBitVec.setWidth 32 := rfl
  rw [h, BitVec.getLsbD_setWidth]; by_cases h32 : i < 32
  · by_cases h8 : i < 8
    · simp [h32, h8]
    · simp [h32, h8, bv_ge b.toBitVec (i := i) (by omega)]
  · simp [h32, show ¬(i < 8) by omega]

theorem uint32_shl_getLsbD (x y : UInt32) (i : Nat) (hi : i < 32) :
    (x <<< y).toBitVec.getLsbD i =
      (decide (y.toNat % 32 ≤ i) && x.toBitVec.getLsbD (i - y.toNat % 32)) := by
  rw [UInt32.toBitVec_shiftLeft]
  have hmod : (y.toBitVec % 32).toNat = y.toNat % 32 := by simp [BitVec.toNat_umod]
  change (x.toBitVec <<< (y.toBitVec % 32).toNat).getLsbD i = _
  rw [BitVec.getLsbD_shiftLeft, hmod]
  by_cases hlt : i < y.toNat % 32
  · simp [hi, hlt, show ¬(y.toNat % 32 ≤ i) by omega]
  · simp [hi, hlt, show y.toNat % 32 ≤ i by omega]

theorem uint32_shr_getLsbD (x y : UInt32) (i : Nat) :
    (x >>> y).toBitVec.getLsbD i = x.toBitVec.getLsbD (y.toNat % 32 + i) := by
  rw [UInt32.toBitVec_shiftRight]
  have hmod : (y.toBitVec % 32).toNat = y.toNat % 32 := by simp [BitVec.toNat_umod]
  change (x.toBitVec >>> (y.toBitVec % 32).toNat).getLsbD i = _
  rw [BitVec.getLsbD_ushiftRight, hmod]

theorem pack4_getLsbD (v0 v1 v2 v3 : UInt8) (i : Nat) (hi : i < 32) :
    (pack4 v0 v1 v2 v3).toBitVec.getLsbD i =
      if i < 8 then v0.toBitVec.getLsbD i else if i < 16 then v1.toBitVec.getLsbD (i - 8)
      else if i < 24 then v2.toBitVec.getLsbD (i - 16) else v3.toBitVec.getLsbD (i - 24) := by
  simp only [pack4, UInt32.toBitVec_or, BitVec.getLsbD_or,
    uint32_shl_getLsbD _ _ i hi, toUInt32_getLsbD]
  have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
  have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
  have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
  rw [h8, h16, h24]
  by_cases c0 : i < 8
  · simp only [c0, ite_true, decide_true, Bool.true_and, show ¬(8 ≤ i) by omega,
      show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, decide_false, Bool.false_and, Bool.or_false]
  · by_cases c1 : i < 16
    · simp only [c0, c1, ite_false, ite_true, decide_false, decide_true, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.or_false, show 8 ≤ i by omega, show i - 8 < 8 by omega,
        show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · by_cases c2 : i < 24
      · simp only [c0, c1, c2, ite_false, ite_true, decide_false, decide_true, Bool.false_and, Bool.true_and,
          Bool.false_or, Bool.or_false, show ¬(i - 8 < 8) by omega, show 16 ≤ i by omega,
          show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega, Bool.and_false]
      · simp only [c0, c1, c2, ite_false, decide_false, decide_true, Bool.false_and, Bool.true_and,
          Bool.false_or, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show 24 ≤ i by omega, show i - 24 < 8 by omega, Bool.and_false]

theorem byteOf_getLsbD (v : UInt32) (j k : Nat) (hj : j < 4) (hk : k < 8) :
    (byteOf v j).toBitVec.getLsbD k = v.toBitVec.getLsbD (8 * j + k) := by
  have hmod : (UInt32.ofNat (8 * j)).toNat % 32 = 8 * j := by
    have : (UInt32.ofNat (8 * j)).toNat = 8 * j % 2 ^ 32 := UInt32.toNat_ofNat'
    omega
  change ((v >>> UInt32.ofNat (8 * j)).toBitVec.setWidth 8).getLsbD k = _
  rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, uint32_shr_getLsbD, hmod]

theorem pack4_byteOf (v : UInt32) : pack4 (byteOf v 0) (byteOf v 1) (byteOf v 2) (byteOf v 3) = v := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [pack4_getLsbD _ _ _ _ i hi]
  by_cases c0 : i < 8
  · simp only [c0, ite_true, byteOf_getLsbD v 0 i (by decide) c0, Nat.mul_zero, Nat.zero_add]
  · by_cases c1 : i < 16
    · simp only [c0, c1, ite_false, ite_true, byteOf_getLsbD v 1 (i - 8) (by decide) (by omega)]; congr 1; omega
    · by_cases c2 : i < 24
      · simp only [c0, c1, c2, ite_false, ite_true, byteOf_getLsbD v 2 (i - 16) (by decide) (by omega)]; congr 1; omega
      · simp only [c0, c1, c2, ite_false, byteOf_getLsbD v 3 (i - 24) (by decide) (by omega)]; congr 1; omega

theorem pack4_zero_bytes (v : UInt8) : pack4 v 0 0 0 = v.toUInt32 := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [pack4_getLsbD _ _ _ _ i hi, toUInt32_getLsbD]
  by_cases c0 : i < 8; · simp only [c0, ite_true, decide_true, Bool.true_and]
  · by_cases c1 : i < 16 <;> simp [c0, c1]

theorem toUInt8_pack4 (v0 v1 v2 v3 : UInt8) : (pack4 v0 v1 v2 v3).toUInt8 = v0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  change ((pack4 v0 v1 v2 v3).toBitVec.setWidth 8).getLsbD k = _
  rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, pack4_getLsbD _ _ _ _ k (by omega)]
  simp only [hk, ite_true]

/-! ### `SymWord` Bitwise Soundness Theorems -/

theorem SymWord.eval_ofBytes (env : Nat → Bool) (sav : Nat → UInt32) (b0 b1 b2 b3 : SymByte) :
    (SymWord.ofBytes b0 b1 b2 b3).eval env sav =
      pack4 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env) := by
  unfold SymWord.ofBytes; split <;> rfl

theorem SymWord.eval_ofByte (env : Nat → Bool) (sav : Nat → UInt32) (b : SymByte) :
    (SymWord.ofByte b).eval env sav = (b.eval env).toUInt32 := by
  cases b with | const _ => rfl | bits _ _ _ _ _ _ _ _ => exact pack4_zero_bytes _

theorem SymWord.eval_toByte? (env : Nat → Bool) (sav : Nat → UInt32) {w : SymWord} {b : SymByte}
    (h : w.toByte? = some b) : b.eval env = (w.eval env sav).toUInt8 := by
  cases w with | const _ => cases h; rfl | saved _ => cases h | sym _ _ _ _ => cases h; exact (toUInt8_pack4 _ _ _ _).symm

theorem SymWord.eval_toBytes? (env : Nat → Bool) (sav : Nat → UInt32) {w : SymWord}
    {b0 b1 b2 b3 : SymByte} (h : w.toBytes? = some (b0, b1, b2, b3)) :
    pack4 (b0.eval env) (b1.eval env) (b2.eval env) (b3.eval env) = w.eval env sav := by
  cases w with | const v => cases h; exact pack4_byteOf v | saved _ => cases h | sym _ _ _ _ => cases h; rfl

private theorem pack4_bitwise (op8 : UInt8 → UInt8 → UInt8) (op32 : UInt32 → UInt32 → UInt32)
    (g : Bool → Bool → Bool)
    (h8 : ∀ x y k, k < 8 → (op8 x y).toBitVec.getLsbD k = g (x.toBitVec.getLsbD k) (y.toBitVec.getLsbD k))
    (h32 : ∀ x y i, i < 32 → (op32 x y).toBitVec.getLsbD i = g (x.toBitVec.getLsbD i) (y.toBitVec.getLsbD i))
    (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    pack4 (op8 a0 b0) (op8 a1 b1) (op8 a2 b2) (op8 a3 b3) = op32 (pack4 a0 a1 a2 a3) (pack4 b0 b1 b2 b3) := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [pack4_getLsbD _ _ _ _ i hi, h32 _ _ i hi, pack4_getLsbD _ _ _ _ i hi, pack4_getLsbD _ _ _ _ i hi]
  by_cases c0 : i < 8; · simp only [c0, ite_true, h8 _ _ i c0]
  · by_cases c1 : i < 16; · simp only [c0, c1, ite_false, ite_true, h8 _ _ (i - 8) (by omega)]
    · by_cases c2 : i < 24; · simp only [c0, c1, c2, ite_false, ite_true, h8 _ _ (i - 16) (by omega)]
      · simp only [c0, c1, c2, ite_false, h8 _ _ (i - 24) (by omega)]

private theorem allOnes32_lsb (i : Nat) (hi : i < 32) : (0xffffffff : UInt32).toBitVec.getLsbD i = true := by
  have : ∀ k : Fin 32, (0xffffffff : UInt32).toBitVec.getLsbD k.val = true := by decide
  exact this ⟨i, hi⟩

private theorem uint32_ff_and (x : UInt32) : (0xffffffff : UInt32) &&& x = x := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, allOnes32_lsb i hi, Bool.true_and]

private theorem uint32_ff_or (x : UInt32) : (0xffffffff : UInt32) ||| x = 0xffffffff := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [UInt32.toBitVec_or, BitVec.getLsbD_or, allOnes32_lsb i hi, Bool.true_or]

theorem SymWord.eval_xor? (env : Nat → Bool) (sav : Nat → UInt32) {a b c : SymWord}
    (h : a.xor? b = some c) : c.eval env sav = a.eval env sav ^^^ b.eval env sav := by
  unfold SymWord.xor? at h; split at h
  · cases h; rfl
  · cases h; simp [SymWord.eval]
  · cases h; simp [SymWord.eval]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨⟨a0, a1, a2, a3⟩, ha, ⟨b0, b1, b2, b3⟩, hb, rfl⟩
    rw [SymWord.eval_ofBytes, SymByte.eval_xor, SymByte.eval_xor, SymByte.eval_xor, SymByte.eval_xor,
      ← SymWord.eval_toBytes? env sav ha, ← SymWord.eval_toBytes? env sav hb]
    exact pack4_bitwise (· ^^^ ·) (· ^^^ ·) Bool.xor
      (fun _ _ _ _ => by rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor])
      (fun _ _ _ _ => by rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor]) _ _ _ _ _ _ _ _

theorem SymWord.eval_and? (env : Nat → Bool) (sav : Nat → UInt32) {a b c : SymWord}
    (h : a.and? b = some c) : c.eval env sav = (a.eval env sav &&& b.eval env sav) := by
  unfold SymWord.and? at h; split at h
  · cases h; rfl
  · cases h; simp [SymWord.eval]
  · cases h; simp [SymWord.eval]
  · cases h; exact (uint32_ff_and _).symm
  · cases h; rw [UInt32.and_comm]; exact (uint32_ff_and _).symm
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨⟨a0, a1, a2, a3⟩, ha, ⟨b0, b1, b2, b3⟩, hb, r0, h0, r1, h1, r2, h2, r3, h3, rfl⟩
    rw [SymWord.eval_ofBytes, SymByte.eval_and? env h0, SymByte.eval_and? env h1,
      SymByte.eval_and? env h2, SymByte.eval_and? env h3,
      ← SymWord.eval_toBytes? env sav ha, ← SymWord.eval_toBytes? env sav hb]
    exact pack4_bitwise (· &&& ·) (· &&& ·) and
      (fun _ _ _ _ => by rw [UInt8.toBitVec_and, BitVec.getLsbD_and])
      (fun _ _ _ _ => by rw [UInt32.toBitVec_and, BitVec.getLsbD_and]) _ _ _ _ _ _ _ _

theorem SymWord.eval_or? (env : Nat → Bool) (sav : Nat → UInt32) {a b c : SymWord}
    (h : a.or? b = some c) : c.eval env sav = (a.eval env sav ||| b.eval env sav) := by
  unfold SymWord.or? at h; split at h
  · cases h; rfl
  · cases h; simp [SymWord.eval]
  · cases h; simp [SymWord.eval]
  · cases h; exact (uint32_ff_or _).symm
  · cases h; rw [UInt32.or_comm]; exact (uint32_ff_or _).symm
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨⟨a0, a1, a2, a3⟩, ha, ⟨b0, b1, b2, b3⟩, hb, r0, h0, r1, h1, r2, h2, r3, h3, rfl⟩
    rw [SymWord.eval_ofBytes, SymByte.eval_or? env h0, SymByte.eval_or? env h1,
      SymByte.eval_or? env h2, SymByte.eval_or? env h3,
      ← SymWord.eval_toBytes? env sav ha, ← SymWord.eval_toBytes? env sav hb]
    exact pack4_bitwise (· ||| ·) (· ||| ·) or
      (fun _ _ _ _ => by rw [UInt8.toBitVec_or, BitVec.getLsbD_or])
      (fun _ _ _ _ => by rw [UInt32.toBitVec_or, BitVec.getLsbD_or]) _ _ _ _ _ _ _ _

end LeanNative.RV32Anf
