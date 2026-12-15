import LeanNative.Semantics.RV32BytePath
import LeanNative.Tests.RV32ByteValue

set_option autoImplicit false

namespace LeanNative.RV32ByteValue

open RV32ByteStream RV32Scalar

theorem toUInt8_or (a b : UInt32) : (a ||| b).toUInt8 = a.toUInt8 ||| b.toUInt8 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem toUInt8_xor (a b : UInt32) : (a ^^^ b).toUInt8 = a.toUInt8 ^^^ b.toUInt8 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem shiftRight_or (a b k : UInt32) : (a ||| b) >>> k = (a >>> k) ||| (b >>> k) := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem shiftRight_xor (a b k : UInt32) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem toUInt8_byte_toUInt32 (b : UInt8) : b.toUInt32.toUInt8 = b := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem byte_shr_eq_zero (b : UInt8) (k : UInt32) (hk : 8 ≤ k.toNat ∧ k.toNat < 32) :
    (b.toUInt32 >>> k).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, Nat.mod_eq_of_lt hk.2]; intro _
  have bound : b.toNat < 2 ^ (k.toNat + i) :=
    Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.testBit_lt_two_pow bound

theorem byte_shl_toUInt8 (b : UInt8) (s : UInt32) (hs : 8 ≤ s.toNat ∧ s.toNat < 32) :
    (b.toUInt32 <<< s).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, Nat.mod_eq_of_lt hs.2]; omega

theorem byte_shl_shr_eq (b : UInt8) (s : UInt32) (hs : s.toNat ≤ 24) :
    ((b.toUInt32 <<< s) >>> s).toUInt8 = b := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hs32 : s.toNat < 32 := by omega
  have h1 : s.toNat + i < 32 := by omega
  have h2 : s.toNat ≤ s.toNat + i := by omega
  simp [hi, Nat.mod_eq_of_lt hs32, h1, h2]

theorem byte_shl_shr_gt (b : UInt8) (s k : UInt32) (hk : k.toNat < 32) (h : s.toNat + 8 ≤ k.toNat) :
    ((b.toUInt32 <<< s) >>> k).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hs32 : s.toNat < 32 := by omega
  simp [hi, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hs32]; intro _ _ _
  have bound : b.toNat < 2 ^ (k.toNat + i - s.toNat) :=
    Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.testBit_lt_two_pow bound

theorem byte_shl_shr_lt (b : UInt8) (s k : UInt32) (hs : s.toNat ≤ 24) (hk : k.toNat < 32)
    (h : k.toNat + 8 ≤ s.toNat) : ((b.toUInt32 <<< s) >>> k).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hs32 : s.toNat < 32 := by omega
  simp [hi, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hs32]; omega

theorem bit31_toUInt8 (x : UInt32) : (x <<< 31).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bit31_shr8_toUInt8 (x : UInt32) : ((x <<< 31) >>> 8).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; omega

theorem bit31_shr16_toUInt8 (x : UInt32) : ((x <<< 31) >>> 16).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; omega

theorem bit31_shr24_zero_toUInt8 : (((0 : UInt32) <<< 31) >>> 24).toUInt8 = 0 := by decide +kernel
theorem bit31_shr24_one_toUInt8 : (((1 : UInt32) <<< 31) >>> 24).toUInt8 = 0x80 := by decide +kernel

theorem packLow_xor_bytes (b0 b1 b2 b3 s0 s1 s2 s3 p0 : UInt8) :
    let inputWord := ((b1.toUInt32 <<< 8) ||| (b0.toUInt32 ^^^ p0.toUInt32)) |||
      ((b3.toUInt32 <<< 24) ||| (b2.toUInt32 <<< 16))
    let stateWord := (s0.toUInt32 ||| (s1.toUInt32 <<< 8)) |||
      ((s2.toUInt32 <<< 16) ||| (s3.toUInt32 <<< 24))
    let w := inputWord ^^^ stateWord
    w.toUInt8 = (b0 ^^^ p0) ^^^ s0 ∧
    (w >>> 8).toUInt8 = b1 ^^^ s1 ∧
    (w >>> 16).toUInt8 = b2 ^^^ s2 ∧
    (w >>> 24).toUInt8 = b3 ^^^ s3 := by
  dsimp only
  simp only [toUInt8_xor, toUInt8_or, shiftRight_xor, shiftRight_or, toUInt8_byte_toUInt32,
    byte_shl_toUInt8 _ 8 (by decide), byte_shl_toUInt8 _ 16 (by decide), byte_shl_toUInt8 _ 24 (by decide),
    byte_shr_eq_zero _ 8 (by decide), byte_shr_eq_zero _ 16 (by decide), byte_shr_eq_zero _ 24 (by decide),
    byte_shl_shr_eq _ 8 (by decide), byte_shl_shr_eq _ 16 (by decide), byte_shl_shr_eq _ 24 (by decide),
    byte_shl_shr_gt _ 8 16 (by decide) (by decide), byte_shl_shr_gt _ 8 24 (by decide) (by decide),
    byte_shl_shr_gt _ 16 24 (by decide) (by decide),
    byte_shl_shr_lt _ 16 8 (by decide) (by decide) (by decide),
    byte_shl_shr_lt _ 24 8 (by decide) (by decide) (by decide),
    byte_shl_shr_lt _ 24 16 (by decide) (by decide) (by decide),
    UInt8.or_zero, UInt8.zero_or, UInt8.xor_zero, and_self]

theorem packHigh_xor_bytes (b4 b5 b6 b7 s4 s5 s6 s7 : UInt8) (pad : Bool) :
    let p32 : UInt32 := if pad then 1 else 0
    let stateWord := ((s5.toUInt32 <<< 8) ||| s4.toUInt32) |||
      ((s7.toUInt32 <<< 24) ||| (s6.toUInt32 <<< 16))
    let inputWord := ((p32 <<< 31) ^^^ (b7.toUInt32 <<< 24)) |||
      ((b6.toUInt32 <<< 16) ||| ((b5.toUInt32 <<< 8) ||| b4.toUInt32))
    let w := stateWord ^^^ inputWord
    w.toUInt8 = s4 ^^^ b4 ∧
    (w >>> 8).toUInt8 = s5 ^^^ b5 ∧
    (w >>> 16).toUInt8 = s6 ^^^ b6 ∧
    (w >>> 24).toUInt8 = s7 ^^^ ((if pad then 0x80 else 0) ^^^ b7) := by
  cases pad <;> dsimp only <;>
    simp only [Bool.false_eq_true, ↓reduceIte, toUInt8_xor, toUInt8_or, shiftRight_xor, shiftRight_or,
      toUInt8_byte_toUInt32,
      byte_shl_toUInt8 _ 8 (by decide), byte_shl_toUInt8 _ 16 (by decide), byte_shl_toUInt8 _ 24 (by decide),
      byte_shr_eq_zero _ 8 (by decide), byte_shr_eq_zero _ 16 (by decide), byte_shr_eq_zero _ 24 (by decide),
      byte_shl_shr_eq _ 8 (by decide), byte_shl_shr_eq _ 16 (by decide), byte_shl_shr_eq _ 24 (by decide),
      byte_shl_shr_gt _ 8 16 (by decide) (by decide), byte_shl_shr_gt _ 8 24 (by decide) (by decide),
      byte_shl_shr_gt _ 16 24 (by decide) (by decide),
      byte_shl_shr_lt _ 16 8 (by decide) (by decide) (by decide),
      byte_shl_shr_lt _ 24 8 (by decide) (by decide) (by decide),
      byte_shl_shr_lt _ 24 16 (by decide) (by decide) (by decide),
      bit31_toUInt8, bit31_shr8_toUInt8, bit31_shr16_toUInt8,
      bit31_shr24_zero_toUInt8, bit31_shr24_one_toUInt8,
      UInt8.or_zero, UInt8.zero_or, UInt8.zero_xor, and_self]

private def probe (bytes : List UInt8) := do
  let (pc, trace) ← RV32BytePath.scan (image 0 bytes) (fun _ => true) (fun _ => false) 5
    (0, ⟨fun _ => none, fun _ => none⟩)
  return (pc, trace.read 8)

private def expected : Value :=
  let high := Value.shift true (.byte 1) 8
  .binary .xor (.binary .or (.byte 0) high) high

theorem accepts_compact_shift_or : probe compactShiftOr = some (16, some expected) := by
  decide +kernel

theorem accepts_compact_xor : probe compactXor = some (18, some expected) := by
  decide +kernel

theorem accepts_right_shifts : probe rightShifts = some (18, some
    (.binary .xor (.shift false (.shift false (.byte 0) 1) 2) (.literal 255))) := by
  decide +kernel

theorem rejects_unknown_sources :
    (probe (compactShiftOr.set 9 0x05)).isNone = true ∧
    (probe (compactShiftOr.set 10 0x49)).isNone = true ∧
    (probe (compactXor.set 16 0x29)).isNone = true := by
  decide +kernel

private def packProbe (bytes : List UInt8) (readable writable : RV32Memory.Writable) :=
  RV32BytePath.scan (image 0 bytes) readable writable 12
    (0, ⟨fun reg => if reg = 10 then some (.literal 0x100) else none, fun _ => none⟩)

theorem accepts_pack_xor_store :
    (packProbe packXorStore (fun loc => decide (0x100 ≤ loc ∧ loc < 0x112))
      (fun loc => decide (0x100 ≤ loc ∧ loc < 0x102))).map
        (fun p => (p.1, p.2.mem 0x100, p.2.mem 0x101)) =
      some (36,
        some (.binary .xor (.binary .or (.byte 0x100) (.shift true (.byte 0x101) 8))
          (.binary .or (.byte 0x110) (.shift true (.byte 0x111) 8))),
        some (.shift false (.binary .xor (.binary .or (.byte 0x100) (.shift true (.byte 0x101) 8))
          (.binary .or (.byte 0x110) (.shift true (.byte 0x111) 8))) 8)) := by
  decide +kernel

theorem eval_pack_xor_store (data : RV32Memory.Bytes) :
    let w := eval data (.binary .xor (.binary .or (.byte 0x100) (.shift true (.byte 0x101) 8))
      (.binary .or (.byte 0x110) (.shift true (.byte 0x111) 8)))
    w.toUInt8 = data 0x100 ^^^ data 0x110 ∧
    (w >>> 8).toUInt8 = data 0x101 ^^^ data 0x111 := by
  dsimp only [eval, RV32Leaf.Op.eval]
  have s8 : UInt32.ofNat (8 : Fin 32).val = 8 := rfl
  simp only [↓reduceIte, s8, toUInt8_xor, toUInt8_or, shiftRight_xor, shiftRight_or,
    toUInt8_byte_toUInt32, byte_shl_toUInt8 _ 8 (by decide), byte_shr_eq_zero _ 8 (by decide),
    byte_shl_shr_eq _ 8 (by decide), UInt8.or_zero, UInt8.zero_or, and_self]

theorem rejects_pack_xor_store :
    (packProbe (packXorStore.set 26 0x30) (fun _ => true) (fun _ => true)).isNone = true ∧
    (packProbe packXorStore (fun loc => decide (loc ≠ 0x111)) (fun _ => true)).isNone = true ∧
    (packProbe packXorStore (fun _ => true) (fun loc => decide (loc ≠ 0x101))).isNone = true := by
  decide +kernel

end LeanNative.RV32ByteValue
