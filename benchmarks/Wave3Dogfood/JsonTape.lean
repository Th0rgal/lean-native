/-!
# Wave 3 dogfood target 2 — `LeanSys.Codec.JsonTape` quote scan and object index

Extracted from `Th0rgal/lean-sys@661b5c7` (`LeanSys/Codec.lean:63-190` `JsonTape`,
`skipWs`, `scanRawValue`, `indexJsonObject`; `LeanSys/Spec.lean:397` `verifyJsonlTape`;
`LeanSys/Posix.lean:137,173` `ByteSlice`, `getByteD`) with the SWAR quote-scan `@[csimp]`
proof from `LeanSys/Wave3.lean:562-1257`, self-contained so it builds with core Lean only.

* `scanJsonQuoteBytewise` — byte-at-a-time closing-quote scan (`\` skips two bytes).
* `scanJsonQuoteWordStrided` — SWAR: one 8-byte load per step; a word with no `"`/`\` lane
  (`swarHit w = 0`) is skipped whole, otherwise one byte-step is taken.
* `scanJsonQuote_csimp : @scanJsonQuoteBytewise = @scanJsonQuoteWordStrided`.
* `indexJsonObjectRef` / `indexJsonObjectOpt` — the shipped single-pass object indexer over the
  byte-wise / SWAR scanner; `indexJsonObject_csimp : @indexJsonObjectRef = @indexJsonObjectOpt`.
-/

namespace Wave3Dogfood.Json

/-- `LeanSys.Posix.ByteSlice`: zero-copy view `ba[off, off + len)`. -/
structure ByteSlice where
  ba  : ByteArray
  off : Nat
  len : Nat

/-- `LeanSys.Posix.ByteSlice.getByteD`: slice-relative byte, `fallback` outside the slice. -/
@[inline]
def ByteSlice.getByteD (s : ByteSlice) (idx : Nat) (fallback : UInt8 := 0) : UInt8 :=
  if idx < s.len && s.off + idx < s.ba.size then
    s.ba.get! (s.off + idx)
  else
    fallback

/-- Total byte read: `ba[i]` when in bounds, else `0`. -/
@[inline]
def byteAt (ba : ByteArray) (i : Nat) : UInt8 :=
  if h : i < ba.size then ba[i] else 0

/-- Unrolled 8-byte little-endian load (`LeanSys/Wave3.lean:124`). -/
@[inline]
def readWord64LEOpt (ba : ByteArray) (off : Nat) : UInt64 :=
  (byteAt ba off).toUInt64
    ||| ((byteAt ba (off + 1)).toUInt64 <<< 8)
    ||| ((byteAt ba (off + 2)).toUInt64 <<< 16)
    ||| ((byteAt ba (off + 3)).toUInt64 <<< 24)
    ||| ((byteAt ba (off + 4)).toUInt64 <<< 32)
    ||| ((byteAt ba (off + 5)).toUInt64 <<< 40)
    ||| ((byteAt ba (off + 6)).toUInt64 <<< 48)
    ||| ((byteAt ba (off + 7)).toUInt64 <<< 56)

/-- `LeanSys.Spec.verifyJsonlTape` (`leansys_verify_jsonl_tape`). -/
@[inline]
def verifyJsonlTape (keyOff keyLen valOff valLen bufCap : UInt64) (depth : UInt32) : UInt8 :=
  if keyOff ≤ bufCap && keyLen ≤ bufCap - keyOff &&
     valOff ≤ bufCap && valLen ≤ bufCap - valOff &&
     keyOff + keyLen ≤ valOff && depth ≤ 64 then 1 else 0

private def ones : Nat → Nat
  | 0 => 0
  | k + 1 => ones k + 2 ^ (8 * k)

private theorem ones_lt_pow : ∀ k, ones k < 2 ^ (8 * k)
  | 0 => by decide
  | k + 1 => by
      have ih := ones_lt_pow k
      show ones k + 2 ^ (8 * k) < 2 ^ (8 * (k + 1))
      rw [show 8 * (k + 1) = 8 * k + 8 from by omega, Nat.pow_add,
        show 2 ^ 8 = 256 from by decide]
      omega

private theorem ones8_eq : ones 8 = 0x0101010101010101 := by decide

private theorem pow8_succ (k : Nat) :
    2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
  rw [show 8 * (k + 1) = 8 * k + 8 from by omega, Nat.pow_add,
    show 2 ^ 8 = 256 from by decide]

private theorem low_mod_of_byte_zero (w k : Nat)
    (hz : (w / 2 ^ (8 * k)) % 256 = 0) :
    w % 2 ^ (8 * (k + 1)) = w % 2 ^ (8 * k) := by
  rw [pow8_succ]
  have h := @Nat.mod_mul (2 ^ (8 * k)) 256 w
  rw [hz, Nat.mul_zero, Nat.add_zero] at h
  exact h

private theorem mod_sub_of_dvd (M C P : Nat) (hP : 0 < P) (hdvd : P ∣ M)
    (hCM : C ≤ M) :
    (M - C) % P = (P - C % P) % P := by
  obtain ⟨m, rfl⟩ := hdvd
  have hc : P * (C / P) + C % P = C := Nat.div_add_mod C P
  have hmod : C % P < P := Nat.mod_lt C hP
  have hdiv : C / P ≤ m := Nat.div_le_of_le_mul (k := P) (by omega)
  by_cases hz : C % P = 0
  · have hC : P * (C / P) = C := by omega
    have hsub : P * m - C = P * (m - C / P) := by
      calc
        P * m - C = P * m - P * (C / P) := by rw [hC]
        _ = P * (m - C / P) := by rw [Nat.mul_sub_left_distrib]
    rw [hsub, Nat.mul_mod_right, hz, Nat.sub_zero, Nat.mod_self]
  · have hsub : P * m - C = P * (m - C / P - 1) + (P - C % P) := by
      calc
        P * m - C = P * m - (P * (C / P) + C % P) := by rw [hc]
        _ = P * (m - C / P) - C % P := by
          rw [Nat.mul_sub_left_distrib]
          omega
        _ = P * (m - C / P - 1) + (P - C % P) := by
          have hm : C / P + 1 ≤ m := by
            have hlt : C / P < m := by
              rw [Nat.div_lt_iff_lt_mul hP, Nat.mul_comm]
              by_cases hq : C / P = m
              · have hcontra : C = P * m + C % P := by
                  calc
                    C = P * (C / P) + C % P := hc.symm
                    _ = P * m + C % P := by rw [hq]
                omega
              · have hqlt : C / P < m := by omega
                have hq1 : 1 ≤ m - C / P := by omega
                have hmul : P ≤ P * (m - C / P) := by
                  simpa only [Nat.mul_one] using
                    Nat.mul_le_mul_left (k := P) (n := 1) (m := m - C / P) hq1
                have hdiff : P * (m - C / P) = P * m - P * (C / P) := by
                  rw [Nat.mul_sub_left_distrib]
                have hce : C = P * (C / P) + C % P := hc.symm
                omega
            omega
          have hpred : m - C / P = (m - C / P - 1) + 1 := by omega
          have hmul : P * (m - C / P) = P * (m - C / P - 1) + P := by
            calc
              P * (m - C / P) = P * ((m - C / P - 1) + 1) :=
                congrArg (fun x => P * x) hpred
              _ = P * (m - C / P - 1) + P * 1 := Nat.mul_add P (m - C / P - 1) 1
              _ = P * (m - C / P - 1) + P := by rw [Nat.mul_one]
          rw [hmul]
          omega
    have hrem : P - C % P < P := by omega
    rw [hsub, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem]

private theorem ones_split_one : ∀ r k,
    ones ((k + r) + 1) = ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * ones r
  | 0, k => by simp [ones]
  | r + 1, k => by
      have ih := ones_split_one r k
      have hL : ones ((k + (r + 1)) + 1) = ones ((k + r) + 1) + 2 ^ (8 * ((k + r) + 1)) := by
        have hidx : (k + (r + 1)) + 1 = ((k + r) + 1) + 1 := by omega
        rw [hidx]
        simp [ones]
      rw [hL, ih]
      have hpow : 2 ^ (8 * ((k + r) + 1)) = 2 ^ (8 * (k + 1)) * 2 ^ (8 * r) := by
        have hidx : (k + r) + 1 = (k + 1) + r := by omega
        rw [hidx, show 8 * ((k + 1) + r) = 8 * (k + 1) + 8 * r from by omega,
          Nat.pow_add]
      have htail : ones (r + 1) = ones r + 2 ^ (8 * r) := by simp [ones]
      have hdis : 2 ^ (8 * (k + 1)) * ones r + 2 ^ (8 * (k + 1)) * 2 ^ (8 * r)
          = 2 ^ (8 * (k + 1)) * (ones r + 2 ^ (8 * r)) :=
        (Nat.mul_add (2 ^ (8 * (k + 1))) (ones r) (2 ^ (8 * r))).symm
      calc
        ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * ones r +
            2 ^ (8 * ((k + r) + 1))
          = ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * ones r +
              2 ^ (8 * (k + 1)) * 2 ^ (8 * r) := by rw [hpow]
        _ = ones k + 2 ^ (8 * k) +
              (2 ^ (8 * (k + 1)) * ones r + 2 ^ (8 * (k + 1)) * 2 ^ (8 * r)) := by
          omega
        _ = ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * (ones r + 2 ^ (8 * r)) := by
          rw [hdis]
        _ = ones k + 2 ^ (8 * k) + 2 ^ (8 * (k + 1)) * ones (r + 1) := by
          rw [← htail]

private theorem ones8_mod (k : Nat) (hk : k < 8) :
    ones 8 % 2 ^ (8 * (k + 1)) = ones (k + 1) := by
  have hsplit := ones_split_one (7 - k) k
  have hidx : (k + (7 - k)) + 1 = 8 := by omega
  rw [hidx] at hsplit
  rw [hsplit, Nat.add_mul_mod_self_left]
  have hlt : ones (k + 1) < 2 ^ (8 * (k + 1)) := ones_lt_pow (k + 1)
  simpa [ones] using Nat.mod_eq_of_lt hlt

private theorem sub_low_mod (w k : Nat) (hk : k < 8)
    (hz : (w / 2 ^ (8 * k)) % 256 = 0) :
    (w + (2 ^ 64 - ones 8)) % 2 ^ (8 * (k + 1))
      = (w % 2 ^ (8 * k) + (2 ^ (8 * k) * 256 - ones (k + 1))) %
          (2 ^ (8 * k) * 256) := by
  have hPpos : 0 < 2 ^ (8 * (k + 1)) := Nat.two_pow_pos _
  have hPdvd : 2 ^ (8 * (k + 1)) ∣ 2 ^ 64 := by
    refine ⟨2 ^ (64 - 8 * (k + 1)), ?_⟩
    rw [← Nat.pow_add]
    congr 1
    omega
  have hC : ones 8 ≤ 2 ^ 64 := by
    have h := ones_lt_pow 8
    simpa [show 8 * 8 = 64 from by decide] using Nat.le_of_lt h
  have hCmod : ones 8 % 2 ^ (8 * (k + 1)) = ones (k + 1) := ones8_mod k hk
  have hMmod : (2 ^ 64 - ones 8) % 2 ^ (8 * (k + 1))
      = (2 ^ (8 * (k + 1)) - ones (k + 1)) % 2 ^ (8 * (k + 1)) := by
    rw [mod_sub_of_dvd (2 ^ 64) (ones 8) (2 ^ (8 * (k + 1))) hPpos hPdvd hC, hCmod]
  calc
    (w + (2 ^ 64 - ones 8)) % 2 ^ (8 * (k + 1))
      = (w % 2 ^ (8 * (k + 1)) + (2 ^ 64 - ones 8) % 2 ^ (8 * (k + 1))) %
          2 ^ (8 * (k + 1)) := Nat.add_mod w (2 ^ 64 - ones 8) (2 ^ (8 * (k + 1)))
    _ = (w % 2 ^ (8 * (k + 1)) + (2 ^ (8 * (k + 1)) - ones (k + 1)) %
          2 ^ (8 * (k + 1))) % 2 ^ (8 * (k + 1)) := by rw [hMmod]
    _ = (w % 2 ^ (8 * (k + 1)) + (2 ^ (8 * (k + 1)) - ones (k + 1))) %
          2 ^ (8 * (k + 1)) := by
      calc
        (w % 2 ^ (8 * (k + 1)) + (2 ^ (8 * (k + 1)) - ones (k + 1)) %
            2 ^ (8 * (k + 1))) % 2 ^ (8 * (k + 1))
          = ((2 ^ (8 * (k + 1)) - ones (k + 1)) % 2 ^ (8 * (k + 1)) +
              w % 2 ^ (8 * (k + 1))) % 2 ^ (8 * (k + 1)) := by rw [Nat.add_comm]
        _ = ((2 ^ (8 * (k + 1)) - ones (k + 1)) + w % 2 ^ (8 * (k + 1))) %
              2 ^ (8 * (k + 1)) :=
          Nat.mod_add_mod (2 ^ (8 * (k + 1)) - ones (k + 1))
            (2 ^ (8 * (k + 1))) (w % 2 ^ (8 * (k + 1)))
        _ = (w % 2 ^ (8 * (k + 1)) + (2 ^ (8 * (k + 1)) - ones (k + 1))) %
              2 ^ (8 * (k + 1)) := by rw [Nat.add_comm]
    _ = (w % 2 ^ (8 * k) + (2 ^ (8 * (k + 1)) - ones (k + 1))) %
          2 ^ (8 * (k + 1)) := by rw [low_mod_of_byte_zero w k hz]
    _ = (w % 2 ^ (8 * k) + (2 ^ (8 * k) * 256 - ones (k + 1))) %
          (2 ^ (8 * k) * 256) := by rw [pow8_succ]

private theorem sub_low_high (w k : Nat) (hk : k < 8)
    (hz : (w / 2 ^ (8 * k)) % 256 = 0) :
    Nat.testBit ((w + (2 ^ 64 - ones 8)) % 2 ^ 64) (8 * k + 7) = true := by
  have hidxP : 8 * k + 7 < 8 * (k + 1) := by omega
  have hidxM : 8 * k + 7 < 64 := by omega
  have hM : Nat.testBit ((w + (2 ^ 64 - ones 8)) % 2 ^ 64) (8 * k + 7)
      = Nat.testBit (w + (2 ^ 64 - ones 8)) (8 * k + 7) := by
    rw [Nat.testBit_mod_two_pow]
    simp [hidxM]
  rw [hM]
  have hP : Nat.testBit (w + (2 ^ 64 - ones 8)) (8 * k + 7)
      = Nat.testBit ((w + (2 ^ 64 - ones 8)) % 2 ^ (8 * (k + 1))) (8 * k + 7) := by
    rw [Nat.testBit_mod_two_pow]
    simp [hidxP]
  rw [hP, sub_low_mod w k hk hz]
  have hones : ones (k + 1) = ones k + 2 ^ (8 * k) := rfl
  rw [hones]
  have hones_lt : ones k < 2 ^ (8 * k) := ones_lt_pow k
  have hlow : w % 2 ^ (8 * k) < 2 ^ (8 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases hborrow : ones k ≤ w % 2 ^ (8 * k)
  · have hval : w % 2 ^ (8 * k) + (2 ^ (8 * k) * 256 - (ones k + 2 ^ (8 * k)))
        = 2 ^ (8 * k) * 255 + (w % 2 ^ (8 * k) - ones k) := by omega
    rw [hval]
    have hrem : w % 2 ^ (8 * k) - ones k < 2 ^ (8 * k) := by omega
    have hmod : (2 ^ (8 * k) * 255 + (w % 2 ^ (8 * k) - ones k)) %
        (2 ^ (8 * k) * 256) = 2 ^ (8 * k) * 255 + (w % 2 ^ (8 * k) - ones k) := by
      apply Nat.mod_eq_of_lt
      omega
    rw [hmod, show 8 * k + 7 = 7 + 8 * k from by omega, ← Nat.testBit_div_two_pow]
    have hdiv := Nat.mul_add_div (Nat.two_pow_pos (8 * k)) 255
      (w % 2 ^ (8 * k) - ones k)
    rw [hdiv, Nat.div_eq_of_lt hrem, Nat.add_zero]
    decide
  · have hval : w % 2 ^ (8 * k) + (2 ^ (8 * k) * 256 - (ones k + 2 ^ (8 * k)))
        = 2 ^ (8 * k) * 254 + (w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k) := by omega
    rw [hval]
    have hrem : w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k < 2 ^ (8 * k) := by omega
    have hmod : (2 ^ (8 * k) * 254 + (w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k)) %
        (2 ^ (8 * k) * 256) = 2 ^ (8 * k) * 254 +
          (w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k) := by
      apply Nat.mod_eq_of_lt
      omega
    rw [hmod, show 8 * k + 7 = 7 + 8 * k from by omega, ← Nat.testBit_div_two_pow]
    have hdiv := Nat.mul_add_div (Nat.two_pow_pos (8 * k)) 254
      (w % 2 ^ (8 * k) + 2 ^ (8 * k) - ones k)
    rw [hdiv, Nat.div_eq_of_lt hrem, Nat.add_zero]
    decide

private def swarZeroByte (w : UInt64) : UInt64 :=
  (w - 0x0101010101010101) &&& ~~~w &&& 0x8080808080808080

private def swarHit (w : UInt64) : UInt64 :=
  swarZeroByte (w ^^^ 0x2222222222222222) |||
    swarZeroByte (w ^^^ 0x5C5C5C5C5C5C5C5C)

private theorem onesMask_toNat :
    (0x0101010101010101 : UInt64).toNat = ones 8 := by
  rw [ones8_eq]
  decide

private theorem highMask_testBit (k : Nat) (hk : k < 8) :
    (0x8080808080808080 : UInt64).toNat.testBit (8 * k + 7) = true := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

private theorem byte_zero_bit (w k : Nat) (_hk : k < 8)
    (hz : (w / 2 ^ (8 * k)) % 256 = 0) :
    w.testBit (8 * k + 7) = false := by
  have hz' : ((w / 2 ^ (8 * k)) % 256).testBit 7 = false := by
    rw [hz]
    decide
  have hz'' : (w / 2 ^ (8 * k)).testBit 7 = false := by
    rw [show 256 = 2 ^ 8 by decide, Nat.testBit_mod_two_pow] at hz'
    simpa using hz'
  rw [Nat.testBit_div_two_pow] at hz''
  simpa only [Nat.add_comm] using hz''

private theorem swarZeroByte_testBit (w : UInt64) (k : Nat) (hk : k < 8)
    (hz : (w.toNat / 2 ^ (8 * k)) % 256 = 0) :
    (swarZeroByte w).toNat.testBit (8 * k + 7) = true := by
  have hidx : 8 * k + 7 < 64 := by omega
  have hsub : ((2 ^ 64 - ones 8 + w.toNat) % 2 ^ 64).testBit (8 * k + 7) = true := by
    simpa only [Nat.add_comm] using sub_low_high w.toNat k hk hz
  have hnot : (UInt64.size - 1 - w.toNat).testBit (8 * k + 7) = true := by
    rw [← UInt64.toNat_not]
    change (~~~w).toBitVec.getLsbD (8 * k + 7) = true
    rw [UInt64.toBitVec_not, BitVec.getLsbD_not, ← BitVec.testBit_toNat]
    simp [hidx, byte_zero_bit w.toNat k hk hz]
  have hnot' : (18446744073709551615 - w.toNat).testBit (8 * k + 7) = true := by
    simpa only [UInt64.size] using hnot
  have hhigh : Nat.testBit 9259542123273814144 (8 * k + 7) = true := by
    change (0x8080808080808080 : UInt64).toNat.testBit (8 * k + 7) = true
    exact highMask_testBit k hk
  simp only [swarZeroByte, UInt64.toNat_and, UInt64.toNat_sub, onesMask_toNat,
    Nat.testBit_and]
  simp [hsub, hnot', hhigh]

private theorem lane_nat (w : UInt64) (k : Nat) (hk : k < 8) :
    ((w >>> ((k * 8).toUInt64)).toUInt8).toNat =
      (w.toNat / 2 ^ (8 * k)) % 256 := by
  match k, hk with
  | 0, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat]
  | 1, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 2, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 3, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 4, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 5, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 6, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  | 7, _ => simp [UInt64.toUInt8, UInt8.ofNat, UInt8.toNat, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]

private theorem xor_lane (w mask : UInt64) (k : Nat) (_hk : k < 8) :
    (((w ^^^ mask) >>> ((k * 8).toUInt64)).toUInt8) =
      ((w >>> ((k * 8).toUInt64)).toUInt8) ^^^
        ((mask >>> ((k * 8).toUInt64)).toUInt8) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [UInt64.toBitVec_xor, UInt64.toBitVec_shiftRight, BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight, hi]

private theorem quoteMask_lane (k : Nat) (hk : k < 8) :
    ((0x2222222222222222 : UInt64) >>> ((k * 8).toUInt64)).toUInt8 = 34 := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

private theorem slashMask_lane (k : Nat) (hk : k < 8) :
    ((0x5C5C5C5C5C5C5C5C : UInt64) >>> ((k * 8).toUInt64)).toUInt8 = 92 := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

private theorem swarHit_testBit (w : UInt64) (k : Nat) (hk : k < 8)
    (hc : ((w >>> ((k * 8).toUInt64)).toUInt8).toNat = 34 ∨
      ((w >>> ((k * 8).toUInt64)).toUInt8).toNat = 92) :
    (swarHit w).toNat.testBit (8 * k + 7) = true := by
  rcases hc with hq | hs
  · have hx : ((w ^^^ 0x2222222222222222) >>> ((k * 8).toUInt64)).toUInt8.toNat = 0 := by
      rw [xor_lane w 0x2222222222222222 k hk, quoteMask_lane k hk, UInt8.toNat_xor]
      change ((w >>> ((k * 8).toUInt64)).toUInt8.toNat ^^^ (34 : UInt8).toNat) = 0
      rw [hq]
      decide
    have hz := (lane_nat (w ^^^ 0x2222222222222222) k hk).symm.trans hx
    have hbit := swarZeroByte_testBit (w ^^^ 0x2222222222222222) k hk hz
    simp only [swarHit, UInt64.toNat_or, Nat.testBit_or]
    simp [hbit]
  · have hx : ((w ^^^ 0x5C5C5C5C5C5C5C5C) >>> ((k * 8).toUInt64)).toUInt8.toNat = 0 := by
      rw [xor_lane w 0x5C5C5C5C5C5C5C5C k hk, slashMask_lane k hk, UInt8.toNat_xor]
      change ((w >>> ((k * 8).toUInt64)).toUInt8.toNat ^^^ (92 : UInt8).toNat) = 0
      rw [hs]
      decide
    have hz := (lane_nat (w ^^^ 0x5C5C5C5C5C5C5C5C) k hk).symm.trans hx
    have hbit := swarZeroByte_testBit (w ^^^ 0x5C5C5C5C5C5C5C5C) k hk hz
    simp only [swarHit, UInt64.toNat_or, Nat.testBit_or]
    simp [hbit]

private theorem swarHit_ne_zero (w : UInt64) (k : Nat) (hk : k < 8)
    (hc : ((w >>> ((k * 8).toUInt64)).toUInt8).toNat = 34 ∨
      ((w >>> ((k * 8).toUInt64)).toUInt8).toNat = 92) :
    swarHit w ≠ 0 := by
  intro hzero
  have hbit := swarHit_testBit w k hk hc
  rw [hzero] at hbit
  simp at hbit

private def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 ||| b3.toUInt64 <<< 24 |||
    b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 ||| b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56

private theorem pack8_lane0 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (0 : UInt64)).toUInt8) = b0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane1 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (8 : UInt64)).toUInt8) = b1 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane2 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (16 : UInt64)).toUInt8) = b2 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane3 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (24 : UInt64)).toUInt8) = b3 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane4 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (32 : UInt64)).toUInt8) = b4 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane5 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (40 : UInt64)).toUInt8) = b5 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane6 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (48 : UInt64)).toUInt8) = b6 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem pack8_lane7 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (56 : UInt64)).toUInt8) = b7 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack8]
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

private theorem readWord64LEOpt_lane (ba : ByteArray) (off k : Nat) (hk : k < 8) :
    ((readWord64LEOpt ba off >>> ((k * 8).toUInt64)).toUInt8) =
      byteAt ba (off + k) := by
  have hp : readWord64LEOpt ba off =
      pack8 (byteAt ba off) (byteAt ba (off + 1))
        (byteAt ba (off + 2)) (byteAt ba (off + 3))
        (byteAt ba (off + 4)) (byteAt ba (off + 5))
        (byteAt ba (off + 6)) (byteAt ba (off + 7)) := rfl
  rw [hp]
  match k, hk with
  | 0, _ => exact pack8_lane0 _ _ _ _ _ _ _ _
  | 1, _ => exact pack8_lane1 _ _ _ _ _ _ _ _
  | 2, _ => exact pack8_lane2 _ _ _ _ _ _ _ _
  | 3, _ => exact pack8_lane3 _ _ _ _ _ _ _ _
  | 4, _ => exact pack8_lane4 _ _ _ _ _ _ _ _
  | 5, _ => exact pack8_lane5 _ _ _ _ _ _ _ _
  | 6, _ => exact pack8_lane6 _ _ _ _ _ _ _ _
  | 7, _ => exact pack8_lane7 _ _ _ _ _ _ _ _

private theorem getByteD_special (s : ByteSlice) (idx : Nat) (c : UInt8)
    (hc : s.getByteD idx = c) (hne : c ≠ 0) :
    byteAt s.ba (s.off + idx) = c := by
  by_cases h : idx < s.len ∧ s.off + idx < s.ba.size
  · have hcond : (idx < s.len && s.off + idx < s.ba.size) = true := by
      simp [h.1, h.2]
    have hc' : s.ba.get! (s.off + idx) = c := by
      simp only [ByteSlice.getByteD, hcond, ↓reduceIte] at hc
      exact hc
    have hb : byteAt s.ba (s.off + idx) = s.ba[s.off + idx] := by
      simp [byteAt, h.2]
    have hget : s.ba.get! (s.off + idx) = s.ba[s.off + idx] := by
      simp [ByteArray.get!, ByteArray.getElem_eq_getElem_data, h.2]
    exact hb.trans (hget.symm.trans hc')

  · have hcond : (idx < s.len && s.off + idx < s.ba.size) = false := by
      by_cases h1 : idx < s.len
      · have h2 : ¬s.off + idx < s.ba.size := fun h2 => h ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    have hc' : (0 : UInt8) = c := by
      simp only [ByteSlice.getByteD, hcond] at hc
      exact hc
    exact absurd hc'.symm hne

private theorem swarHit_ne_zero_of_slice_byte (s : ByteSlice) (p k : Nat)
    (hk : k < 8)
    (hc : s.getByteD (p + k) = 34 ∨ s.getByteD (p + k) = 92) :
    swarHit (readWord64LEOpt s.ba (s.off + p)) ≠ 0 := by
  have hlane := readWord64LEOpt_lane s.ba (s.off + p) k hk
  have hidx : (s.off + p) + k = s.off + (p + k) := by omega
  rw [hidx] at hlane
  apply swarHit_ne_zero (readWord64LEOpt s.ba (s.off + p)) k hk
  rcases hc with hq | hs
  · left
    rw [hlane]
    have hb := getByteD_special s (p + k) 34 hq (by decide)
    rw [hb]
    decide
  · right
    rw [hlane]
    have hb := getByteD_special s (p + k) 92 hs (by decide)
    rw [hb]
    decide

/-- Byte-at-a-time closing-quote scan over slice positions `[start, limit)` (recursive form of the
    shipped `scanQuotedString` `while` loop, `LeanSys/Wave3.lean:1113`). -/
def scanJsonQuoteBytewise (s : ByteSlice) (start limit : Nat) : Option Nat :=
  if h : start < limit then
    let c := s.getByteD start
    if c == 92 then
      scanJsonQuoteBytewise s (start + 2) limit
    else if c == 34 then
      some start
    else
      scanJsonQuoteBytewise s (start + 1) limit
  else
    none
termination_by limit - start
decreasing_by all_goals omega

/-- SWAR closing-quote scan: skips 8-byte words with no `"` / `\\` lane (`LeanSys/Wave3.lean:1128`). -/
def scanJsonQuoteWordStrided (s : ByteSlice) (start limit : Nat) : Option Nat :=
  if h : start < limit then
    if hw : start + 8 ≤ limit then
      let word := readWord64LEOpt s.ba (s.off + start)
      if swarHit word != 0 then
        let c := s.getByteD start
        if c == 92 then
          scanJsonQuoteWordStrided s (start + 2) limit
        else if c == 34 then
          some start
        else
          scanJsonQuoteWordStrided s (start + 1) limit
      else
        scanJsonQuoteWordStrided s (start + 8) limit
    else
      let c := s.getByteD start
      if c == 92 then
        scanJsonQuoteWordStrided s (start + 2) limit
      else if c == 34 then
        some start
      else
        scanJsonQuoteWordStrided s (start + 1) limit
  else
    none
termination_by limit - start
decreasing_by all_goals omega

private theorem scanJsonQuoteBytewise_step (s : ByteSlice) (p limit : Nat)
    (h : p < limit) (h92 : s.getByteD p ≠ 92) (h34 : s.getByteD p ≠ 34) :
    scanJsonQuoteBytewise s p limit = scanJsonQuoteBytewise s (p + 1) limit := by
  have hc92 : (s.getByteD p == 92) = false := beq_eq_false_iff_ne.mpr h92
  have hc34 : (s.getByteD p == 34) = false := beq_eq_false_iff_ne.mpr h34
  have hstep := scanJsonQuoteBytewise.eq_1 s p limit
  rw [hstep]
  simp only [h, ↓reduceDIte, hc92, hc34, Bool.false_eq_true, ↓reduceIte]

private theorem hit_false_no_special (s : ByteSlice) (p : Nat)
    (hh : (swarHit (readWord64LEOpt s.ba (s.off + p)) != 0) = false) :
    ∀ j, j < 8 → s.getByteD (p + j) ≠ 92 ∧ s.getByteD (p + j) ≠ 34 := by
  intro j hj
  constructor
  · intro hc
    have hne := swarHit_ne_zero_of_slice_byte s p j hj (Or.inr hc)
    have htrue : (swarHit (readWord64LEOpt s.ba (s.off + p)) != 0) = true := by
      simp [hne]
    rw [hh] at htrue
    contradiction
  · intro hc
    have hne := swarHit_ne_zero_of_slice_byte s p j hj (Or.inl hc)
    have htrue : (swarHit (readWord64LEOpt s.ba (s.off + p)) != 0) = true := by
      simp [hne]
    rw [hh] at htrue
    contradiction

private theorem scanJsonQuoteBytewise_skip8 (s : ByteSlice) (p limit : Nat)
    (h : p + 8 ≤ limit)
    (hn : ∀ j, j < 8 → s.getByteD (p + j) ≠ 92 ∧ s.getByteD (p + j) ≠ 34) :
    scanJsonQuoteBytewise s p limit = scanJsonQuoteBytewise s (p + 8) limit := by
  have e0 := scanJsonQuoteBytewise_step s p limit (by omega) (hn 0 (by omega)).1
    (hn 0 (by omega)).2
  have e1 := scanJsonQuoteBytewise_step s (p + 1) limit (by omega) (hn 1 (by omega)).1
    (hn 1 (by omega)).2
  have e2 := scanJsonQuoteBytewise_step s (p + 2) limit (by omega) (hn 2 (by omega)).1
    (hn 2 (by omega)).2
  have e3 := scanJsonQuoteBytewise_step s (p + 3) limit (by omega) (hn 3 (by omega)).1
    (hn 3 (by omega)).2
  have e4 := scanJsonQuoteBytewise_step s (p + 4) limit (by omega) (hn 4 (by omega)).1
    (hn 4 (by omega)).2
  have e5 := scanJsonQuoteBytewise_step s (p + 5) limit (by omega) (hn 5 (by omega)).1
    (hn 5 (by omega)).2
  have e6 := scanJsonQuoteBytewise_step s (p + 6) limit (by omega) (hn 6 (by omega)).1
    (hn 6 (by omega)).2
  have e7 := scanJsonQuoteBytewise_step s (p + 7) limit (by omega) (hn 7 (by omega)).1
    (hn 7 (by omega)).2
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem scanJsonQuote_eq (s : ByteSlice) (start limit : Nat) :
    scanJsonQuoteBytewise s start limit = scanJsonQuoteWordStrided s start limit := by
  by_cases h : start < limit
  · by_cases hw : start + 8 ≤ limit
    · by_cases hh : (swarHit (readWord64LEOpt s.ba (s.off + start)) != 0) = true
      · have hbyte := scanJsonQuoteBytewise.eq_1 s start limit
        have hword := scanJsonQuoteWordStrided.eq_1 s start limit
        rw [hbyte, hword]
        simp only [h, hw, hh, ↓reduceDIte, ↓reduceIte]

        by_cases h92 : (s.getByteD start == 92) = true
        · simp only [h92, ↓reduceIte]
          exact scanJsonQuote_eq s (start + 2) limit
        · simp only [h92, Bool.false_eq_true, ↓reduceIte]
          by_cases h34 : (s.getByteD start == 34) = true
          · simp only [h34, ↓reduceIte]
          · simp only [h34, Bool.false_eq_true, ↓reduceIte]
            exact scanJsonQuote_eq s (start + 1) limit
      · have hhfalse : (swarHit (readWord64LEOpt s.ba (s.off + start)) != 0) =
            false := by
          cases hhit : (swarHit (readWord64LEOpt s.ba (s.off + start)) != 0) <;>
            simp_all
        have hn := hit_false_no_special s start hhfalse
        have hskip := scanJsonQuoteBytewise_skip8 s start limit hw hn
        have hword := scanJsonQuoteWordStrided.eq_1 s start limit
        rw [hword]
        simp only [h, hw, hhfalse, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        rw [hskip]
        exact scanJsonQuote_eq s (start + 8) limit
    · have hbyte := scanJsonQuoteBytewise.eq_1 s start limit
      have hword := scanJsonQuoteWordStrided.eq_1 s start limit
      rw [hbyte, hword]
      simp only [h, hw, ↓reduceDIte]

      by_cases h92 : (s.getByteD start == 92) = true
      · simp only [h92, ↓reduceIte]
        exact scanJsonQuote_eq s (start + 2) limit
      · simp only [h92, Bool.false_eq_true, ↓reduceIte]
        by_cases h34 : (s.getByteD start == 34) = true
        · simp only [h34, ↓reduceIte]
        · simp only [h34, Bool.false_eq_true, ↓reduceIte]
          exact scanJsonQuote_eq s (start + 1) limit
  · have hbyte := scanJsonQuoteBytewise.eq_1 s start limit
    have hword := scanJsonQuoteWordStrided.eq_1 s start limit
    rw [hbyte, hword]
    simp only [h, ↓reduceDIte]

termination_by limit - start
decreasing_by all_goals omega

@[csimp] theorem scanJsonQuote_csimp :
    @scanJsonQuoteBytewise = @scanJsonQuoteWordStrided := by
  funext s start limit
  exact scanJsonQuote_eq s start limit

/-- Zero-copy JSON key-value tape entry pointing into a backing `ByteArray`. -/
structure JsonTapeEntry where
  keyOff   : Nat
  keyLen   : Nat
  valOff   : Nat
  valLen   : Nat
  isString : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Zero-copy indexed view of a JSON object over a backing `ByteSlice`. -/
structure JsonTape where
  root    : ByteSlice
  entries : Array JsonTapeEntry


/-- Advance index `i` past ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`). -/
@[inline]
def skipWs (ba : ByteArray) (i limit : Nat) : Nat := Id.run do
  let mut p := i
  while p < limit do
    let c := byteAt ba p
    if c == 32 || c == 9 || c == 10 || c == 13 then
      p := p + 1
    else
      break
  return p

/-- Scan a non-quoted JSON scalar or nested object/array value starting at `start`.
    Returns `(valEnd, maxDepthReached)`. -/
def scanRawValue (ba : ByteArray) (start limit : Nat) : Nat × UInt32 := Id.run do
  let mut p := start
  let mut depth : UInt32 := 0
  let mut maxDepth : UInt32 := 1
  let mut inStr := false
  while p < limit do
    let c := byteAt ba p
    if inStr then
      if c == 92 then p := p + 2
      else if c == 34 then inStr := false; p := p + 1
      else p := p + 1
    else
      if c == 34 then
        inStr := true
        p := p + 1
      else if c == 123 || c == 91 then -- '{' or '['
        depth := depth + 1
        if depth > maxDepth then maxDepth := depth
        p := p + 1
      else if c == 125 || c == 93 then -- '}' or ']'
        if depth == 0 then break
        depth := depth - 1
        p := p + 1
      else if depth == 0 && (c == 44 || c == 32 || c == 9 || c == 10 || c == 13) then
        break
      else
        p := p + 1
  return (p, maxDepth)

/--
  Build a zero-copy `JsonTape` over `s : ByteSlice` in a single linear scan, verifying every
  `(keyOff, keyLen, valOff, valLen)` span through `verifyJsonlTape` (`LeanSys/Codec.lean:140`).
  The quoted-string scanner is a parameter: positions `[start, limit)` of `⟨ba, 0, limit⟩`.
-/
@[specialize]
def indexJsonObjectWith (scan : ByteSlice → Nat → Nat → Option Nat) (s : ByteSlice) :
    JsonTape := Id.run do
  let ba := s.ba
  let cap := ba.size
  let limit := Nat.min (s.off + s.len) cap
  let mut entries : Array JsonTapeEntry := Array.mkEmpty 16
  let mut p := skipWs ba s.off limit
  if p < limit && byteAt ba p == 123 then -- '{'
    p := p + 1
  while p < limit do
    p := skipWs ba p limit
    if p ≥ limit then break
    let c := byteAt ba p
    if c == 125 then break -- '}'
    if c == 44 then -- ','
      p := skipWs ba (p + 1) limit
    if p ≥ limit || byteAt ba p != 34 then
      p := p + 1
    else
      let keyStart := p + 1
      match scan ⟨ba, 0, limit⟩ keyStart limit with
      | none => break
      | some keyEnd =>
        let keyLen := keyEnd - keyStart
        p := skipWs ba (keyEnd + 1) limit
        if p ≥ limit || byteAt ba p != 58 then -- ':'
          break
        p := skipWs ba (p + 1) limit
        if p ≥ limit then break
        if byteAt ba p == 34 then -- string value
          let valStart := p + 1
          match scan ⟨ba, 0, limit⟩ valStart limit with
          | none => break
          | some valEnd =>
            let valLen := valEnd - valStart
            if verifyJsonlTape keyStart.toUInt64 keyLen.toUInt64 valStart.toUInt64 valLen.toUInt64 cap.toUInt64 1 == 1 then
              entries := entries.push {
                keyOff := keyStart, keyLen := keyLen,
                valOff := valStart, valLen := valLen, isString := true
              }
            p := valEnd + 1
        else
          let valStart := p
          let (valEnd, maxDepth) := scanRawValue ba valStart limit
          let valLen := valEnd - valStart
          if verifyJsonlTape keyStart.toUInt64 keyLen.toUInt64 valStart.toUInt64 valLen.toUInt64 cap.toUInt64 maxDepth == 1 then
            entries := entries.push {
              keyOff := keyStart, keyLen := keyLen,
              valOff := valStart, valLen := valLen, isString := false
            }
          p := valEnd
  return { root := s, entries := entries }

/-- Reference indexer: shipped `indexJsonObject` over the byte-wise quote scanner. -/
def indexJsonObjectRef (s : ByteSlice) : JsonTape := indexJsonObjectWith scanJsonQuoteBytewise s

/-- Certified indexer: shipped `indexJsonObject` over the SWAR quote scanner. -/
def indexJsonObjectOpt (s : ByteSlice) : JsonTape :=
  indexJsonObjectWith scanJsonQuoteWordStrided s

theorem indexJsonObjectRef_eq_opt (s : ByteSlice) : indexJsonObjectRef s = indexJsonObjectOpt s := by
  simp only [indexJsonObjectRef, indexJsonObjectOpt, scanJsonQuote_csimp]

/-- Pure-kernel `@[csimp]` constant replacement for the whole object indexer. -/
@[csimp] theorem indexJsonObject_csimp : @indexJsonObjectRef = @indexJsonObjectOpt := by
  funext s
  exact indexJsonObjectRef_eq_opt s

end Wave3Dogfood.Json

namespace Wave3Dogfood.Json

/-- A JSON-RPC style object: short scalar fields, escaped strings, a nested array and long
    string payloads (the shape `LeanSys` indexes per request). -/
def document (i : Nat) : String :=
  let body := String.ofList (List.replicate (256 + (i * 37) % 4000) 'a')
  "{ \"jsonrpc\": \"2.0\", \"id\": " ++ toString i ++
  ", \"method\": \"tools/call\", \"params\": {\"name\": \"read\", \"depth\": [1, [2, 3]]}" ++
  ", \"note\": \"say \\\"hi\\\" \\\\ ok\", \"ok\": true, \"content\": \"" ++ body ++
  "\", \"trace\": \"" ++ String.ofList (List.replicate ((i * 53) % 400) 'z') ++ "\" }"

/-- Index `rounds` passes over `docs`, folding every entry span into an FNV digest.
    Returns `(digest, entries indexed, documents with fewer than 8 entries)`. -/
def sweep (docs : Array ByteArray) (rounds : Nat) : UInt64 × Nat × Nat := Id.run do
  let mut acc : UInt64 := 0xcbf29ce484222325
  let mut cnt : Nat := 0
  let mut bad : Nat := 0
  for _ in [0:rounds] do
    for ba in docs do
      let tape := indexJsonObjectRef ⟨ba, 0, ba.size⟩
      if tape.entries.size < 8 then bad := bad + 1
      for e in tape.entries do
        acc := (acc ^^^ (e.keyOff.toUInt64 <<< 40 ^^^ e.keyLen.toUInt64 <<< 32 ^^^
          e.valOff.toUInt64 <<< 16 ^^^ e.valLen.toUInt64 ^^^ (if e.isString then 1 else 0))) *
          0x100000001b3
        cnt := cnt + 1
  return (acc, cnt, bad)

end Wave3Dogfood.Json

/-- Bench harness: prints `<work_units> <error_count> <digest>`. -/
def main : IO Unit := do
  let docs := (Array.range 256).map fun i => (Wave3Dogfood.Json.document i).toUTF8
  let (d, n, bad) := Wave3Dogfood.Json.sweep docs 40
  IO.println s!"{n} {bad} {d}"
