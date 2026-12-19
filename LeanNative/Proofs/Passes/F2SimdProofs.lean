import LeanNative.Certs.F2Simd
import LeanNative.Semantics.Wave2Specs

/-!
# Soundness of F2-Linear & Lane-Basis Wide-SIMD Certificates
(`LeanNative.Proofs.Passes.F2SimdProofs`)

1. `getLane_mapLanes` / `getLane_zipLanes` and `checkUniformSimdLanes_sound`: a lane-uniform kernel
   checked on `2 ^ w` lane values is equal on every `n`-lane vector.
2. `checkF2LinearBasis_sound` / `checkF2BilinearBasis_sound`: F2-(bi)linear maps agreeing on unit
   vectors agree on all inputs; applied to `clmul64` (vs. Horner), `pshufb256`, and GF(2^8).
3. Refuted mutants: carry arithmetic, cross-lane `vpshufb`, corrupted split-nibble table entry.
4. Scalar bridges: `LeanNative.IR.clmul64` and `evalPrimOp (.bxor .i8)` (via `laneRef`) agree
   with the `Certs.F2Simd` lane operations the 128/256-bit kernels are checked against.
5. TASK-G3-006 checks both words of each carryless product, shuffle bytes and split-nibble
   GF products against scalar instructions. The proofs cover packed values, excluding code generation and timing.
-/

namespace LeanNative.Proofs.Passes.F2Simd

open LeanNative.Certs.F2Simd

/-! ## Bit-level helpers -/

theorem xor_shiftLeft (a b k : Nat) : (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_shiftLeft, Nat.testBit_xor]
  cases decide (k ≤ i) <;> simp

theorem xor_shiftRight (a b k : Nat) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_shiftRight, Nat.testBit_xor]

theorem xor_left_comm (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a, Nat.xor_assoc]

theorem xor_xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem getLane_xor (w a b i : Nat) : getLane w (a ^^^ b) i = getLane w a i ^^^ getLane w b i := by
  simp only [getLane, xor_shiftRight, Nat.and_xor_distrib_right]

theorem getLane_eq_mod (w x i : Nat) : getLane w x i = (x >>> (i * w)) % 2 ^ w := by
  simp [getLane, laneMask, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem getLane_lt (w x i : Nat) : getLane w x i < 2 ^ w := by
  rw [getLane_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem getLane_packLanes (w : Nat) : ∀ n lane i, i < n → (∀ j, j < n → lane j < 2 ^ w) →
    getLane w (packLanes w n lane) i = lane i
  | n + 1, lane, 0, _, hb => by
    rw [packLanes, getLane_xor, getLane_eq_mod, getLane_eq_mod]
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (hb 0 (by omega))]
  | n + 1, lane, i + 1, hi, hb => by
    have h0 : lane 0 >>> w = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (hb 0 (by omega))
    rw [packLanes, getLane, Nat.succ_mul, Nat.add_comm, Nat.shiftRight_add, xor_shiftRight, h0,
      Nat.shiftLeft_shiftRight, Nat.zero_xor, ← getLane]
    exact getLane_packLanes w n _ i (by omega) fun j hj => hb (j + 1) (by omega)

/-! ## Uniform-lane basis reduction -/

theorem getLane_mapLanes {w n i : Nat} {f : Nat → Nat} (vec : Nat) (hf : ∀ x, x < 2 ^ w → f x < 2 ^ w)
    (hi : i < n) : getLane w (mapLanes w n f vec) i = f (getLane w vec i) :=
  getLane_packLanes w n _ i hi fun _ _ => hf _ (getLane_lt ..)

theorem getLane_zipLanes {w n i : Nat} {f : Nat → Nat → Nat} (a b : Nat)
    (hf : ∀ x y, x < 2 ^ w → y < 2 ^ w → f x y < 2 ^ w) (hi : i < n) :
    getLane w (zipLanes w n f a b) i = f (getLane w a i) (getLane w b i) :=
  getLane_packLanes w n _ i hi fun _ _ => hf _ _ (getLane_lt ..) (getLane_lt ..)

theorem checkBoundedUnary_sound {bound : Nat} {f g : Nat → Nat} (h : checkBoundedUnary bound f g = true) :
    ∀ x, x < bound → f x = g x := by
  simpa [checkBoundedUnary] using h

theorem checkUniformSimdLanes_sound {w : Nat} {f g : Nat → Nat} (h : checkUniformSimdLanes w f g = true)
    (n vec : Nat) : mapLanes w n f vec = mapLanes w n g vec := by
  unfold mapLanes
  congr; funext i
  exact checkBoundedUnary_sound h _ (getLane_lt ..)

/-! ## F2-linear basis certificates -/

theorem xor_pow_decomp {n x : Nat} (hx : x < 2 ^ (n + 1)) :
    x = x % 2 ^ n ^^^ (if x.testBit n then 1 <<< n else 0) := by
  apply Nat.eq_of_testBit_eq; intro i
  rcases Nat.lt_trichotomy i n with h | rfl | h
  · split <;> simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.one_shiftLeft, h,
      Nat.ne_of_gt h]
  · split <;> simp_all [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.one_shiftLeft]
  · have : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    split <;> simp [this, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.one_shiftLeft,
      Nat.not_lt.2 (Nat.le_of_lt h), Nat.ne_of_lt h]

theorem basis_agree {f g : Nat → Nat} (hf : IsF2Linear f) (hg : IsF2Linear g) :
    ∀ n, (∀ k, k < n → f (1 <<< k) = g (1 <<< k)) → ∀ x, x < 2 ^ n → f x = g x
  | 0, _, x, hx => by rw [Nat.lt_one_iff.1 hx, hf.1, hg.1]
  | n + 1, hk, x, hx => by
    rw [xor_pow_decomp hx, hf.2, hg.2,
      basis_agree hf hg n (fun k h => hk k (by omega)) _ (Nat.mod_lt _ (Nat.two_pow_pos n))]
    split
    · rw [hk n (by omega)]
    · rw [hf.1, hg.1]

theorem checkF2LinearBasis_sound {inBits : Nat} {f g : Nat → Nat} (hf : IsF2Linear f) (hg : IsF2Linear g)
    (h : checkF2LinearBasis inBits f g = true) : ∀ x, x < 2 ^ inBits → f x = g x :=
  basis_agree hf hg inBits (by simpa [checkF2LinearBasis] using h)

theorem checkF2BilinearBasis_sound {inA inB : Nat} {f g : Nat → Nat → Nat}
    (hfl : ∀ y, IsF2Linear (f · y)) (hfr : ∀ x, IsF2Linear (f x))
    (hgl : ∀ y, IsF2Linear (g · y)) (hgr : ∀ x, IsF2Linear (g x))
    (h : checkF2BilinearBasis inA inB f g = true) :
    ∀ x y, x < 2 ^ inA → y < 2 ^ inB → f x y = g x y := by
  simp only [checkF2BilinearBasis, List.all_eq_true, List.mem_range] at h
  exact fun x y hx hy => basis_agree (hfl y) (hgl y) inA
    (fun k hk => checkF2LinearBasis_sound (hfr _) (hgr _) (h k hk) y hy) x hx

/-! ## Linearity of carryless multiply, `vpshufb`, and packing -/

theorem clmulNat_isF2Linear_left (n b : Nat) : IsF2Linear (clmulNat n · b) := by
  induction n with
  | zero => simp [IsF2Linear, clmulNat]
  | succ n ih =>
    refine ⟨by simp [clmulNat, ih.1], fun x y => ?_⟩
    simp only [clmulNat, ih.2, xor_shiftLeft]; split <;> simp [Nat.xor_assoc, xor_left_comm]

theorem clmulNat_isF2Linear_right (n a : Nat) : IsF2Linear (clmulNat n a) := by
  induction n with
  | zero => simp [IsF2Linear, clmulNat]
  | succ n ih =>
    refine ⟨by simp [clmulNat, ih.1], fun x y => ?_⟩
    simp only [clmulNat, ih.2, Nat.testBit_xor]
    cases x.testBit n <;> cases y.testBit n <;>
      simp [Nat.xor_assoc, Nat.xor_comm, xor_left_comm, xor_xor_cancel]

theorem clmulHorner_isF2Linear_left (n b : Nat) : IsF2Linear (clmulHorner n · b) := by
  induction n generalizing b with
  | zero => simp [IsF2Linear, clmulHorner]
  | succ n ih =>
    refine ⟨by simp [clmulHorner, (ih _).1], fun x y => ?_⟩
    simp only [clmulHorner, (ih _).2, xor_shiftLeft]; split <;> simp [Nat.xor_assoc, xor_left_comm]

theorem clmulHorner_isF2Linear_right (n a : Nat) : IsF2Linear (clmulHorner n a) := by
  induction n generalizing a with
  | zero => simp [IsF2Linear, clmulHorner]
  | succ n ih =>
    refine ⟨by simp [clmulHorner, (ih _).1], fun x y => ?_⟩
    simp only [clmulHorner, xor_shiftRight, (ih _).2, xor_shiftLeft, Nat.testBit_xor]
    cases x.testBit 0 <;> cases y.testBit 0 <;> simp [Nat.xor_assoc, xor_left_comm, xor_xor_cancel]

-- Expose the low bit first, so that the two recurrences have matching recursive calls.
private theorem clmulNat_low (n a b : Nat) :
    clmulNat (n + 1) a b =
      (if b.testBit 0 then a else 0) ^^^ (clmulNat n a (b >>> 1) <<< 1) := by
  induction n with
  | zero => simp [clmulNat]
  | succ n ih =>
    rw [clmulNat, ih, clmulNat, xor_shiftLeft, Nat.xor_assoc,
      Nat.testBit_shiftRight, Nat.add_comm 1 n]
    by_cases h : b.testBit (n + 1) = true <;> simp [h, Nat.shiftLeft_add]

private theorem clmulNat_eq_horner (n a b : Nat) : clmulNat n a b = clmulHorner n a b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [clmulNat_low, ih, clmulHorner]

/-- `pclmulqdq` model equals the Horner reference on all 64-bit operands (`64 × 64` basis pairs). -/
theorem clmul64_eq_horner : ∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → clmul64 a b = clmulHorner 64 a b :=
  checkF2BilinearBasis_sound (clmulNat_isF2Linear_left 64) (clmulNat_isF2Linear_right 64)
    (clmulHorner_isF2Linear_left 64) (clmulHorner_isF2Linear_right 64) (by
      simp [checkF2BilinearBasis, checkF2LinearBasis, clmul64, clmulNat_eq_horner])

theorem packLanes_isF2Linear {w : Nat} {lane : Nat → Nat → Nat} (h : ∀ i, IsF2Linear (lane · i)) :
    ∀ n, IsF2Linear fun x => packLanes w n (lane x)
  | 0 => by simp [IsF2Linear, packLanes]
  | n + 1 => by
    have ih := packLanes_isF2Linear (w := w) (lane := fun x i => lane x (i + 1)) (fun i => h (i + 1)) n
    refine ⟨by simp [packLanes, (h 0).1, ih.1], fun x y => ?_⟩
    simp only [packLanes, (h 0).2, ih.2, xor_shiftLeft]; simp [Nat.xor_assoc, xor_left_comm]

theorem shufbByte_isF2Linear (ctrl i : Nat) : IsF2Linear (shufbByte · ctrl i) := by
  refine ⟨by simp [shufbByte, getLane], fun x y => ?_⟩
  simp only [shufbByte]; split <;> simp [getLane_xor]

theorem pshufb128_isF2Linear (ctrl : Nat) : IsF2Linear (pshufb128 · ctrl) :=
  packLanes_isF2Linear (shufbByte_isF2Linear ctrl) 16

theorem pshufb256_isF2Linear (ctrl : Nat) : IsF2Linear (pshufb256 · ctrl) :=
  packLanes_isF2Linear (shufbByte_isF2Linear ctrl) 32

theorem swapRef_isF2Linear : IsF2Linear swapRef := by
  refine ⟨by simp [swapRef], fun x y => ?_⟩
  simp only [swapRef, Nat.and_xor_distrib_right, xor_shiftLeft, xor_shiftRight]
  simp [Nat.xor_assoc, xor_left_comm]

/-- AVX2 half-swap `vpshufb` schedule equals its shift/mask reference on all 256-bit vectors. -/
theorem pshufb256_swap_eq : ∀ d, d < 2 ^ 256 → pshufb256 d swapCtrl = swapRef d :=
  checkF2LinearBasis_sound (pshufb256_isF2Linear swapCtrl) swapRef_isF2Linear (by decide +kernel)

/-! ## Split-nibble GF(2^8) SIMD multiply -/

/-- FIPS-197 §4.2 witness for the polynomial reference: `{57} • {13} = {fe}`. -/
theorem gfMul_fips197 : gfMul 0x13 0x57 = 0xfe := by decide

/-- 32-byte split-nibble `vpshufb` multiply by `0x03` equals byte-wise polynomial multiply mod `0x11b`. -/
theorem gf256SplitNibbleSimd_mul3 (x : Nat) :
    gf256SplitNibbleSimd 32 gfLo3 gfHi3 x = mapLanes 8 32 (gfMul 3) x :=
  checkUniformSimdLanes_sound (by decide +kernel) 32 x

/-- 32-byte split-nibble `vpshufb` multiply by `0x09` equals byte-wise polynomial multiply mod `0x11b`. -/
theorem gf256SplitNibbleSimd_mul9 (x : Nat) :
    gf256SplitNibbleSimd 32 gfLo9 gfHi9 x = mapLanes 8 32 (gfMul 9) x :=
  checkUniformSimdLanes_sound (by decide +kernel) 32 x

/-! ## Refuted mutants -/

/-- Mutant 1: integer `+` (carries) in place of `^^^` in a Gray-code step. -/
def carryGray (x : Nat) : Nat := (x + (x >>> 1)) &&& 0xFF

/-- Carries break F2-linearity, so the basis checker alone cannot certify `carryGray`: it passes on
    unit vectors yet differs at `3`; the exhaustive lane checker rejects it. -/
theorem carryGray_refuted :
    ¬ IsF2Linear carryGray ∧ checkF2LinearBasis 8 carryGray (fun x => (x ^^^ (x >>> 1)) &&& 0xFF) ∧
      carryGray 3 ≠ 2 ∧ checkUniformSimdLanes 8 carryGray (fun x => (x ^^^ (x >>> 1)) &&& 0xFF) = false :=
  ⟨fun h => absurd (h.2 1 2) (by decide), by decide, by decide, by decide⟩

/-- Mutant 2: `vpshufb` indexing `ctrl & 0x1F` across the 128-bit lane boundary. -/
def pshufb256Cross (data ctrl : Nat) : Nat :=
  packLanes 8 32 fun i =>
    let c := getLane 8 ctrl i
    if c &&& 0x80 = 0 then getLane 8 data (c &&& 0x1F) else 0

theorem pshufb256Cross_refuted :
    checkF2LinearBasis 256 (pshufb256Cross · swapCtrl) swapRef = false ∧
      pshufb256Cross (1 <<< 192) swapCtrl ≠ swapRef (1 <<< 192) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Mutant 3: `hiTbl` entry `5` of the `0x03` table corrupted by one bit. -/
theorem gfHi3_corrupt_refuted :
    checkUniformSimdLanes 8 (splitNibbleByte gfLo3 (gfHi3 ^^^ (1 <<< 40))) (gfMul 3) = false ∧
      gf256SplitNibbleSimd 32 gfLo3 (gfHi3 ^^^ (1 <<< 40)) 0x50 ≠ mapLanes 8 32 (gfMul 3) 0x50 :=
  ⟨by decide, by decide⟩

/-! ## Validated shuffle, lane-wise `clmul`, and 128/256-bit GF kernels -/

/-- A control byte that is neither a zero-mask nor a `0..15` index fails the check. -/
theorem checkShuffleCtrl_rejects_oob :
    checkShuffleCtrl 16 (16 : Nat) = false ∧ checkShuffleCtrl 32 (16 : Nat) = false := by
  decide

/-- The byte-reverse and byte-broadcast controls pass the lane check. -/
theorem checkShuffleCtrl_accepts_kernels :
    checkShuffleCtrl 16 byteRevCtrl128 = true ∧ checkShuffleCtrl 32 byteRevCtrl256 = true ∧
      checkShuffleCtrl 16 byteBroadcastCtrl128 = true ∧
      checkShuffleCtrl 32 byteBroadcastCtrl256 = true := by
  decide +kernel

theorem pshufb128Checked_some (data ctrl : Nat) (h : checkShuffleCtrl 16 ctrl = true) :
    pshufb128Checked data ctrl = some (pshufb128 data ctrl) := by
  simp [pshufb128Checked, h]

theorem pshufb256Checked_some (data ctrl : Nat) (h : checkShuffleCtrl 32 ctrl = true) :
    pshufb256Checked data ctrl = some (pshufb256 data ctrl) := by
  simp [pshufb256Checked, h]

theorem pshufbChecked_rejects (data : Nat) :
    pshufb128Checked data 16 = none ∧ pshufb256Checked data 16 = none := by
  simp [pshufb128Checked, pshufb256Checked, checkShuffleCtrl_rejects_oob]

theorem byteRevRef_isF2Linear (numLanes : Nat) : IsF2Linear (byteRevRef numLanes) :=
  packLanes_isF2Linear (fun i => by
    refine ⟨by simp [getLane], fun x y => ?_⟩
    simp [getLane_xor]) _

theorem byteBroadcastRef_isF2Linear (numLanes : Nat) : IsF2Linear (byteBroadcastRef numLanes) :=
  packLanes_isF2Linear (fun i => by
    refine ⟨by simp [getLane], fun x y => ?_⟩
    simp [getLane_xor]) _

/-- 128-bit byte reverse agrees with the scalar per-lane reference on every 128-bit vector. -/
theorem byteRev128_eq_ref : ∀ data, data < 2 ^ 128 → byteRev128 data = byteRevRef 1 data :=
  checkF2LinearBasis_sound (pshufb128_isF2Linear byteRevCtrl128) (byteRevRef_isF2Linear 1)
    (by decide +kernel)

/-- 256-bit per-lane byte reverse agrees with the scalar reference on every 256-bit vector. -/
theorem byteRev256_eq_ref : ∀ data, data < 2 ^ 256 → byteRev256 data = byteRevRef 2 data :=
  checkF2LinearBasis_sound (pshufb256_isF2Linear byteRevCtrl256) (byteRevRef_isF2Linear 2)
    (by decide +kernel)

theorem byteBroadcast128_eq_ref :
    ∀ data, data < 2 ^ 128 → byteBroadcast128 data = byteBroadcastRef 1 data :=
  checkF2LinearBasis_sound (pshufb128_isF2Linear byteBroadcastCtrl128)
    (byteBroadcastRef_isF2Linear 1) (by decide +kernel)

theorem byteBroadcast256_eq_ref :
    ∀ data, data < 2 ^ 256 → byteBroadcast256 data = byteBroadcastRef 2 data :=
  checkF2LinearBasis_sound (pshufb256_isF2Linear byteBroadcastCtrl256)
    (byteBroadcastRef_isF2Linear 2) (by decide +kernel)

/-- Lane-wise 128-bit carryless product agrees with the Horner scalar reference. -/
theorem clmul128LanePair_eq_ref (a b : Nat) :
    clmul128LanePair a b = clmul128LanePairRef a b := by
  unfold clmul128LanePair clmul128LanePairRef
  exact clmul64_eq_horner (getLane 64 a 0) (getLane 64 b 0) (getLane_lt ..) (getLane_lt ..)

/-- Even-quadword 256-bit carryless product agrees with the per-128-bit-lane Horner reference. -/
theorem clmul256EvenLanes_eq_ref (a b : Nat) :
    clmul256EvenLanes a b = clmul256EvenLanesRef a b := by
  have hq (x i : Nat) : getLane 64 (getLane 128 x i) 0 = getLane 64 x (2 * i) := by
    simp only [getLane, Nat.zero_mul, Nat.shiftRight_zero, Nat.and_assoc,
      show laneMask 128 &&& laneMask 64 = laneMask 64 by decide, show 2 * i * 64 = i * 128 by omega]
  simp only [clmul256EvenLanes, clmul256EvenLanesRef, packLanes, hq, Nat.zero_shiftLeft,
    Nat.xor_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  rw [clmul64_eq_horner _ _ (getLane_lt ..) (getLane_lt ..),
    clmul64_eq_horner _ _ (getLane_lt ..) (getLane_lt ..)]

/-- CRC-GF2 fold step agrees with the Horner scalar reference. -/
theorem crcGf2FoldStep_eq_ref (lo hi : Nat) :
    lo < 2 ^ 64 → hi < 2 ^ 64 → crcGf2FoldStep lo hi = crcGf2FoldStepRef lo hi := by
  intro hlo hhi
  unfold crcGf2FoldStep crcGf2FoldStepRef
  rw [clmul64_eq_horner lo hi hlo hhi]

theorem crcGf2Fold128_eq_ref (a : Nat) : crcGf2Fold128 a = crcGf2Fold128Ref a := by
  unfold crcGf2Fold128 crcGf2Fold128Ref
  exact crcGf2FoldStep_eq_ref _ _ (getLane_lt ..) (getLane_lt ..)

/-- 128-bit split-nibble multiply by `0x03` agrees with per-byte `gfMul`. -/
theorem gf256SplitNibble128Mul3_eq_ref (x : Nat) :
    gf256SplitNibble128Mul3 x = gf256ByteRef 3 16 x :=
  checkUniformSimdLanes_sound (by decide +kernel) 16 x

theorem gf256SplitNibble128Mul9_eq_ref (x : Nat) :
    gf256SplitNibble128Mul9 x = gf256ByteRef 9 16 x :=
  checkUniformSimdLanes_sound (by decide +kernel) 16 x

theorem gf256SplitNibble256Mul3_eq_ref (x : Nat) :
    gf256SplitNibble256Mul3 x = gf256ByteRef 3 32 x :=
  gf256SplitNibbleSimd_mul3 x

theorem gf256SplitNibble256Mul9_eq_ref (x : Nat) :
    gf256SplitNibble256Mul9 x = gf256ByteRef 9 32 x :=
  gf256SplitNibbleSimd_mul9 x

/-- Lane-swap mutant of `clmul128`: the product of the high lanes. Wrong on `e0`, and the
bilinear basis checker rejects it against the low-lane reference. -/
def clmul128Swap (a b : Nat) : Nat := clmul64 (getLane 64 a 1) (getLane 64 b 1)

theorem clmul128Swap_refuted :
    clmul128Swap (1 <<< 64) (1 <<< 64) ≠ clmul128LanePairRef (1 <<< 64) (1 <<< 64) ∧
      checkF2BilinearBasis 128 128 clmul128Swap clmul128LanePairRef = false := by
  decide +kernel

/-! ## Scalar `evalPrimOp` / `LeanNative.IR` bridges -/

theorem ir_clmul64_go (a b : UInt64) : ∀ k i acc, i + k = 64 →
    (LeanNative.IR.clmul64.go a b i acc).toNat =
      (acc.toNat ^^^ clmulNat 64 a.toNat b.toNat ^^^ clmulNat i a.toNat b.toNat) % 2 ^ 64 := by
  intro k
  induction k with
  | zero =>
    intro i acc h; subst h
    rw [LeanNative.IR.clmul64.go, dite_eq_right (Nat.lt_irrefl 64), Nat.xor_assoc, Nat.xor_self,
      Nat.xor_zero, Nat.mod_eq_of_lt acc.toNat_lt]
  | succ k ih =>
    intro i acc h; have hi : i < 64 := by omega
    rw [LeanNative.IR.clmul64.go, dite_eq_left hi, ih (i + 1) _ (by omega)]
    have hu : i.toUInt64.toNat = i := by simp; omega
    have hb : (((b >>> i.toUInt64) &&& 1) == 1) = b.toNat.testBit i := by
      have h : (b >>> i.toUInt64 &&& 1).toNat = b.toNat >>> i % 2 := by
        simp [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.and_one_is_mod, Nat.mod_eq_of_lt hi]
      rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod, ← h]
      generalize b >>> i.toUInt64 &&& 1 = x at h ⊢
      rcases Nat.mod_two_eq_zero_or_one (b.toNat >>> i) with h0 | h0 <;> rw [h0] at h <;>
        simp [← UInt64.toNat_inj, h]
    have hs : (a <<< i.toUInt64).toNat = (a.toNat <<< i) % 2 ^ 64 := by
      simp [UInt64.toNat_shiftLeft, hu, Nat.mod_eq_of_lt hi]
    rw [hb, show clmulNat (i + 1) a.toNat b.toNat = clmulNat i a.toNat b.toNat ^^^
      (if b.toNat.testBit i then a.toNat <<< i else 0) from rfl]
    cases b.toNat.testBit i <;> simp only [hs, UInt64.toNat_xor, Nat.xor_mod_two_pow, Nat.mod_mod,
      Nat.xor_zero, ite_true, Bool.false_eq_true, ite_false]
    rw [Nat.xor_comm (clmulNat i _ _ % _)]; simp only [Nat.xor_assoc]
    rw [xor_left_comm (clmulNat 64 _ _ % _), xor_xor_cancel]

/-- The IR's `clmul64` (Eval, LLVM, Metal, PTX) is the low 64 bits of the certified `clmul64`. -/
theorem ir_clmul64_toNat (a b : UInt64) :
    (LeanNative.IR.clmul64 a b).toNat = clmul64 a.toNat b.toNat % 2 ^ 64 := by
  rw [LeanNative.IR.clmul64, ir_clmul64_go a b 64 0 0 rfl, UInt64.toNat_zero, Nat.zero_xor,
    show clmulNat 0 a.toNat b.toNat = 0 from rfl, Nat.xor_zero, clmul64]

/-- Composed with the 128-bit kernel: the IR scalar is the low half of the lane-pair reference. -/
theorem ir_clmul64_eq_lanePairRef (a b : UInt64) :
    (LeanNative.IR.clmul64 a b).toNat = clmul128LanePairRef a.toNat b.toNat % 2 ^ 64 := by
  rw [ir_clmul64_toNat, ← clmul128LanePair_eq_ref, clmul128LanePair, getLane_eq_mod, getLane_eq_mod]
  simp [Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt]

open LeanNative.Semantics.Wave2Specs in
/-- Byte lane `i` of `a ^^^ b` is the scalar `evalPrimOp (.bxor .i8)` of byte lane `i`. -/
theorem laneRef_bxor_byte (a b i : Nat) :
    laneRef (.bxor .i8) .i8 (.ofNat 64 (getLane 8 a i)) (.ofNat 64 (getLane 8 b i)) =
      some (.ofNat 64 (getLane 8 (a ^^^ b) i)) := by
  have hx := getLane_lt 8 a i; have hy := getLane_lt 8 b i
  rw [getLane_xor]
  generalize getLane 8 a i = x at hx ⊢
  generalize getLane 8 b i = y at hy ⊢
  simp [laneRef, LeanNative.Semantics.evalPrimOp, LeanNative.IR.ScalarTy.clamp,
    LeanNative.IR.ScalarTy.mask64, show (LeanNative.IR.ScalarTy.i8 == .i8) = true from rfl]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : y < 2 ^ 64)]
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy)]

open LeanNative.Semantics.Wave2Specs in
/-- Composed with the 128-bit byte reverse: scalar byte XOR of two kernel outputs is the
kernel applied to the XOR, lane by lane. -/
theorem byteRev128_bxor_lane (a b i : Nat) :
    laneRef (.bxor .i8) .i8 (.ofNat 64 (getLane 8 (byteRev128 a) i))
        (.ofNat 64 (getLane 8 (byteRev128 b) i)) =
      some (.ofNat 64 (getLane 8 (byteRev128 (a ^^^ b)) i)) := by
  simp only [laneRef_bxor_byte, byteRev128, (pshufb128_isF2Linear _).2]

/-! ## Kernels against the `evalPrimOp` specs

`clmulEvalPrimSpec` and `shufbEvalPrimSpec` call `evalPrimOp` on the lane `getLane`
names. The folds below track both words of the polynomial product. -/

open LeanNative.IR hiding clmul64
open LeanNative.Semantics

private theorem beq_i64 : (ScalarTy.i64 == ScalarTy.i64) = true := rfl

private theorem beq_i8 : (ScalarTy.i8 == ScalarTy.i8) = true := rfl

private theorem clamp_i64_id (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  unfold ScalarTy.clamp ScalarTy.mask64
  rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

private theorem word_i64 (n : Nat) :
    primWord .i64 n = .word .i64 (BitVec.ofNat 64 n) := by
  simp only [primWord, clamp_i64_id]

private theorem mask64_mod (a : Nat) (ha : a < 2 ^ 64) : a &&& (2 ^ 64 - 1) = a := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

theorem primBand_i64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    primBand .i64 a b = some (a &&& b) := by
  simp only [primBand, primBin, word_i64, evalPrimOp, beq_i64,
    Bool.and_self, ↓reduceIte, clamp_i64_id]
  apply congrArg some
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem primBxor_i64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    primBxor .i64 a b = some ((a ^^^ b) % 2 ^ 64) := by
  simp only [primBxor, primBin, word_i64, evalPrimOp, beq_i64,
    Bool.and_self, ↓reduceIte, clamp_i64_id]
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.xor_mod_two_pow]

private theorem and63_of_lt (k : Nat) (hk : k < 64) : k &&& 63 = k := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hk]

private theorem ofNat_and63 (k : Nat) (hk : k < 64) :
    BitVec.ofNat 64 k &&& 63#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by decide : (63 : Nat) < 2 ^ 64),
    and63_of_lt k hk]

theorem primLshr_i64 (a k : Nat) (ha : a < 2 ^ 64) (hk : k < 64) :
    primLshr .i64 a k = some (a >>> k) := by
  simp only [primLshr, primBin, word_i64, evalPrimOp, beq_i64,
    Bool.and_self, ↓reduceIte, clamp_i64_id, ScalarTy.shiftMask64, ofNat_and63 k hk,
    BitVec.ushiftRight_ofNat_eq]
  apply congrArg some
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

theorem primShl_i64 (a k : Nat) (ha : a < 2 ^ 64) (hk : k < 64) :
    primShl .i64 a k = some ((a <<< k) % 2 ^ 64) := by
  simp only [primShl, primBin, word_i64, evalPrimOp, beq_i64,
    Bool.and_self, ↓reduceIte, clamp_i64_id, ScalarTy.shiftMask64, ofNat_and63 k hk,
    BitVec.shiftLeft_ofNat_eq]
  apply congrArg some
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

theorem primEq1_bits (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    primEq1 a b = some (if a = b then 1 else 0) := by
  simp only [primEq1, word_i64, evalPrimOp, beq_i64, Bool.and_self, ↓reduceIte,
    clamp_i64_id]
  by_cases h : a = b
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  · have hne : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
      apply beq_false_of_ne
      intro heq
      apply h
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact this
    simp only [hne, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    have : (0 : Nat) % 2 ^ 64 = 0 := Nat.zero_mod _
    simp [this, h]

theorem primMask_bit (bit : Nat) (hb : bit = 0 ∨ bit = 1) :
    primMaskOfBit bit = some (if bit = 1 then 2 ^ 64 - 1 else 0) := by
  rcases hb with rfl | rfl
  · simp only [primMaskOfBit, word_i64, evalPrimOp, beq_i64,
      Bool.and_self, ↓reduceIte, clamp_i64_id]
    decide
  · simp only [primMaskOfBit, word_i64, evalPrimOp, beq_i64,
      Bool.and_self, ↓reduceIte, clamp_i64_id]
    decide

private theorem byte_mask (a : Nat) (ha : a < 256) : a &&& 255 = a := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

theorem primBand_i8_byte (a mask : Nat) (ha : a < 256) (hm : mask < 256) :
    primBand .i8 a mask = some (a &&& mask) := by
  have h : a &&& mask < 256 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  simp only [primBand, primBin, primWord, evalPrimOp, beq_i8, Bool.and_self, ↓reduceIte,
    ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mask < 2 ^ 64),
    show (255 : Nat) % 2 ^ 64 = 255 by decide, byte_mask a ha, byte_mask mask hm,
    byte_mask _ h]

private theorem gate_spec (x b k : Nat) (hx : x < 2 ^ 64) (hb : b < 2 ^ 64) (hk : k < 64) :
    clmulGate x b k = some (if b.testBit k then x else 0) := by
  have hbit : (b >>> k) &&& 1 = if b.testBit k then 1 else 0 := by
    simp [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm]
    cases Nat.mod_two_eq_zero_or_one (b >>> k) <;> simp_all
  simp only [clmulGate, primLshr_i64 b k hb hk, bind, Option.bind,
    primBand_i64 _ 1 (Nat.lt_of_le_of_lt (Nat.shiftRight_le b k) hb) (by decide), hbit]
  by_cases h : b.testBit k
  · simp only [h, ite_true, primMask_bit 1 (Or.inr rfl), primBand_i64 x (2 ^ 64 - 1) hx (by decide), mask64_mod x hx]
  · simp [h, primMask_bit 0 (Or.inl rfl), primBand_i64 x 0 hx (by decide)]

/-- One low product bit of `clmulEvalStepLo` is the `clmulNat` bit, computed by `evalPrimOp`. -/
theorem clmulEvalStepLo_spec (src b bit acc : Nat) (hs : src < 2 ^ 64) (hb : b < 2 ^ 64)
    (hk : bit < 64) (ha : acc < 2 ^ 64) :
    clmulEvalStepLo src b bit acc =
      some ((acc ^^^ if b.testBit bit then (src <<< bit) % 2 ^ 64 else 0) % 2 ^ 64) := by
  have hm := Nat.mod_lt (src <<< bit) (Nat.two_pow_pos 64)
  simp only [clmulEvalStepLo, clmulPlacedLo, primShl_i64 src bit hs hk, bind, Option.bind,
    gate_spec _ b bit hm hb hk]
  exact primBxor_i64 _ _ ha (by split <;> omega)

/-- The low fold is `clmulNat`, reduced to 64 bits. `clmulEvalGoLo` counts the bits still
to fold, and `clmulNat` counts the bits already consumed, so the step index is `n`. -/
theorem clmulEvalGoLo_spec (src b n acc : Nat) (hs : src < 2 ^ 64) (hb : b < 2 ^ 64)
    (hn : n ≤ 64) (ha : acc < 2 ^ 64) :
    clmulEvalGoLo src b n acc =
      some ((acc ^^^ (clmulNat n src b % 2 ^ 64)) % 2 ^ 64) := by
  induction n generalizing acc with
  | zero =>
    simp [clmulEvalGoLo, clmulNat, Nat.xor_zero, Nat.mod_eq_of_lt ha]
  | succ n ih =>
    unfold clmulEvalGoLo
    have hstep := clmulEvalStepLo_spec src b n acc hs hb (by omega) ha
    simp only [hstep, bind, Option.bind]
    rw [ih _ (by omega) (Nat.mod_lt _ (by decide))]
    simp only [Option.some.injEq]
    by_cases ht : b.testBit n
    · simp only [ht, clmulNat, ite_true]
      apply congrArg (fun z => z % 2 ^ 64)
      rw [← Nat.xor_mod_two_pow]
      rw [Nat.xor_assoc]
      rw [Nat.xor_comm ((src <<< n) % 2 ^ 64) (clmulNat n src b)]
      rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_mod, ← Nat.xor_mod_two_pow,
        Nat.mod_eq_of_lt ha]
    · simp only [ht, clmulNat]
      simp only [show (false = true) = False by decide, ite_false, Nat.xor_zero]
      rw [Nat.xor_mod_two_pow, Nat.mod_mod, Nat.xor_mod_two_pow, Nat.mod_mod]

private theorem high_shift (a k : Nat) (hk : k < 64) :
    (a <<< k) >>> 64 = a >>> (64 - k) := by
  conv => lhs; rhs; rw [show 64 = k + (64 - k) by omega]
  rw [Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

theorem clmulEvalStepHi_spec (a b k acc : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hk : k < 64) (hc : acc < 2 ^ 64) :
    clmulEvalStepHi a b k acc =
      some (acc ^^^ (if b.testBit k then (a <<< k) >>> 64 else 0)) := by
  have hp : clmulPlacedHi a k = some (a >>> (64 - k)) := by
    simp only [clmulPlacedHi, primEq1_bits k 0 (by omega) (by decide), bind, Option.bind]
    by_cases h : k = 0
    · simp [h, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ha]
    · simp [h, primLshr_i64 a (64 - k) ha (by omega)]
  have hs := Nat.lt_of_le_of_lt (Nat.shiftRight_le a (64 - k)) ha
  simp only [clmulEvalStepHi, hp, bind, Option.bind, gate_spec _ b k hs hb hk, high_shift a k hk]
  have ht : (if b.testBit k then a >>> (64 - k) else 0) < 2 ^ 64 := by split <;> omega
  rw [primBxor_i64 _ _ hc ht, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hc ht)]

theorem clmulEvalGoHi_spec (a b n acc : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hn : n ≤ 64) (hc : acc < 2 ^ 64) :
    clmulEvalGoHi a b n acc = some (acc ^^^ (clmulNat n a b >>> 64)) := by
  induction n generalizing acc with
  | zero => simp [clmulEvalGoHi, clmulNat]
  | succ n ih =>
    have hk : n < 64 := by omega
    have ht : (if b.testBit n then (a <<< n) >>> 64 else 0) < 2 ^ 64 := by
      split
      · rw [high_shift a n hk]
        exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) ha
      · decide
    simp only [clmulEvalGoHi, clmulEvalStepHi_spec a b n acc ha hb hk hc, bind, Option.bind]
    rw [ih _ (by omega) (Nat.xor_lt_two_pow hc ht), clmulNat, xor_shiftRight, Nat.xor_assoc]
    split <;> simp [Nat.xor_comm]

private theorem join_words (x w : Nat) : x % 2 ^ w ^^^ ((x >>> w) <<< w) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < w
  · simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h, Nat.not_le.mpr h]
  · simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h,
      Nat.le_of_not_gt h, Nat.testBit_shiftRight,
      Nat.add_sub_of_le (Nat.le_of_not_gt h)]

theorem clmulEvalPrimLo_spec (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    clmulEvalPrimLo a b = some (clmul64 a b % 2 ^ 64) := by
  rw [clmulEvalPrimLo, clmulEvalGoLo_spec _ _ _ _ ha hb (by decide) (by decide),
    Nat.zero_xor, Nat.mod_mod, clmul64]

theorem clmulEvalPrimHi_spec (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    clmulEvalPrimHi a b = some (clmul64 a b >>> 64) := by
  rw [clmulEvalPrimHi, clmulEvalGoHi_spec _ _ _ _ ha hb (by decide) (by decide),
    Nat.zero_xor, clmul64]

theorem clmulEvalPrimSpec_agrees (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    clmulEvalPrimSpec a b = some (clmul64 a b) := by
  unfold clmulEvalPrimSpec
  rw [← clmulEvalPrimLo, ← clmulEvalPrimHi, clmulEvalPrimLo_spec a b ha hb,
    clmulEvalPrimHi_spec a b ha hb]
  exact congrArg some (join_words _ 64)

theorem clmul128_evalPrimOp (a b : Nat) :
    clmul128EvalRef a b = some (clmul128LanePair a b) :=
  clmulEvalPrimSpec_agrees _ _ (getLane_lt ..) (getLane_lt ..)

theorem clmul256_evalPrimOp (a b : Nat) :
    clmul256EvalRef a b = some (clmul256EvenLanes a b) := by
  unfold clmul256EvalRef
  rw [clmulEvalPrimSpec_agrees _ _ (getLane_lt ..) (getLane_lt ..),
    clmulEvalPrimSpec_agrees _ _ (getLane_lt ..) (getLane_lt ..)]
  rfl

theorem shufbEvalPrimByte_spec (d c i : Nat) :
    shufbEvalPrimByte d c i = some (shufbByte d c i) := by
  have hc := getLane_lt 8 c i
  have ht : getLane 8 c i &&& 128 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [shufbEvalPrimByte, shufbByte, primBand_i8_byte _ 128 hc (by decide),
    primBand_i8_byte _ 15 hc (by decide), bind, Option.bind,
    primEq1_bits _ 0 ht (by decide)]
  by_cases h : getLane 8 c i &&& 128 = 0
  · simp only [h, ite_true, primMask_bit 1 (Or.inr rfl),
      show (2 ^ 64 - 1) % 256 = 255 by decide,
      primBand_i8_byte _ 255 (getLane_lt 8 d _) (by decide), byte_mask _ (getLane_lt 8 d _)]
  · simp [h, primMask_bit 0 (Or.inl rfl), primBand_i8_byte _ 0 (getLane_lt 8 d _) (by decide)]

private theorem shufbByte_lt (d c i : Nat) : shufbByte d c i < 256 := by
  simp only [shufbByte]
  split
  · exact getLane_lt ..
  · decide

private theorem shufb_go (m d c n : Nat) (hn : n ≤ m) :
    shufbEvalPrimSpec.go m d c n =
      some (packLanes 8 n (fun j => shufbByte d c (m - n + j)) <<< (8 * (m - n))) := by
  induction n with
  | zero => simp [shufbEvalPrimSpec.go, packLanes]
  | succ n ih =>
    rw [shufbEvalPrimSpec.go]
    dsimp only
    rw [shufbEvalPrimByte_spec, ih (by omega)]
    simp only [bind, Option.bind, pure, byte_mask _ (shufbByte_lt ..),
      packLanes, Nat.add_zero, xor_shiftLeft, ← Nat.shiftLeft_add]
    rw [show 8 + 8 * (m - (n + 1)) = 8 * (m - n) by omega]
    have h (j : Nat) : m - (n + 1) + (j + 1) = m - n + j := by omega
    simp only [h]

theorem shufbEvalPrimSpec_agrees (m d c : Nat) :
    shufbEvalPrimSpec m d c = some (packLanes 8 m (shufbByte d c)) := by
  simpa [shufbEvalPrimSpec] using shufb_go m d c m (Nat.le_refl _)

theorem pshufb128_evalPrimOp (d c : Nat) : pshufb128EvalRef d c = some (pshufb128 d c) :=
  shufbEvalPrimSpec_agrees 16 d c

theorem pshufb256_evalPrimOp (d c : Nat) : pshufb256EvalRef d c = some (pshufb256 d c) :=
  shufbEvalPrimSpec_agrees 32 d c

theorem byteRev128_evalPrimOp (d : Nat) : byteRevEvalRef 1 d = some (byteRev128 d) :=
  pshufb128_evalPrimOp d byteRevCtrl128

theorem byteRev256_evalPrimOp (d : Nat) : byteRevEvalRef 2 d = some (byteRev256 d) :=
  pshufb256_evalPrimOp d byteRevCtrl256

theorem byteBroadcast128_evalPrimOp (d : Nat) :
    byteBroadcastEvalRef 1 d = some (byteBroadcast128 d) :=
  pshufb128_evalPrimOp d byteBroadcastCtrl128

theorem byteBroadcast256_evalPrimOp (d : Nat) :
    byteBroadcastEvalRef 2 d = some (byteBroadcast256 d) :=
  pshufb256_evalPrimOp d byteBroadcastCtrl256

/-! ## Scalar GF(2^8) agreement -/

/-- Check the scalar instruction sequence on all 256 inputs for each coefficient. -/
theorem gf256EvalPrimByte_spec (c x : Nat) (hc : c = 3 ∨ c = 9) (hx : x < 256) :
    gf256EvalPrimByte c x = some (gfMul c x) := by
  have check : (List.range 256).all (fun b =>
      gf256EvalPrimByte c b == some (gfMul c b)) = true := by
    rcases hc with rfl | rfl <;> decide +kernel
  simp at check
  exact check x hx

/-- Lift the exhaustive scalar check to all packed inputs, including leading zero bytes. -/
theorem gf256EvalRef_agrees (c n x : Nat) (hc : c = 3 ∨ c = 9) :
    gf256EvalRef c n x = some (gf256ByteRef c n x) := by
  have go (k i : Nat) : gf256EvalRef.go c x k i =
      some (packLanes 8 k fun j => gfMul c (getLane 8 x (i + j))) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      simp [gf256EvalRef.go, gf256EvalPrimByte_spec c _ hc (getLane_lt 8 x i),
        ih, packLanes, Nat.add_assoc, Nat.add_comm 1]
  simpa [gf256EvalRef, gf256ByteRef, mapLanes] using go n 0

theorem gf256SplitNibble128Mul3_evalPrimOp (x : Nat) :
    gf256EvalRef 3 16 x = some (gf256SplitNibble128Mul3 x) := by
  rw [gf256SplitNibble128Mul3_eq_ref, gf256EvalRef_agrees 3 16 x (by decide)]

theorem gf256SplitNibble128Mul9_evalPrimOp (x : Nat) :
    gf256EvalRef 9 16 x = some (gf256SplitNibble128Mul9 x) := by
  rw [gf256SplitNibble128Mul9_eq_ref, gf256EvalRef_agrees 9 16 x (by decide)]

theorem gf256SplitNibble256Mul3_evalPrimOp (x : Nat) :
    gf256EvalRef 3 32 x = some (gf256SplitNibble256Mul3 x) := by
  rw [gf256SplitNibble256Mul3_eq_ref, gf256EvalRef_agrees 3 32 x (by decide)]

theorem gf256SplitNibble256Mul9_evalPrimOp (x : Nat) :
    gf256EvalRef 9 32 x = some (gf256SplitNibble256Mul9 x) := by
  rw [gf256SplitNibble256Mul9_eq_ref, gf256EvalRef_agrees 9 32 x (by decide)]

/-! ## Bilinearity of the packed kernels -/

private theorem linear_quadword (f : Nat → Nat) (hf : IsF2Linear f) (i : Nat) :
    IsF2Linear (fun x => f (getLane 64 x i)) := by
  refine ⟨?_, fun x y => by simp only [getLane_xor, hf.2]⟩
  simpa [getLane] using hf.1

private theorem linear_pair (f g : Nat → Nat) (hf : IsF2Linear f) (hg : IsF2Linear g) :
    IsF2Linear (fun x => (f x &&& laneMask 128) ^^^ ((g x &&& laneMask 128) <<< 128)) := by
  refine ⟨by simp [hf.1, hg.1], fun x y => ?_⟩
  simp only [hf.2, hg.2, Nat.and_xor_distrib_right, xor_shiftLeft, Nat.xor_assoc]
  rw [xor_left_comm (f y &&& laneMask 128)]

theorem clmul128_bilinear :
    (∀ b, IsF2Linear (clmul128LanePair · b)) ∧ (∀ a, IsF2Linear (clmul128LanePair a)) :=
  ⟨fun b => linear_quadword _ (clmulNat_isF2Linear_left 64 (getLane 64 b 0)) 0,
   fun a => linear_quadword _ (clmulNat_isF2Linear_right 64 (getLane 64 a 0)) 0⟩

theorem clmul256_bilinear :
    (∀ b, IsF2Linear (clmul256EvenLanes · b)) ∧ (∀ a, IsF2Linear (clmul256EvenLanes a)) :=
  ⟨fun b => linear_pair _ _
    (clmul128_bilinear.1 b)
    (linear_quadword _ (clmulNat_isF2Linear_left 64 (getLane 64 b 2)) 2),
   fun a => linear_pair _ _
    (clmul128_bilinear.2 a)
    (linear_quadword _ (clmulNat_isF2Linear_right 64 (getLane 64 a 2)) 2)⟩

/-- Both packed products pass every unit pair against the independent Horner kernels.
The underlying 64 × 64 basis computation is shared by the two lane proofs. -/
theorem clmul_basis_positive :
    checkF2BilinearBasis 128 128 clmul128LanePair clmul128LanePairRef = true ∧
    checkF2BilinearBasis 256 256 clmul256EvenLanes clmul256EvenLanesRef = true := by
  simp [checkF2BilinearBasis, checkF2LinearBasis, clmul128LanePair_eq_ref, clmul256EvenLanes_eq_ref]

/-- With multiplier one, exchanging the input quadwords loses the first unit vector. -/
theorem clmul_swapRef_rejected :
    clmul128LanePair (swapRef 1) 1 ≠ clmul128LanePairRef 1 1 ∧
    checkF2LinearBasis 128 (fun x => clmul128LanePair (swapRef x) 1)
      (clmul128LanePairRef · 1) = false ∧
    checkF2LinearBasis 256 (fun x => clmul256EvenLanes (swapRef x) 1)
      (clmul256EvenLanesRef · 1) = false := by
  decide +kernel

/-- Exchanging indices 15 and 14 in bytes 16 and 17 preserves legality.
The upper lane unit at byte 15 distinguishes the mutant from reversal. -/
def upperSwapCtrl : Nat := byteRevCtrl256 ^^^ (0x0101 <<< 128)

theorem shuffle_permutation_rejected :
    checkShuffleCtrl 32 upperSwapCtrl = true ∧
    pshufb256 (1 <<< 248) upperSwapCtrl ≠ byteRevRef 2 (1 <<< 248) ∧
    checkF2LinearBasis 256 (pshufb256 · upperSwapCtrl) (byteRevRef 2) = false := by
  decide +kernel

theorem shuffle_upper_oob_rejected (d : Nat) :
    checkShuffleCtrl 32 (16 <<< 248) = false ∧ pshufb256Checked d (16 <<< 248) = none := by
  have h : checkShuffleCtrl 32 (16 <<< 248) = false := by decide +kernel
  exact ⟨h, by simp only [pshufb256Checked, h, Bool.false_eq_true, ite_false]⟩

/-- The mask on each 128-bit product preserves every coefficient. -/
theorem clmul64_lt (a b : Nat) (ha : a < 2 ^ 64) : clmul64 a b < 2 ^ 128 := by
  suffices ∀ n ≤ 64, clmulNat n a b < 2 ^ 128 from this 64 (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => simp [clmulNat]
  | succ n ih =>
    rw [clmulNat]
    apply Nat.xor_lt_two_pow (ih (by omega))
    split
    · rw [Nat.shiftLeft_eq]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos n))
        (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    · decide

/-- Project either product from the packed result. Bits 64..127 of each lane survive. -/
theorem clmul256_product (a b i : Nat) (hi : i < 2) :
    getLane 128 (clmul256EvenLanes a b) i =
      clmul64 (getLane 64 a (2 * i)) (getLane 64 b (2 * i)) := by
  let p := fun j => clmul64 (getLane 64 a (2 * j)) (getLane 64 b (2 * j))
  have hp (j : Nat) : p j < 2 ^ 128 := clmul64_lt _ _ (getLane_lt ..)
  have hm (j : Nat) : p j &&& laneMask 128 = p j := by
    rw [laneMask, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hp j)]
  have he : clmul256EvenLanes a b = packLanes 128 2 p := by
    change (p 0 &&& laneMask 128) ^^^ ((p 1 &&& laneMask 128) <<< 128) = _
    simp [hm, packLanes]
  rw [he]
  exact getLane_packLanes _ _ p _ hi fun j _ => hp j

/-- The high word of a low-by-high multiply is the scalar CRC fold. -/
theorem crcGf2Fold128_evalPrimOp (a : Nat) :
    clmulEvalPrimHi (getLane 64 a 0) (getLane 64 a 1) = some (crcGf2Fold128 a) :=
  clmulEvalPrimHi_spec _ _ (getLane_lt ..) (getLane_lt ..)

/-- For either 128-bit lane, reading back the packed product gives exactly the
two scalar output words computed from that lane's even quadwords. -/
theorem clmul256_evalPrimOp_lane (a b i : Nat) (hi : i < 2) :
    clmulEvalPrimSpec (getLane 64 a (2 * i)) (getLane 64 b (2 * i)) =
      some (getLane 128 (clmul256EvenLanes a b) i) := by
  rw [clmul256_product _ _ _ hi]
  exact clmulEvalPrimSpec_agrees _ _ (getLane_lt ..) (getLane_lt ..)

/-- The checked interface rejects invalid indices before applying the hardware mask. -/
theorem pshufb128Checked_evalPrimOp (d c : Nat) :
    pshufb128Checked d c = if checkShuffleCtrl 16 c then pshufb128EvalRef d c else none := by
  rw [pshufb128_evalPrimOp, pshufb128Checked]

theorem pshufb256Checked_evalPrimOp (d c : Nat) :
    pshufb256Checked d c = if checkShuffleCtrl 32 c then pshufb256EvalRef d c else none := by
  rw [pshufb256_evalPrimOp, pshufb256Checked]

end LeanNative.Proofs.Passes.F2Simd
