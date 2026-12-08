import LeanNative.Certs.F2Simd

/-!
# Soundness of F2-Linear & Lane-Basis Wide-SIMD Certificates
(`LeanNative.Proofs.Passes.F2SimdProofs`)

1. `getLane_mapLanes` / `getLane_zipLanes` and `checkUniformSimdLanes_sound`: a lane-uniform kernel
   checked on `2 ^ w` lane values is equal on every `n`-lane vector.
2. `checkF2LinearBasis_sound` / `checkF2BilinearBasis_sound`: F2-(bi)linear maps agreeing on unit
   vectors agree on all inputs; applied to `clmul64` (vs. Horner), `pshufb256`, and GF(2^8).
3. Refuted mutants: carry arithmetic, cross-lane `vpshufb`, corrupted split-nibble table entry.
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

/-- `pclmulqdq` model equals the Horner reference on all 64-bit operands (`64 × 64` basis pairs). -/
theorem clmul64_eq_horner : ∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → clmul64 a b = clmulHorner 64 a b :=
  checkF2BilinearBasis_sound (clmulNat_isF2Linear_left 64) (clmulNat_isF2Linear_right 64)
    (clmulHorner_isF2Linear_left 64) (clmulHorner_isF2Linear_right 64) (by decide +kernel)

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

end LeanNative.Proofs.Passes.F2Simd
