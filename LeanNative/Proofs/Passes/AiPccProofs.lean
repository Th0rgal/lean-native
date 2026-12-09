import LeanNative.Analysis.AiPcc

/-!
# Soundness Proofs for the Reduced-Product `AiPcc` Checker (`LeanNative.Proofs.Passes.AiPccProofs`)

Kernel-checked soundness theorems for `LeanNative.Analysis.AiPcc` (`0 sorryAx`, `0 native_decide`,
`0 bv_decide`, `0 trustCompiler`).  Every type is declared in the Analysis file because
`turbo-lean.toml` forbids `inductive` / `structure` declarations under `LeanNative/Proofs/**`.

Proof engineering: all bit reasoning goes through `Nat.testBit` + `Nat.eq_of_testBit_eq`, so no
goal ever needs bit-blasting or `bv_decide`; `omega` only ever sees linear index arithmetic.
-/

namespace LeanNative.Proofs.Passes

open LeanNative.Analysis

/-! ## Bit-search helper: `firstSetBit` is the lowest set bit -/

theorem firstSetBit_le (m : Nat) : ∀ n, firstSetBit m n ≤ n
  | 0 => by simp [firstSetBit]
  | n + 1 => by
    simp only [firstSetBit]
    split
    · omega
    · have := firstSetBit_le (m / 2) n
      omega

/-- Every bit strictly below `firstSetBit m n` is clear in `m`. -/
theorem firstSetBit_spec (m : Nat) : ∀ n i, i < firstSetBit m n → m.testBit i = false
  | 0, i, h => by simp [firstSetBit] at h
  | n + 1, i, h => by
    by_cases hm : m.testBit 0 = true
    · simp [firstSetBit, hm] at h
    · have hm' : m.testBit 0 = false := Bool.eq_false_iff.mpr hm
      simp only [firstSetBit, hm', Bool.false_eq_true, ite_false] at h
      cases i with
      | zero => exact hm'
      | succ j =>
        rw [Nat.testBit_succ]
        exact firstSetBit_spec (m / 2) n j (by omega)

theorem lowestUnknown_le (u : Nat) : lowestUnknown u ≤ wordBits := firstSetBit_le u wordBits

/-- The unknown-prefix mask used by `tnumAdd` is known exactly below the prefix width. -/
theorem highMask_testBit {k i : Nat} (hk : k ≤ wordBits) (hi : i < wordBits)
    (hm : ((2 ^ (wordBits - k) - 1) <<< k).testBit i = false) : i < k := by
  simp only [Nat.testBit_shiftLeft] at hm
  by_cases h : i ≥ k
  · simp only [decide_eq_true h, Bool.true_and, Nat.testBit_two_pow_sub_one] at hm
    have hlt : i - k < wordBits - k := by omega
    rw [decide_eq_true hlt] at hm
    cases hm
  · omega

/-! ## Word-level complement -/

theorem wnot_testBit (x : Nat) {i : Nat} (hi : i < wordBits) :
    (wnot x).testBit i = !(x.testBit i) := by
  unfold wnot wordMask
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases x.testBit i <;> rfl

/-! ## `Tnum`: constants and bitwise transfer functions -/

theorem Tnum.mem_ofNat (v : Nat) : (Tnum.ofNat v).mem v := by
  unfold Tnum.mem
  intro i hi _
  simp only [Tnum.ofNat, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

theorem tnumAnd_sound {a b : Tnum} {v w : Nat} (ha : a.mem v) (hb : b.mem w) :
    (tnumAnd a b).mem (wand v w) := by
  unfold Tnum.mem
  intro i hi hm
  simp only [tnumAnd, wand, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_and, Nat.testBit_or] at hm ⊢
  have ha' : a.mask.testBit i = false → v.testBit i = a.value.testBit i := ha i hi
  have hb' : b.mask.testBit i = false → w.testBit i = b.value.testBit i := hb i hi
  cases ha1 : a.mask.testBit i <;> cases hb1 : b.mask.testBit i <;> simp_all

theorem tnumOr_sound {a b : Tnum} {v w : Nat} (ha : a.mem v) (hb : b.mem w) :
    (tnumOr a b).mem (wor v w) := by
  unfold Tnum.mem
  intro i hi hm
  simp only [tnumOr, wor, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_or] at hm ⊢
  have ha' : a.mask.testBit i = false → v.testBit i = a.value.testBit i := ha i hi
  have hb' : b.mask.testBit i = false → w.testBit i = b.value.testBit i := hb i hi
  cases ha1 : a.mask.testBit i <;> cases hb1 : b.mask.testBit i <;> simp_all

theorem tnumXor_sound {a b : Tnum} {v w : Nat} (ha : a.mem v) (hb : b.mem w) :
    (tnumXor a b).mem (wxor v w) := by
  unfold Tnum.mem
  intro i hi hm
  simp only [tnumXor, wxor, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_or, Nat.testBit_xor] at hm ⊢
  have ha' : a.mask.testBit i = false → v.testBit i = a.value.testBit i := ha i hi
  have hb' : b.mask.testBit i = false → w.testBit i = b.value.testBit i := hb i hi
  cases ha1 : a.mask.testBit i <;> cases hb1 : b.mask.testBit i <;> simp_all

theorem tnumShl_sound {a : Tnum} {v : Nat} (k : Nat) (ha : a.mem v) :
    (tnumShl a k).mem (v <<< k) := by
  unfold Tnum.mem
  intro i hi hm
  simp only [tnumShl, Nat.testBit_shiftLeft] at hm ⊢
  by_cases hk : i ≥ k
  · simp only [decide_eq_true hk, Bool.true_and] at hm ⊢
    have hik : i - k < wordBits := by omega
    rw [ha (i - k) hik hm]
  · simp [decide_eq_false hk]

theorem tnumShr_sound {a : Tnum} {v : Nat} (k : Nat) (ha : a.mem v) (hv : v < 2 ^ wordBits)
    (hval : a.value < 2 ^ wordBits) : (tnumShr a k).mem (v >>> k) := by
  unfold Tnum.mem
  intro i hi hm
  simp only [tnumShr, Nat.testBit_shiftRight] at hm ⊢
  by_cases hik : k + i < wordBits
  · exact ha (k + i) hik hm
  · have hpow : 2 ^ wordBits ≤ 2 ^ (k + i) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-! ## `Tnum`: carry-aware prefix addition -/

/-- If no bit of `t.mask` below `k` is set, `v` and `t.value` agree modulo `2 ^ k`. -/
theorem mem_low_mod {t : Tnum} {v : Nat} {k : Nat} (h : t.mem v) (hk : k ≤ wordBits)
    (hclear : ∀ i, i < k → t.mask.testBit i = false) : v % 2 ^ k = t.value % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi, h i (by omega) (hclear i hi)]
  · simp [hi]

/-- Prefix form of known-bits addition: below `k` both operands are exact, so the sum is exact. -/
theorem prefix_add_sound {a b : Tnum} {v w : Nat} {k : Nat} (hk : k ≤ wordBits)
    (hclear : ∀ j, j < k → (a.mask ||| b.mask).testBit j = false)
    (ha : a.mem v) (hb : b.mem w) :
    ∀ i, i < wordBits → ((2 ^ (wordBits - k) - 1) <<< k).testBit i = false →
      (wadd v w).testBit i = ((a.value + b.value) % 2 ^ k).testBit i := by
  intro i hi hm
  have hik : i < k := highMask_testBit hk hi hm
  have hma : ∀ j, j < k → a.mask.testBit j = false := fun j hj => by
    have h := hclear j hj
    simp only [Nat.testBit_or] at h
    cases h1 : a.mask.testBit j <;> cases h2 : b.mask.testBit j <;> simp_all
  have hmb : ∀ j, j < k → b.mask.testBit j = false := fun j hj => by
    have h := hclear j hj
    simp only [Nat.testBit_or] at h
    cases h1 : a.mask.testBit j <;> cases h2 : b.mask.testBit j <;> simp_all
  have hva : v % 2 ^ k = a.value % 2 ^ k := mem_low_mod ha hk hma
  have hvb : w % 2 ^ k = b.value % 2 ^ k := mem_low_mod hb hk hmb
  have hsum : (v + w) % 2 ^ k = (a.value + b.value) % 2 ^ k := by
    calc (v + w) % 2 ^ k
      _ = ((v % 2 ^ k) + (w % 2 ^ k)) % 2 ^ k := Nat.add_mod v w (2 ^ k)
      _ = ((a.value % 2 ^ k) + (b.value % 2 ^ k)) % 2 ^ k := by rw [hva, hvb]
      _ = (a.value + b.value) % 2 ^ k := (Nat.add_mod a.value b.value (2 ^ k)).symm
  unfold wadd
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and]
  have htest := congrArg (fun x => x.testBit i) hsum
  rw [Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and,
    Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and] at htest
  exact htest

theorem tnumAdd_sound {a b : Tnum} {v w : Nat} (ha : a.mem v) (hb : b.mem w) :
    (tnumAdd a b).mem (wadd v w) := by
  unfold Tnum.mem
  intro i hi hm
  simp only [tnumAdd] at hm ⊢
  have hclear : ∀ j, j < lowestUnknown (a.mask ||| b.mask) →
      (a.mask ||| b.mask).testBit j = false := fun j hj =>
    firstSetBit_spec (a.mask ||| b.mask) wordBits j hj
  exact prefix_add_sound (lowestUnknown_le _) hclear ha hb i hi hm

theorem tnumNeg_sound {a : Tnum} {v : Nat} (_ha : a.mem v) : (tnumNeg a).mem (wneg v) := by
  unfold Tnum.mem
  intro i hi hm
  simp only [tnumNeg, wordMask, Nat.testBit_two_pow_sub_one, decide_eq_true hi] at hm
  cases hm

theorem tnumSub_sound {a b : Tnum} {v w : Nat} (ha : a.mem v) (hb : b.mem w) :
    (tnumSub a b).mem (wsub v w) :=
  tnumAdd_sound ha (tnumNeg_sound hb)

/-! ## `Tnum`: lattice laws and the computable order used by the checker -/

theorem Tnum.le_refl (t : Tnum) : t.le t := fun _ h => h

theorem Tnum.le_trans {a b c : Tnum} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  fun v hv => h2 v (h1 v hv)

/-- The computable order `leB` is sound for the semantic order `le`. -/
theorem Tnum.leB_sound {t t' : Tnum} (h : t.leB t' = true) : t.le t' := by
  intro v hv i hi hm
  simp only [Tnum.leB, Bool.and_eq_true, beq_iff_eq] at h
  have hnot : (wnot t'.mask).testBit i = true := by
    rw [wnot_testBit _ hi, hm]; rfl
  have h1 : (t.mask.testBit i && (wnot t'.mask).testBit i) = false := by
    have hc := congrArg (fun x => x.testBit i) h.1
    rw [Nat.testBit_and, Nat.zero_testBit] at hc
    exact hc
  have h2 : ((t.value.testBit i ^^ t'.value.testBit i) && (wnot t'.mask).testBit i) = false := by
    have hc := congrArg (fun x => x.testBit i) h.2
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hc
    exact hc
  rw [hnot, Bool.and_true] at h1 h2
  rw [hv i hi h1]
  cases hv1 : t.value.testBit i <;> cases hv2 : t'.value.testBit i <;> simp_all

theorem Tnum.join_sound {a b : Tnum} {v : Nat} (h : a.mem v ∨ b.mem v) :
    (Tnum.join a b).mem v := by
  unfold Tnum.mem
  intro i hi hm
  simp only [Tnum.join] at hm ⊢
  have hnot : (wnot ((a.mask ||| b.mask) ||| (a.value ^^^ b.value))).testBit i = true := by
    rw [wnot_testBit _ hi, hm]; rfl
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at hm ⊢
  simp only [Bool.or_eq_false_iff] at hm
  rw [hnot, Bool.and_true]
  have heq : a.value.testBit i = b.value.testBit i := by
    cases h3 : a.value.testBit i <;> cases h4 : b.value.testBit i <;> simp_all
  cases h with
  | inl ha => rw [ha i hi hm.1.1, heq, Bool.or_self]
  | inr hb => rw [hb i hi hm.1.2, ← heq, Bool.or_self]

theorem Tnum.meet_sound {a b : Tnum} {v : Nat} (ha : a.mem v) (hb : b.mem v) :
    (Tnum.meet a b).mem v := by
  unfold Tnum.mem
  intro i hi hm
  simp only [Tnum.meet] at hm ⊢
  have hnot : (wnot (a.mask ||| b.mask)).testBit i = true := by
    rw [wnot_testBit _ hi, hm]; rfl
  simp only [Nat.testBit_and, Nat.testBit_or] at hm ⊢
  simp only [Bool.or_eq_false_iff] at hm
  have hv1 : v.testBit i = a.value.testBit i := ha i hi hm.1
  have heq : a.value.testBit i = b.value.testBit i := (ha i hi hm.1).symm.trans (hb i hi hm.2)
  rw [hnot, Bool.and_true, hv1, heq, Bool.and_self]

/-! ## Modular helpers -/

theorem mod_add_left (x y m : Nat) : ((x % m) + y) % m = (x + y) % m := by
  have h1 := Nat.add_mod x y m
  have h2 := Nat.add_mod (x % m) y m
  rw [Nat.mod_mod] at h2
  exact h2.trans h1.symm

theorem mod_add_right (x y m : Nat) : (x + (y % m)) % m = (x + y) % m := by
  rw [Nat.add_comm x (y % m), mod_add_left, Nat.add_comm y x]

theorem mod_mul_left (x y m : Nat) : ((x % m) * y) % m = (x * y) % m := by
  have h1 := Nat.mul_mod x y m
  have h2 := Nat.mul_mod (x % m) y m
  rw [Nat.mod_mod] at h2
  exact h2.trans h1.symm

/-- `(M - y) mod M` is `M - y` for `0 < y < M`, and `0` for `y = 0`. -/
theorem sub_mod_add {M y : Nat} (_hM : 0 < M) (hy : y < M) :
    (M - y) % M + y = if y = 0 then 0 else M := by
  by_cases h0 : y = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [h0]
    omega

/-! ## `WInt`: wrapped intervals -/

theorem WInt.mem_ofNat {v : Nat} (hv : v < 2 ^ wordBits) : (WInt.ofNat v).mem v := by
  refine ⟨0, by simp [WInt.ofNat], ?_⟩
  show v = (v % 2 ^ wordBits + 0) % 2 ^ wordBits
  rw [Nat.add_zero, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv]

theorem WInt.mem_top {v : Nat} (hv : v < 2 ^ wordBits) : WInt.top.mem v := by
  refine ⟨v, by simp [WInt.top, hv], ?_⟩
  simp only [WInt.top, Nat.zero_add, Nat.mod_eq_of_lt hv]

theorem WInt.le_refl (t : WInt) : t.le t := fun _ h => h

theorem WInt.le_trans {a b c : WInt} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  fun v hv => h2 v (h1 v hv)

theorem WInt.leB_sound {a b : WInt} (h : a.leB b = true) : a.le b := by
  intro v hv
  rcases hv with ⟨i, hi, rfl⟩
  simp only [WInt.leB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with htop | ⟨hbase, hsz⟩
  · refine ⟨(a.base + i) % 2 ^ wordBits, by omega, ?_⟩
    have h1 : (b.base + (a.base + i) % 2 ^ wordBits) % 2 ^ wordBits =
        (b.base % 2 ^ wordBits + ((a.base + i) % 2 ^ wordBits) % 2 ^ wordBits) % 2 ^ wordBits :=
      Nat.add_mod b.base ((a.base + i) % 2 ^ wordBits) (2 ^ wordBits)
    rw [h1, htop.2, Nat.zero_add]
    simp only [Nat.mod_mod]
  · refine ⟨i, by omega, ?_⟩
    rw [Nat.add_mod b.base i (2 ^ wordBits), ← hbase]
    exact Nat.add_mod a.base i (2 ^ wordBits)

theorem WInt.join_sound {a b : WInt} {v : Nat} (h : a.mem v ∨ b.mem v) :
    (WInt.join a b).mem v := by
  unfold WInt.join
  split
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    cases h with
    | inl ha => exact ha
    | inr hb =>
      rcases hb with ⟨j, hj, rfl⟩
      refine ⟨b.base + j - a.base, by omega, ?_⟩
      have heq : a.base + (b.base + j - a.base) = b.base + j := by omega
      rw [heq]
  · split
    · rename_i h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      cases h with
      | inl ha =>
        rcases ha with ⟨i, hi, rfl⟩
        refine ⟨a.base + i - b.base, by omega, ?_⟩
        have heq : b.base + (a.base + i - b.base) = a.base + i := by omega
        rw [heq]
      | inr hb => exact hb
    · cases h with
      | inl ha =>
        rcases ha with ⟨i, _, rfl⟩
        exact WInt.mem_top (Nat.mod_lt _ (Nat.two_pow_pos _))
      | inr hb =>
        rcases hb with ⟨i, _, rfl⟩
        exact WInt.mem_top (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem WInt.widen_sound {a b : WInt} {v : Nat} (h : a.mem v ∨ b.mem v) :
    (WInt.widen a b).mem v := WInt.join_sound h

theorem wintAdd_sound {a b : WInt} {v w : Nat} (ha : a.mem v) (hb : b.mem w) :
    (wintAdd a b).mem (wadd v w) := by
  simp only [wintAdd, WInt.mem]
  rcases ha with ⟨i, hi, rfl⟩
  rcases hb with ⟨j, hj, rfl⟩
  refine ⟨i + j, by omega, ?_⟩
  have hl : wadd ((a.base + i) % 2 ^ wordBits) ((b.base + j) % 2 ^ wordBits) =
      ((a.base + i) + (b.base + j)) % 2 ^ wordBits := by
    unfold wadd
    rw [mod_add_left, mod_add_right]
  have hr : ((a.base + b.base) % 2 ^ wordBits + (i + j)) % 2 ^ wordBits =
      ((a.base + b.base) + (i + j)) % 2 ^ wordBits := mod_add_left _ _ _
  rw [hl, hr]
  congr 1
  omega

theorem wintMulPow2_sound {a : WInt} {v : Nat} (k : Nat) (ha : a.mem v) :
    (wintMulPow2 a k).mem (wmul v (2 ^ k)) := by
  simp only [wintMulPow2, WInt.mem]
  rcases ha with ⟨i, hi, rfl⟩
  refine ⟨i * 2 ^ k, ?_, ?_⟩
  · simp only [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos k)
  · unfold wmul
    rw [mod_mul_left, mod_add_left]
    congr 1
    rw [Nat.shiftLeft_eq]
    exact Nat.add_mul a.base i (2 ^ k)

theorem wintNeg_sound {a : WInt} {v : Nat} (ha : a.mem v)
    (hnw : a.base + a.size ≤ 2 ^ wordBits) : (wintNeg a).mem (wneg v) := by
  simp only [wintNeg, WInt.mem]
  rcases ha with ⟨j, hj, rfl⟩
  refine ⟨a.size - 1 - j, by omega, ?_⟩
  have hv : (a.base + j) % 2 ^ wordBits = a.base + j := Nat.mod_eq_of_lt (by omega)
  have hy1 : a.base + (a.size - 1) < 2 ^ wordBits := by omega
  have hy2 : a.base + j < 2 ^ wordBits := by omega
  unfold wneg
  simp only [hv]
  by_cases h0 : a.base + (a.size - 1) = 0
  · have hd0 : a.size - 1 - j = 0 := by omega
    have hy0 : a.base + j = 0 := by omega
    rw [hd0, hy0, h0]
    simp
  · have h1 := sub_mod_add (Nat.two_pow_pos wordBits) hy1
    simp only [h0, ↓reduceIte] at h1
    have hkey : (2 ^ wordBits - (a.base + (a.size - 1))) % 2 ^ wordBits + (a.size - 1 - j) =
        2 ^ wordBits - (a.base + j) := by omega
    rw [hkey]

theorem wintSub_sound {a b : WInt} {v w : Nat} (ha : a.mem v) (hb : b.mem w)
    (hnw : b.base + b.size ≤ 2 ^ wordBits) : (wintSub a b).mem (wsub v w) :=
  wintAdd_sound ha (wintNeg_sound hb hnw)

/-! ## `StridedCong`: alignment congruences -/

theorem StridedCong.mem_ofNat {v : Nat} (hv : v < 2 ^ wordBits) : (StridedCong.ofNat v).mem v := by
  unfold StridedCong.mem StridedCong.ofNat
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv]

theorem StridedCong.le_refl (t : StridedCong) : t.le t := fun _ h => h

theorem StridedCong.le_trans {a b c : StridedCong} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  fun v hv => h2 v (h1 v hv)

theorem StridedCong.leB_sound {a b : StridedCong} (h : a.leB b = true) : a.le b := by
  intro v hv
  simp only [StridedCong.leB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hls, hbase⟩ := h
  unfold StridedCong.mem at hv ⊢
  have hdvd : 2 ^ b.logStride ∣ 2 ^ a.logStride := Nat.pow_dvd_pow 2 hls
  have hv' : v % 2 ^ b.logStride = a.base % 2 ^ b.logStride := by
    rw [← Nat.mod_mod_of_dvd v hdvd, hv, Nat.mod_mod_of_dvd a.base hdvd]
  rw [hv', hbase]

theorem StridedCong.join_sound {a b : StridedCong} {v w : Nat} (ha : a.mem v) (hb : b.mem w) :
    (StridedCong.join a b).mem (v + w) := by
  unfold StridedCong.mem at ha hb ⊢
  simp only [StridedCong.join]
  have hda : 2 ^ min a.logStride b.logStride ∣ 2 ^ a.logStride :=
    Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)
  have hdb : 2 ^ min a.logStride b.logStride ∣ 2 ^ b.logStride :=
    Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
  have hv : v % 2 ^ min a.logStride b.logStride =
      a.base % 2 ^ min a.logStride b.logStride := by
    rw [← Nat.mod_mod_of_dvd v hda, ha, Nat.mod_mod_of_dvd a.base hda]
  have hw : w % 2 ^ min a.logStride b.logStride =
      b.base % 2 ^ min a.logStride b.logStride := by
    rw [← Nat.mod_mod_of_dvd w hdb, hb, Nat.mod_mod_of_dvd b.base hdb]
  rw [Nat.add_mod, hv, hw, Nat.mod_mod, mod_add_left, mod_add_right]

theorem StridedCong.add_sound {a b : StridedCong} {v w : Nat} (ha : a.mem v) (hb : b.mem w) :
    (StridedCong.add a b).mem (v + w) := StridedCong.join_sound ha hb

/-! ## `Init`: initializedness -/

theorem Init.le_refl (t : Init) : t.le t := fun _ h => h

theorem Init.le_trans {a b c : Init} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  fun f hf => h2 f (h1 f hf)

theorem Init.leB_sound {a b : Init} (h : a.leB b = true) : a.le b := by
  cases a <;> cases b <;> simp [Init.leB] at h
  all_goals intro f hf <;> simp [Init.mem] at hf ⊢
  all_goals exact hf

theorem Init.join_sound {a b : Init} {f : Bool} (h : a.mem f ∨ b.mem f) :
    (Init.join a b).mem f := by
  cases a <;> cases b <;> simp [Init.join, Init.mem] at h ⊢
  all_goals exact h

/-! ## Mutual reductions (`tnum` ↔ `strided` ↔ `interval`) -/

/-- A `Tnum` with a known low prefix refines the alignment congruence of that prefix. -/
theorem strideOfTnum_sound {t : Tnum} {v : Nat} {ls : Nat} (hls : ls ≤ wordBits)
    (hm : (t.mask &&& (2 ^ ls - 1)) = 0) (ht : t.mem v) :
    (Abst.strideOfTnum t ls).mem v := by
  have hclear : ∀ i, i < ls → t.mask.testBit i = false := fun i hi => by
    have h := congrArg (fun x => x.testBit i) hm
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
      Bool.and_true] at h
    exact h
  simp only [StridedCong.mem, Abst.strideOfTnum]
  rw [Nat.min_eq_left hls]
  have h := mem_low_mod ht hls hclear
  rw [Nat.mod_mod]
  exact h

/-- A stride congruence refines the `Tnum` of its known low bits. -/
theorem tnumOfStride_sound {s : StridedCong} {v : Nat} (hs : s.mem v) :
    (Abst.tnumOfStride s).mem v := by
  unfold Tnum.mem
  simp only [Abst.tnumOfStride]
  intro i hi hm
  have hls : min s.logStride wordBits ≤ wordBits := Nat.min_le_right _ _
  have hik : i < min s.logStride wordBits := highMask_testBit hls hi hm
  have hik' : i < s.logStride := Nat.lt_of_lt_of_le hik (Nat.min_le_left _ _)
  unfold StridedCong.mem at hs
  have hbit : v.testBit i = s.base.testBit i := by
    have h := congrArg (fun x => x.testBit i) hs
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hik'] at h
    rw [Bool.true_and, Bool.true_and] at h
    exact h
  rw [Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and]
  exact hbit

/-- A fully known `Tnum` is a singleton wrapped interval. -/
theorem wintOfTnum_sound {t : Tnum} {v : Nat} (hm : t.mask = 0) (ht : t.mem v)
    (hv : v < 2 ^ wordBits) : (WInt.ofNat t.value).mem v := by
  have hclear : ∀ i, i < wordBits → t.mask.testBit i = false := by
    intro i _; simp [hm]
  have h := mem_low_mod ht (Nat.le_refl _) hclear
  refine ⟨0, by simp [WInt.ofNat], ?_⟩
  simp only [WInt.ofNat, Nat.add_zero, Nat.mod_mod]
  rw [Nat.mod_eq_of_lt hv] at h
  exact h

/-- The mutual reductions preserve every concretization. -/
theorem Abst.reduce_sound {a : Abst} {v : Nat} {f : Bool} (h : a.mem v f) :
    (a.reduce).mem v f := by
  obtain ⟨hv, ht, hw, hs, hf⟩ := h
  refine ⟨hv, ?_, ?_, ?_, hf⟩
  · exact Tnum.meet_sound ht (tnumOfStride_sound hs)
  · show (if a.tnum.mask == 0 then WInt.ofNat a.tnum.value else a.wint).mem v
    by_cases hm : a.tnum.mask = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte]
      exact wintOfTnum_sound hm ht hv
    · simp only [beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte]
      exact hw
  · show (if (a.tnum.mask &&& (2 ^ min a.stride.logStride wordBits - 1)) == 0
        then Abst.strideOfTnum a.tnum (min a.stride.logStride wordBits) else a.stride).mem v
    by_cases hc : (a.tnum.mask &&& (2 ^ min a.stride.logStride wordBits - 1)) = 0
    · simp only [hc, beq_self_eq_true, ↓reduceIte]
      exact strideOfTnum_sound (Nat.min_le_right _ _) hc ht
    · simp only [beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ↓reduceIte]
      exact hs

theorem Abst.leB_sound {a b : Abst} (h : a.leB b = true) : a.le b := by
  intro v f hv
  obtain ⟨hvw, ht, hw, hs, hf⟩ := hv
  simp only [Abst.leB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨hvw, Tnum.leB_sound h1 v ht, WInt.leB_sound h2 v hw, StridedCong.leB_sound h3 v hs,
    Init.leB_sound h4 f hf⟩

theorem Abst.le_refl (a : Abst) : a.le a := fun _ _ h => h

theorem Abst.le_trans {a b c : Abst} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  fun v f hv => h2 v f (h1 v f hv)

end LeanNative.Proofs.Passes
