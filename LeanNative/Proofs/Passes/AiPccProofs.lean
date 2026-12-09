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

end LeanNative.Proofs.Passes
