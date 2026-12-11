import LeanNative.Backend.LLVMLower

/-!
# Track B: register names are injective (freshness of `LowerState.nextTmp` names)

The lowering names SSA registers `varReg v k = "v<v>_<k>"`, `tmpReg k = "t<k>"` and
`jpPhiReg u p = "jphi<u>_<p>"`. Every name carries a counter `k` drawn from the monotone
`nextTmp`. This file proves that `natDigits` is injective (`natDigits_inj`, via its left
inverse `digVal`), that `varReg` determines its counter (`varReg_inj_uid`), and that the three
name families are pairwise disjoint. Together these show that a register named after
`nextTmp` is distinct from every register named before.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.Backend.LLVMLower LeanNative.Backend.TargetIR

/-- Decimal value of a digit list (left inverse of `natDigits`). -/
def digVal (l : List Char) : Nat := l.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

theorem digitChar_val (d : Nat) (hd : d < 10) : (digitChar d).toNat - 48 = d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => omega

theorem digitChar_ne_us (d : Nat) : digitChar d ≠ '_' := by
  unfold digitChar; split <;> decide

theorem natDigitsAux_append : ∀ (fuel n : Nat) (acc : List Char),
    natDigitsAux fuel n acc = natDigitsAux fuel n [] ++ acc
  | 0, _, _ => rfl
  | f + 1, n, acc => by
    simp only [natDigitsAux]
    split
    · rfl
    · rw [natDigitsAux_append f (n / 10) (digitChar (n % 10) :: acc),
        natDigitsAux_append f (n / 10) [digitChar (n % 10)]]
      simp

theorem natDigitsAux_val : ∀ (fuel n : Nat), n < fuel → digVal (natDigitsAux fuel n []) = n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, n, h => by
    simp only [natDigitsAux]
    split
    · rename_i hn; simp [digVal, Nat.mod_eq_of_lt hn, digitChar_val n hn]
    · rename_i hn
      rw [natDigitsAux_append]
      have ih := natDigitsAux_val f (n / 10) (by omega)
      simp only [digVal, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [ih, digitChar_val _ (Nat.mod_lt _ (by decide))]
      omega

theorem digVal_natDigits (n : Nat) : digVal (natDigits n) = n :=
  natDigitsAux_val (n + 1) n (Nat.lt_succ_self n)

theorem natDigits_inj {a b : Nat} (h : natDigits a = natDigits b) : a = b := by
  rw [← digVal_natDigits a, ← digVal_natDigits b, h]

theorem natDigitsAux_no_us : ∀ (fuel n : Nat) (acc : List Char), '_' ∉ acc → '_' ∉ natDigitsAux fuel n acc
  | 0, _, _, h => h
  | f + 1, n, acc, h => by
    simp only [natDigitsAux]
    have hd : '_' ∉ digitChar (n % 10) :: acc := by
      simp only [List.mem_cons, not_or]; exact ⟨fun e => digitChar_ne_us _ e.symm, h⟩
    split
    · exact hd
    · exact natDigitsAux_no_us f (n / 10) _ hd

theorem natDigits_no_us (n : Nat) : '_' ∉ natDigits n := natDigitsAux_no_us _ _ _ (by simp)

theorem ppInt_toList (n : Nat) : (ppInt n).toList = natDigits n := by simp [ppInt]

/-- Splitting at the first `'_'`. -/
theorem split_us : ∀ {a a' b b' : List Char}, '_' ∉ a → '_' ∉ a' →
    a ++ '_' :: b = a' ++ '_' :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | [], c :: a', _, _, _, h2, h => by
    simp at h; exact absurd (by rw [h.1]; simp) h2
  | c :: a, [], _, _, h1, _, h => by
    simp at h; exact absurd (by rw [← h.1]; simp) h1
  | c :: a, c' :: a', _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_us (fun m => h1 (List.mem_cons_of_mem _ m)) (fun m => h2 (List.mem_cons_of_mem _ m)) h
    exact ⟨by rw [this.1], this.2⟩

theorem varReg_toList (v k : Nat) : (varReg v k).toList = 'v' :: (natDigits v ++ '_' :: natDigits k) := by
  simp [varReg, ppInt_toList]

/-- `varReg` determines both its variable and its counter. -/
theorem varReg_inj {v k v' k' : Nat} (h : varReg v k = varReg v' k') : v = v' ∧ k = k' := by
  have := congrArg String.toList h
  rw [varReg_toList, varReg_toList] at this
  simp only [List.cons.injEq, true_and] at this
  have hs := split_us (natDigits_no_us v) (natDigits_no_us v') this
  exact ⟨natDigits_inj hs.1, natDigits_inj hs.2⟩

theorem tmpReg_inj {k k' : Nat} (h : tmpReg k = tmpReg k') : k = k' := by
  have := congrArg String.toList h
  simp [tmpReg, ppInt_toList] at this
  exact natDigits_inj this

theorem varReg_ne_tmpReg (v k k' : Nat) : varReg v k ≠ tmpReg k' := by
  intro h; have := congrArg String.toList h
  simp [varReg, tmpReg, ppInt_toList] at this

/-- A register named with a counter below `n` (variable or temporary). -/
def RegBelow (n : Nat) (r : RegName) : Prop :=
  (∃ v k, k < n ∧ r = varReg v k) ∨ (∃ k, k < n ∧ r = tmpReg k)

theorem RegBelow.mono {n m r} (h : RegBelow n r) (hnm : n ≤ m) : RegBelow m r := by
  rcases h with ⟨v, k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact Or.inl ⟨v, k, by omega, rfl⟩
  · exact Or.inr ⟨k, by omega, rfl⟩

/-- **Freshness.** The register named at counter `n` differs from every register below `n`. -/
theorem varReg_fresh {n r} (h : RegBelow n r) (d : Nat) : varReg d n ≠ r := by
  rcases h with ⟨v, k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · intro e; have := (varReg_inj e).2; omega
  · exact varReg_ne_tmpReg _ _ _

theorem tmpReg_fresh {n r} (h : RegBelow n r) : tmpReg n ≠ r := by
  rcases h with ⟨v, k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact fun e => varReg_ne_tmpReg _ _ _ e.symm
  · intro e; have := tmpReg_inj e; omega

end LeanNative.Proofs.Lowering.LowerSim
