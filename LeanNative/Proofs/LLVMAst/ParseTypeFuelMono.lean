import LeanNative.Backend.LLVMAst.PP

/-!
# Fuel monotonicity for `PP.parseType`

A successful parse at fuel `f` is also the result at every larger fuel. This lets
`Parse.parseTypeFull` try a small constant fuel first (O(1) set-up) instead of
recomputing `cs.length` for every type occurrence, without changing its results.
-/

namespace LeanNative.Backend.LLVMAst

theorem parseType_fuel_mono :
    ∀ f, (∀ cs r g, PP.parseType f cs = some r → f ≤ g → PP.parseType g cs = some r) ∧
      (∀ cs r g, PP.parseFieldsTail f cs = some r → f ≤ g → PP.parseFieldsTail g cs = some r) := by
  intro f
  induction f with
  | zero =>
    refine ⟨fun cs r g h _ => ?_, fun cs r g h _ => ?_⟩
    · simp [PP.parseType] at h
    · simp [PP.parseFieldsTail] at h
  | succ f ih =>
    obtain ⟨ihT, ihF⟩ := ih
    refine ⟨fun cs r g h hg => ?_, fun cs r g h hg => ?_⟩
    · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      have hfg : f ≤ g := by omega
      unfold PP.parseType at h ⊢
      split at h <;> (try simp_all)
      all_goals (repeat' (split at h)) <;> (try subst_vars) <;>
        (repeat (first | (rw [ihT _ _ _ _ (by assumption) hg]; try dsimp only) | (rw [ihF _ _ _ _ (by assumption) hg]; try dsimp only))) <;>
        simp_all
    · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      have hfg : f ≤ g := by omega
      unfold PP.parseFieldsTail at h ⊢
      split at h <;> (try simp_all)
      all_goals (repeat' (split at h)) <;> (try subst_vars) <;>
        (repeat (first | (rw [ihT _ _ _ _ (by assumption) hg]; try dsimp only) | (rw [ihF _ _ _ _ (by assumption) hg]; try dsimp only))) <;>
        simp_all

end LeanNative.Backend.LLVMAst
