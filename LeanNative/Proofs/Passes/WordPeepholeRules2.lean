import LeanNative.Proofs.Passes.WordPeepholeRules

/-!
# WordPeephole rule soundness, part 2

Bitwise, shift, unary and `select` rules of `rewriteOp`, plus the umbrella theorem
`rewriteOp_sound`: under sound facts and a normalized environment, every rewritten step
computes exactly the value the original primitive computed.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordClamp
open LeanNative.Proofs.Passes.ValNorm

theorem clamp_or_mask (s : ScalarTy) (x : BitVec 64) : s.clamp x ||| s.mask64 = s.mask64 := by
  simp only [ScalarTy.clamp]; ext i hi; simp

theorem clamp_mask (s : ScalarTy) : s.clamp s.mask64 = s.mask64 := BitVec.and_self

theorem mapM1 {env : VarEnv} {a : VarId} {vs : List Val} (h : [a].mapM env.lookup? = some vs) :
    ∃ va, env.lookup? a = some va ∧ vs = [va] := by
  obtain ⟨va, r, ha, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
  simp at hr; subst hr
  exact ⟨va, ha, rfl⟩

theorem band_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.band s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.band s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_copy ha (by rw [BitVec.and_self, nx])
  · rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
      dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF hb hcb]
      split
      · rename_i hz; simp at hz
        exact step_lit (by rw [clamp_and, hz, BitVec.and_zero, clamp_zero])
      · split
        · rename_i _ hm; simp at hm
          exact step_copy ha (by rw [clamp_and, hm, nx]; exact congrArg _ nx.symm)
        · split
          · rename_i t src m hf
            split
            · rename_i ht
              obtain rfl := sty_beq ht
              obtain ⟨u, hu, hx⟩ := lookupFact_sound hF hf
              have hx' : x = s.clamp (u &&& m) := by simpa [ha] using hx
              exact ⟨_, hu, by simp [evalPrimOp, evalLit, hx', clamp_and, clamp_idem, BitVec.and_assoc]⟩
            · exact step_same hA (by simp [evalPrimOp])
          · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca]
      split
      · rename_i hz; simp at hz
        exact step_lit (by rw [clamp_and, hz, BitVec.zero_and, clamp_zero])
      · split
        · rename_i _ hm; simp at hm
          exact step_copy hb (by rw [clamp_and, hm, ny, BitVec.and_comm]; exact congrArg _ ny.symm)
        · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
      exact step_lit (by rw [← clamp_and]; rw [clamp_idem, clamp_idem])

theorem bor_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bor s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.bor s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_copy ha (by rw [BitVec.or_self, nx])
  · rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
      dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF hb hcb]
      split
      · rename_i hz; simp at hz
        exact step_copy ha (by rw [clamp_or, hz, BitVec.or_zero, nx])
      · split
        · rename_i _ hm; simp at hm
          exact step_lit (by rw [clamp_or, hm, clamp_or_mask, clamp_mask])
        · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca]
      split
      · rename_i hz; simp at hz
        exact step_copy hb (by rw [clamp_or, hz, BitVec.zero_or, ny])
      · split
        · rename_i _ hm; simp at hm
          exact step_lit (by rw [clamp_or, hm, BitVec.or_comm, clamp_or_mask, clamp_mask])
        · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
      exact step_lit (by rw [← clamp_or]; rw [clamp_idem, clamp_idem])

theorem bxor_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.bxor s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.bxor s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_lit (by rw [BitVec.xor_self])
  · rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
      dsimp only
    · rcases hf : lookupFact? wenv a with _ | f
      · exact step_same hA (by simp [evalPrimOp])
      · have hfs := lookupFact_sound hF hf
        cases f with
        | xorPair s' x0 y0 =>
          obtain ⟨vx, vy, hx0, hy0, ha'⟩ := hfs
          dsimp only
          split
          · rename_i hc; simp only [Bool.and_eq_true] at hc
            obtain ⟨hs, hy⟩ := hc
            cases sty_beq hs; simp at hy; subst hy
            obtain rfl := sameVar hb hy0
            obtain rfl := sameVar ha' ha
            exact step_copy hx0 (by rw [clamp_xor_cancel_right, lookup_norm hN hx0])
          · split
            · rename_i _ hc; simp only [Bool.and_eq_true] at hc
              obtain ⟨hs, hx⟩ := hc
              cases sty_beq hs; simp at hx; subst hx
              obtain rfl := sameVar hb hx0
              obtain rfl := sameVar ha' ha
              exact step_copy hy0 (by rw [clamp_xor_cancel_left, lookup_norm hN hy0])
            · exact step_same hA (by simp [evalPrimOp])
        | constWord => exact step_same hA (by simp [evalPrimOp])
        | bitNot => exact step_same hA (by simp [evalPrimOp])
        | arithNeg | addConst | andMask => exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF hb hcb]
      split
      · rename_i hz; simp at hz
        exact step_copy ha (by rw [← clamp_xor, hz, BitVec.xor_zero, clamp_idem, nx])
      · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca]
      split
      · rename_i hz; simp at hz
        exact step_copy hb (by rw [← clamp_xor, hz, BitVec.zero_xor, clamp_idem, ny])
      · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
      exact step_lit (by rw [clamp_idem, clamp_xor])

theorem shl_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.shl s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.shl s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i hz; simp only [beq_iff_eq] at hz; rw [shiftMask_and_mask] at hz
      have hz' : (y.toNat &&& s.shiftMask64.toNat) = 0 := by rw [← BitVec.toNat_and, hz]; rfl
      exact step_copy ha (by simp [hz', nx])
    · exact step_same hA (by simp [evalPrimOp])
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    exact step_lit (by rw [clamp_idem, shiftMask_and_mask, ← BitVec.toNat_and]; rfl)

theorem lshr_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.lshr s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.lshr s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i hz; simp only [beq_iff_eq] at hz; rw [shiftMask_and_mask] at hz
      have hz' : (y.toNat &&& s.shiftMask64.toNat) = 0 := by rw [← BitVec.toNat_and, hz]; rfl
      exact step_copy ha (by simp [hz', nx])
    · exact step_same hA (by simp [evalPrimOp])
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    exact step_lit (by rw [clamp_idem, shiftMask_and_mask, ← BitVec.toNat_and]; rfl)

theorem not_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a].mapM env.lookup? = some vs) (hOp : evalPrimOp (.not s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.not s) [a]) v := by
  obtain ⟨va, ha, rfl⟩ := mapM1 hA
  obtain ⟨x, rfl⟩ := inv_word1 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> dsimp only
  · rcases hf : lookupFact? wenv a with _ | f
    · exact step_same hA (by simp [evalPrimOp])
    · have hfs := lookupFact_sound hF hf
      cases f with
      | bitNot s' x0 =>
        obtain ⟨v0, h0, ha'⟩ := hfs
        dsimp only
        split
        · rename_i hs; cases sty_beq hs
          obtain rfl := sameVar ha' ha
          exact step_copy h0 (by rw [clamp_not_not, lookup_norm hN h0])
        · exact step_same hA (by simp [evalPrimOp])
      | _ => exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca]
    exact step_lit (by rw [clamp_idem, clamp_not])

theorem neg_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a].mapM env.lookup? = some vs) (hOp : evalPrimOp (.neg s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.neg s) [a]) v := by
  obtain ⟨va, ha, rfl⟩ := mapM1 hA
  obtain ⟨x, rfl⟩ := inv_word1 (s := s) (by simp) hOp
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> dsimp only
  · rcases hf : lookupFact? wenv a with _ | f
    · exact step_same hA (by simp [evalPrimOp])
    · have hfs := lookupFact_sound hF hf
      cases f with
      | arithNeg s' x0 =>
        obtain ⟨v0, h0, ha'⟩ := hfs
        dsimp only
        split
        · rename_i hs; cases sty_beq hs
          obtain rfl := sameVar ha' ha
          exact step_copy h0 (by rw [clamp_neg_neg, lookup_norm hN h0])
        · exact step_same hA (by simp [evalPrimOp])
      | _ => exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca]
    exact step_lit (by rw [clamp_idem, clamp_neg])

theorem select_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {c t e : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [c, t, e].mapM env.lookup? = some vs) (hOp : evalPrimOp (.select s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.select s) [c, t, e]) v := by
  obtain ⟨vc, r, hc, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some hA
  obtain ⟨vt, ve, ht, he, rfl⟩ := mapM2 hr
  cases vc <;> cases vt <;> cases ve <;> simp [evalPrimOp] at hOp
  rename_i sc cc s1 tv s2 ev
  obtain ⟨⟨hs1, hs2⟩, rfl⟩ := hOp
  cases sty_beq hs1; cases sty_beq hs2
  have nt : s.clamp tv = tv := lookup_norm hN ht
  have ne : s.clamp ev = ev := lookup_norm hN he
  simp only [rewriteOp]
  split
  · rename_i hte; simp at hte; subst hte
    obtain rfl := sameVar ht he
    exact step_copy ht (by simp [nt])
  · rcases hk : lookupAnyConst? wenv c with _ | ⟨s', cb⟩ <;> dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · obtain ⟨bv, hc', rfl⟩ := lookupAnyConst_sound hF hk
      rw [hc] at hc'; cases hc'
      split
      · rename_i hz; exact step_copy ht (by simp_all)
      · rename_i hz; exact step_copy he (by simp_all)

/-- Umbrella: every `rewriteOp` result computes the original primitive's value, provided the
    pass facts are sound and the environment holds only clamped words. -/
theorem rewriteOp_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {op : PrimOp}
    {args : List VarId} {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : args.mapM env.lookup? = some vs) (hOp : evalPrimOp op vs h = some v) :
    StepSound env h (rewriteOp wenv op args) v := by
  cases op <;> first
    | exact step_same hA hOp
    | skip
  all_goals
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    first
    | with_reducible exact add_sound hF hN hA hOp
    | with_reducible exact sub_sound hF hN hA hOp
    | with_reducible exact mul_sound hF hN hA hOp
    | with_reducible exact udiv_sound hF hN hA hOp
    | with_reducible exact urem_sound hF hN hA hOp
    | with_reducible exact band_sound hF hN hA hOp
    | with_reducible exact bor_sound hF hN hA hOp
    | with_reducible exact bxor_sound hF hN hA hOp
    | with_reducible exact shl_sound hF hN hA hOp
    | with_reducible exact lshr_sound hF hN hA hOp
    | with_reducible exact not_sound hF hN hA hOp
    | with_reducible exact neg_sound hF hN hA hOp
    | with_reducible exact select_sound hF hN hA hOp
    | exact step_same hA hOp

end LeanNative.Proofs.Passes.WordPeepholeRules
