import LeanNative.Transform.WordPeephole
import LeanNative.Proofs.Passes.WordClamp
import LeanNative.Proofs.Passes.ValNorm

/-!
# WordPeephole rule soundness, part 1

Meaning of the pass's word facts (`FactHolds`, `FactsSound`), soundness of the fact lookups,
the step predicate `StepSound`, and per-rule value soundness for `add`, `sub`, `mul`, `udiv`
and `urem`: under sound facts and a normalized environment, the rewritten step computes exactly
the value of the original primitive.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordClamp
open LeanNative.Proofs.Passes.ValNorm

/-! ## Facts tracked by the pass, and their meaning -/

/-- Runtime meaning of a `WordFact` recorded for variable `x`. -/
def FactHolds (env : VarEnv) (x : VarId) : WordFact → Prop
  | .constWord s bv => env.lookup? x = some (.word s bv)
  | .xorPair s a b => ∃ va vb, env.lookup? a = some (.word s va) ∧
      env.lookup? b = some (.word s vb) ∧ env.lookup? x = some (.word s (s.clamp (va ^^^ vb)))
  | .bitNot s a => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (~~~va)))
  | .arithNeg s a => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (-va)))
  | .addConst s a c => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (va + c)))
  | .andMask s a m => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (va &&& m)))

/-- Every fact of the pass environment holds in the runtime environment. -/
def FactsSound (wenv : WordEnv) (env : VarEnv) : Prop := ∀ p ∈ wenv, FactHolds env p.1 p.2

theorem sty_beq {s t : ScalarTy} (h : (s == t) = true) : s = t := by
  revert h; cases s <;> cases t <;> decide

@[simp] theorem sty_beq_self (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

theorem find_key {wenv : WordEnv} {x : VarId} {p : VarId × WordFact}
    (h : wenv.find? (·.1 == x) = some p) : p.1 = x ∧ p ∈ wenv :=
  ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

theorem lookupFact_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {f : WordFact}
    (hF : FactsSound wenv env) (h : lookupFact? wenv x = some f) : FactHolds env x f := by
  unfold lookupFact? at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hk, hm⟩ := find_key hp
  have := hF p hm
  rwa [hk] at this

/-- A constant read by `lookupConst?` is the clamped runtime word. -/
theorem lookupConst_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {s : ScalarTy}
    {c y : BitVec 64} (hF : FactsSound wenv env) (hx : env.lookup? x = some (.word s y))
    (h : lookupConst? wenv x s = some c) : c = s.clamp y := by
  unfold lookupConst? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨hk, hm⟩ := find_key hp
  have hf := hF p hm
  rw [hk] at hf
  revert h hf
  rcases p with ⟨_, f⟩
  cases f with
  | constWord s' bv =>
    intro h hf
    simp only at h
    split at h
    · rename_i hs
      cases h
      simp only [FactHolds] at hf
      rw [hx] at hf
      cases hf
      rfl
    · cases h
  | xorPair => intro h; cases h
  | bitNot => intro h; cases h
  | arithNeg | addConst | andMask => intro h; cases h

theorem lookupAnyConst_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {s : ScalarTy}
    {c : BitVec 64} (hF : FactsSound wenv env) (h : lookupAnyConst? wenv x = some (s, c)) :
    ∃ bv, env.lookup? x = some (.word s bv) ∧ c = s.clamp bv := by
  unfold lookupAnyConst? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨hk, hm⟩ := find_key hp
  have hf := hF p hm
  rw [hk] at hf
  revert h hf
  rcases p with ⟨_, f⟩
  cases f with
  | constWord s' bv =>
    intro h hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨bv, hf, rfl⟩
  | xorPair => intro h; cases h
  | bitNot => intro h; cases h
  | arithNeg | addConst | andMask => intro h; cases h

/-! ## What a rewritten step must compute -/

/-- The rewritten step computes `v` in `env`/`h`: a literal denoting `v`, an operation over
    `env` evaluating to `v`, or an operation reading a source and a fresh
    temporary bound to the literal. -/
def StepSound (env : VarEnv) (h : Heap) : RewrittenStep → Val → Prop
  | .lit l, v => evalLit l = v
  | .op op args, v => ∃ vs, args.mapM env.lookup? = some vs ∧ evalPrimOp op vs h = some v
  | .litThenOp l op a, v => ∃ va, env.lookup? a = some va ∧ evalPrimOp op [va, evalLit l] h = some v
  | .litThenFactOp s bv op a, v =>
    ∃ va, env.lookup? a = some va ∧ evalPrimOp op [va, evalLit (.word s bv)] h = some v

theorem mapM2 {env : VarEnv} {a b : VarId} {vs : List Val}
    (h : [a, b].mapM env.lookup? = some vs) :
    ∃ va vb, env.lookup? a = some va ∧ env.lookup? b = some vb ∧ vs = [va, vb] := by
  obtain ⟨va, r, ha, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
  obtain ⟨vb, r', hb, hr', rfl⟩ := AiPccJoinProofs.mapM_cons_some hr
  simp at hr'; subst hr'
  exact ⟨va, vb, ha, hb, rfl⟩

theorem step_copy {env : VarEnv} {h : Heap} {a : VarId} {s : ScalarTy} {x : BitVec 64} {v : Val}
    (ha : env.lookup? a = some (.word s x)) (hv : Val.word s x = v) :
    StepSound env h (.op .copy [a]) v :=
  ⟨[.word s x], by simp [ha], by simp [evalPrimOp, valWellFormed, hv]⟩

theorem step_lit {env : VarEnv} {h : Heap} {s : ScalarTy} {c : BitVec 64} {v : Val}
    (hv : Val.word s (s.clamp c) = v) : StepSound env h (.lit (.word s c)) v := hv

/-- Inversion: a successful two-operand word primitive of width `s` read two `s`-words. -/
theorem inv_word2 {op : PrimOp} {s : ScalarTy} {va vb v : Val} {h : Heap}
    (hop : op = .add s ∨ op = .sub s ∨ op = .mul s ∨ op = .udiv s ∨ op = .urem s ∨
      op = .band s ∨ op = .bor s ∨ op = .bxor s ∨ op = .shl s ∨ op = .lshr s)
    (hOp : evalPrimOp op [va, vb] h = some v) :
    ∃ x y, va = .word s x ∧ vb = .word s y := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases va <;> cases vb <;> simp [evalPrimOp] at hOp <;>
  exact ⟨_, _, by rw [sty_beq hOp.1.1], by rw [sty_beq hOp.1.2]⟩

theorem inv_word1 {op : PrimOp} {s : ScalarTy} {va v : Val} {h : Heap}
    (hop : op = .not s ∨ op = .neg s) (hOp : evalPrimOp op [va] h = some v) :
    ∃ x, va = .word s x := by
  rcases hop with rfl | rfl <;> cases va <;> simp [evalPrimOp] at hOp <;>
  exact ⟨_, by rw [sty_beq hOp.1]⟩

theorem step_same {env : VarEnv} {h : Heap} {op : PrimOp} {args : List VarId} {vs : List Val}
    {v : Val} (hA : args.mapM env.lookup? = some vs) (hOp : evalPrimOp op vs h = some v) :
    StepSound env h (.op op args) v := ⟨vs, hA, hOp⟩

private theorem clamp_add_assoc (s : ScalarTy) (x c y : BitVec 64) :
    s.clamp (s.clamp (x + c) + y) = s.clamp (x + s.clamp (c + y)) := by
  calc
    _ = s.clamp ((x + c) + y) := by rw [← clamp_add, clamp_idem, clamp_add]
    _ = _ := by
      rw [BitVec.add_assoc, ← clamp_add s x (s.clamp (c + y)), clamp_idem, clamp_add]

theorem add_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.add s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.add s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i hz; simp at hz
      refine step_copy ha ?_
      rw [← clamp_add, hz, BitVec.add_zero, clamp_idem, nx]
    · split
      · rename_i t src c hf
        split
        · rename_i ht
          obtain rfl := sty_beq ht
          obtain ⟨u, hu, hx⟩ := lookupFact_sound hF hf
          have hx' : x = s.clamp (u + c) := by simpa [ha] using hx
          exact ⟨_, hu, by simp [evalPrimOp, evalLit, hx', ny, clamp_idem, clamp_add_assoc]⟩
        · exact step_same hA (by simp [evalPrimOp])
      · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca]
    split
    · rename_i hz; simp at hz
      refine step_copy hb ?_
      rw [← clamp_add, hz, BitVec.zero_add, clamp_idem, ny]
    · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    exact step_lit (by rw [clamp_idem, clamp_add])

theorem one_shl_ne_zero {k : Nat} (hk : k < 64) : (1#64 <<< BitVec.ofNat 64 k) ≠ 0#64 := by
  intro h
  have := one_shl_toNat hk
  rw [h] at this
  simp at this
  exact absurd this (Nat.ne_of_gt (Nat.two_pow_pos k)).symm

theorem sameVar {env : VarEnv} {a : VarId} {s : ScalarTy} {x y : BitVec 64}
    (ha : env.lookup? a = some (.word s x)) (hb : env.lookup? a = some (.word s y)) : y = x := by
  rw [ha] at hb; cases hb; rfl

theorem sub_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.sub s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.sub s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_lit (by simp [BitVec.sub_self, ScalarTy.clamp])
  · rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
      dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF hb hcb]
      split
      · rename_i hz; simp at hz
        refine step_copy ha ?_
        rw [← clamp_sub, hz, BitVec.sub_zero, clamp_idem, nx]
      · split
        · rename_i t src c hf
          split
          · rename_i ht
            simp only [Bool.and_eq_true] at ht
            obtain ⟨ht, hc⟩ := ht
            obtain rfl := sty_beq ht
            have hc' : c = y := by simpa [ny] using hc
            obtain ⟨u, hu, hx⟩ := lookupFact_sound hF hf
            have hx' : x = s.clamp (u + c) := by simpa [ha] using hx
            refine step_copy hu ?_
            rw [hx', ← hc', ← clamp_sub, clamp_idem, clamp_sub, BitVec.add_sub_cancel,
              lookup_norm hN hu]
          · exact step_same hA (by simp [evalPrimOp])
        · exact step_same hA (by simp [evalPrimOp])
    · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
      exact step_lit (by rw [clamp_idem, clamp_sub])

theorem mul_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.mul s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.mul s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i hz; simp at hz
      exact step_lit (by rw [← clamp_mul, hz, BitVec.mul_zero])
    · split
      · rename_i _ h1; simp at h1
        refine step_copy ha ?_
        rw [← clamp_mul, h1, BitVec.mul_one, clamp_idem, nx]
      · split
        · rename_i _ _ k hk
          obtain ⟨_, hkb, hc⟩ := exactPow2Shift_spec hk
          rw [clamp_idem] at hc
          exact ⟨_, ha, by simp [evalPrimOp, evalLit, clamp_mul_pow2 hkb hc]⟩
        · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca]
    split
    · rename_i hz; simp at hz
      exact step_lit (by rw [← clamp_mul, hz, BitVec.zero_mul])
    · split
      · rename_i _ h1; simp at h1
        refine step_copy hb ?_
        rw [← clamp_mul, h1, BitVec.one_mul, clamp_idem, ny]
      · split
        · rename_i _ _ k hk
          obtain ⟨_, hkb, hc⟩ := exactPow2Shift_spec hk
          rw [clamp_idem] at hc
          exact ⟨_, hb, by simp [evalPrimOp, evalLit, BitVec.mul_comm x y, clamp_mul_pow2 hkb hc]⟩
        · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    exact step_lit (by rw [clamp_idem, clamp_mul])

theorem clamp_ite (s : ScalarTy) (c : Prop) [Decidable c] (u w : BitVec 64) :
    s.clamp (if c then s.clamp u else s.clamp w) = if c then s.clamp u else s.clamp w := by
  split <;> exact clamp_idem _ _

theorem clamp_zero (s : ScalarTy) : s.clamp 0#64 = 0#64 := by simp [ScalarTy.clamp]

theorem udiv_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.udiv s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.udiv s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i h1; simp at h1
      refine step_copy ha ?_
      simp [h1, BitVec.udiv_one, nx]
    · split
      · rename_i _ k hk
        obtain ⟨_, hkb, hc⟩ := exactPow2Shift_spec hk
        rw [clamp_idem] at hc
        refine ⟨_, ha, ?_⟩
        rw [clamp_udiv_pow2 hkb hc]
        have hne : s.clamp y ≠ 0#64 := hc ▸ one_shl_ne_zero (pow_lt_64 hkb)
        simp [evalPrimOp, evalLit, hne]
      · exact step_same hA (by simp [evalPrimOp])
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    refine step_lit ?_
    split <;> simp_all [clamp_zero, clamp_idem]

theorem urem_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.urem s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.urem s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  simp only [rewriteOp]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i h1; simp at h1
      exact step_lit (by simp [h1, BitVec.umod_one, clamp_zero])
    · split
      · rename_i _ k hk
        obtain ⟨_, hkb, hc⟩ := exactPow2Shift_spec hk
        rw [clamp_idem] at hc
        refine ⟨_, ha, ?_⟩
        rw [clamp_urem_pow2 hkb hc]
        have hne : s.clamp y ≠ 0#64 := hc ▸ one_shl_ne_zero (pow_lt_64 hkb)
        simp [evalPrimOp, evalLit, hne]
      · exact step_same hA (by simp [evalPrimOp])
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    refine step_lit ?_
    split <;> simp_all [clamp_idem]

end LeanNative.Proofs.Passes.WordPeepholeRules
