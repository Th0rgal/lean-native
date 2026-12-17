import LeanNative.Transform.CongruenceDag

/-!
# Soundness of `CertifiedGate` and the Two-Polarity DAG Checker
(`LeanNative.Proofs.Passes.CongruenceDagProofs`)

Pure-kernel proofs, with no SAT or compiled-code evaluation:
1. `evalGate_sound`, `evalGate_rejects_oversized`, `withFallback_sound`: the gate never trusts the
   producer; a rejected candidate falls back to the input.
2. `checkDagStep_sound`, `checkDagTrace_sound`, `dagRewriteGate_sound`: an accepted trace relates
   the source and target roots at the requested polarity, given the `CtxFact`s.
3. A multi-step positive trace (masked `shl` freeze elision, `xor_self`, congruence, `add_zero`)
   certified through `withFallback`, and four refuted mutants (`symm` at `.refines`, `.refines`
   congruence through `freeze`, splitting one `freeze` into two without `nonPoison`, oversized
   witness).
4. `dischargeCtx_sound`: a structurally discharged `CtxFact` (`nonPoison` of a constant,
   `shiftLt` / `bitsLt` of a constant or `y & const`) holds in every environment, plus the guarded
   shift / low-mask rewrites with discharged facts and a refuted mask elision without `shiftLt`.
-/

namespace LeanNative.Proofs.Passes.CongruenceDagProofs

open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag

/-! ## `CertifiedGate` -/

theorem evalGate_rejects_oversized {α ω : Type} (g : CertifiedGate α ω) (input cand : α) (w : ω)
    (h : g.witnessSize w > g.maxWitnessSize) : g.evalGate input w cand = none := by
  simp [CertifiedGate.evalGate, h]

theorem evalGate_sound {α ω : Type} (g : CertifiedGate α ω) (input cand out : α) (w : ω)
    (h : g.evalGate input w cand = some out) :
    out = cand ∧ g.witnessSize w ≤ g.maxWitnessSize ∧ g.check input w cand = true := by
  unfold CertifiedGate.evalGate at h
  split at h <;> (try split at h) <;> simp_all [Nat.not_lt]

/-- If `R` is reflexive and every accepted check implies `R`, the gate output is always related. -/
theorem withFallback_sound {α ω : Type} (g : CertifiedGate α ω) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (hcheck : ∀ a w c, g.check a w c = true → R a c) (input cand : α) (w : ω) :
    R input (g.withFallback input w cand) := by
  unfold CertifiedGate.withFallback; cases h : g.evalGate input w cand with
  | none => exact hrefl input
  | some out => obtain ⟨rfl, -, hc⟩ := evalGate_sound g input cand out w h; exact hcheck _ _ _ hc

/-! ## Evaluation invariants -/

/-- Every DAG value is poison or a clamped word of the DAG's width. -/
def WordWf (w : IntWidth) : VeIRWord → Prop
  | .poison => True
  | .bits w' b => w' = w ∧ clampWidth w b = b

theorem evalOp_wf {env : Nat → VeIRWord} {w : IntWidth} {op : DagOp} {x y : VeIRWord}
    (hx : WordWf w x) : WordWf w (evalOp env w op x y) := by
  cases op with
  | var i => cases h : env i <;> simp [evalOp, evalBin, WordWf, clampWidth, BitVec.and_assoc, h]
  | const c => simp [evalOp, WordWf, clampWidth, BitVec.and_assoc]
  | freeze => cases x <;> simp_all [evalOp, evalFreeze, WordWf, clampWidth]
  | _ => cases x <;> cases y <;> simp only [evalOp, evalBin, evalShl, evalLshr] <;> (try split) <;>
    simp [WordWf, clampWidth, BitVec.and_assoc]

theorem evalOp_congr {env : Nat → VeIRWord} {w : IntWidth} {op : DagOp} {x y x' y' : VeIRWord}
    (hx : op.arity < 1 ∨ x = x') (hy : op.arity < 2 ∨ y = y') :
    evalOp env w op x y = evalOp env w op x' y' := by
  cases op <;> simp only [DagOp.arity] at hx hy <;> simp_all [evalOp]

theorem evalFrom_lt (env : Nat → VeIRWord) (w : IntWidth) :
    ∀ (l : List DagNode) (vals : Nat → VeIRWord) (k i : Nat), i < k → evalFrom env w vals k l i = vals i
  | [], _, _, _, _ => rfl
  | _ :: rest, _, _, _, h => by
    simp only [evalFrom]; rw [evalFrom_lt env w rest _ _ _ (by omega)]
    simp; omega

theorem evalFrom_wf (env : Nat → VeIRWord) (w : IntWidth) :
    ∀ (l : List DagNode) (vals : Nat → VeIRWord) (k : Nat),
      (∀ i, WordWf w (vals i)) → ∀ i, WordWf w (evalFrom env w vals k l i)
  | [], _, _, h => h
  | _ :: rest, _, _, h => evalFrom_wf env w rest _ _ fun i => by
    split <;> first | exact evalOp_wf (h _) | exact h i

theorem evalFrom_node (env : Nat → VeIRWord) (w : IntWidth) :
    ∀ (l : List DagNode) (vals : Nat → VeIRWord) (k j : Nat) (n : DagNode), l[j]? = some n →
      (n.op.arity < 1 ∨ n.lhs < k + j) → (n.op.arity < 2 ∨ n.rhs < k + j) →
      evalFrom env w vals k l (k + j) =
        evalOp env w n.op (evalFrom env w vals k l n.lhs) (evalFrom env w vals k l n.rhs)
  | [], _, _, _, _, h, _, _ => by simp at h
  | x :: rest, vals, k, 0, n, h, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [evalFrom, Nat.add_zero]
    rw [evalFrom_lt env w rest _ _ _ (Nat.lt_succ_self k)]; simp only [↓reduceIte]
    exact evalOp_congr
      (h1.imp_right fun h => by rw [evalFrom_lt env w rest _ _ _ (by omega)]; simp; omega)
      (h2.imp_right fun h => by rw [evalFrom_lt env w rest _ _ _ (by omega)]; simp; omega)
  | _ :: rest, _, k, j + 1, n, h, h1, h2 => by
    simp only [evalFrom]; rw [show k + (j + 1) = (k + 1) + j by omega]
    exact evalFrom_node env w rest _ (k + 1) j n h (by omega) (by omega)

section Dag
variable {env : Nat → VeIRWord} {dag : Dag}

theorem evalDag_wf (a : Nat) : WordWf dag.width (evalDag env dag a) :=
  evalFrom_wf env dag.width _ (fun _ => .poison) 0 (fun _ => trivial) a

theorem evalDag_node {a : Nat} {n : DagNode} (h : nodeAt dag a = some n) :
    evalDag env dag a =
      evalOp env dag.width n.op (evalDag env dag n.lhs) (evalDag env dag n.rhs) := by
  simp only [nodeAt, Option.filter_eq_some_iff, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  simpa [evalDag] using evalFrom_node env dag.width dag.nodes.toList (fun _ => .poison) 0 a n
    (by simpa using h.1) (by omega) (by omega)

theorem evalDag_const {a : Nat} {c : BitVec 64} (h : opAt dag a = some (.const c)) :
    evalDag env dag a = .bits dag.width (clampWidth dag.width c) := by
  obtain ⟨n, hn, hop⟩ := Option.map_eq_some_iff.1 h
  rw [evalDag_node hn, hop]; rfl

/-! ## Polarity algebra -/

theorem polarityRel_refl (p : Polarity) (x : VeIRWord) : polarityRel p x x := by
  cases p <;> simp [polarityRel, wordRefines]

theorem polarityRel_mono {p q : Polarity} {x y : VeIRWord} (hle : p.le q = true)
    (h : polarityRel p x y) : polarityRel q x y := by
  cases p <;> cases q <;> simp_all [Polarity.le, Polarity.join, polarityRel, wordRefines]

theorem polarityRel_trans {p q : Polarity} {x y z : VeIRWord} (h1 : polarityRel p x y)
    (h2 : polarityRel q y z) : polarityRel (p.join q) x z := by
  cases p <;> cases q <;> simp only [Polarity.join, polarityRel, wordRefines] at * <;>
    rcases h1 with h1 | h1 <;> (try rcases h2 with h2 | h2) <;> subst_vars <;> simp

theorem evalOp_refines {w : IntWidth} {op : DagOp} {x y x' y' : VeIRWord}
    (hm : op.isPoisonMonotone = true) (hx : op.arity < 1 ∨ wordRefines x x')
    (hy : op.arity < 2 ∨ wordRefines y y') : wordRefines (evalOp env w op x y) (evalOp env w op x' y') := by
  unfold wordRefines at *
  cases op <;> simp only [DagOp.isPoisonMonotone, DagOp.arity, evalOp] at hm hx hy ⊢ <;>
    first
    | (simp at hm; done)
    | (simp; done)
    | (rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl <;>
        first | omega | ((try cases x) <;> (try cases y) <;> simp [evalBin, evalShl, evalLshr]))

/-! ## Step and trace soundness -/

def FactHolds (env : Nat → VeIRWord) (dag : Dag) (f : Fact) : Prop :=
  polarityRel f.pol (evalDag env dag f.lhs) (evalDag env dag f.rhs)

theorem factAt_sound {facts : Array Fact} {i a b : Nat} {p : Polarity}
    (hf : ∀ g ∈ facts, FactHolds env dag g) (h : factAt facts i a b p = true) :
    polarityRel p (evalDag env dag a) (evalDag env dag b) := by
  unfold factAt at h; split at h
  · rename_i f hfi; simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hle⟩ := h; exact polarityRel_mono hle (hf f (Array.mem_of_getElem? hfi))
  · simp at h

theorem nonPoison_bits {ctx : List CtxFact} (hctx : ∀ c ∈ ctx, c.Holds env dag) {x : Nat}
    (hx : CtxFact.nonPoison x ∈ ctx) : ∃ b, evalDag env dag x = .bits dag.width b ∧
      clampWidth dag.width b = b := by
  have hw := evalDag_wf (env := env) (dag := dag) x; have hp := hctx _ hx
  simp only [CtxFact.Holds] at hp; revert hw hp; cases evalDag env dag x with
  | poison => simp
  | bits w b => intro ⟨hw, hb⟩ _; subst hw; exact ⟨b, rfl, hb⟩

/-! ## Structural guard discharge -/

/-- Masking with `2^j - 1` is the identity on words below `2^j`. -/
theorem and_lowmask_eq {b c : BitVec 64} {j : Nat} (hb : b.toNat < 2 ^ j)
    (hc : c.toNat + 1 = 2 ^ j) : b &&& c = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show c.toNat = 2 ^ j - 1 by omega, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hb]

theorem widthBound64_pow (w : IntWidth) : ∃ j, (widthBound64 w).toNat = 2 ^ j := by
  exact match w with
    | .i1 => ⟨0, rfl⟩ | .i8 => ⟨3, rfl⟩ | .i16 => ⟨4, rfl⟩ | .i32 => ⟨5, rfl⟩
    | .i64 => ⟨6, rfl⟩ | .i128 => ⟨7, rfl⟩ | .i256 => ⟨8, rfl⟩ | .i512 => ⟨9, rfl⟩

theorem clampWidth_toNat_le (w : IntWidth) (b : BitVec 64) :
    (clampWidth w b).toNat ≤ b.toNat := by
  simp only [clampWidth, BitVec.toNat_and]; exact Nat.and_le_left

/-- `bitsUpper` is an inclusive upper bound on the node's defined value in every environment. -/
theorem bitsUpper_sound {n u : Nat} (h : bitsUpper dag n = some u) {w : IntWidth} {b : BitVec 64}
    (hv : evalDag env dag n = .bits w b) : b.toNat ≤ u := by
  unfold bitsUpper at h; split at h
  · rename_i c _ _ hn; cases h
    rw [evalDag_node hn] at hv; cases hv; exact Nat.le_refl _
  · rename_i y k hn; split at h
    · rename_i c hk; cases h
      rw [evalDag_node hn, evalDag_const hk] at hv; simp only [evalOp] at hv
      revert hv; cases evalDag env dag y with
      | poison => simp [evalBin]
      | bits _ yb =>
        simp only [evalBin, VeIRWord.bits.injEq, and_imp]; rintro - rfl
        refine Nat.le_trans (clampWidth_toNat_le _ _) ?_
        rw [BitVec.toNat_and]; exact Nat.and_le_right
    · cases h
  · cases h

/-- **Discharge soundness.** A structurally discharged guard holds in every environment. -/
theorem dischargeCtx_sound {c : CtxFact} (h : dischargeCtx dag c = true) : c.Holds env dag := by
  cases c with
  | nonPoison n =>
    simp only [dischargeCtx] at h; split at h
    · rename_i k hk; simp only [CtxFact.Holds]; rw [evalDag_const hk]; simp
    · cases h
  | shiftLt n =>
    simp only [dischargeCtx] at h; split at h
    · rename_i u hu; intro w b hv
      exact Nat.lt_of_le_of_lt (bitsUpper_sound hu hv) (of_decide_eq_true h)
    · cases h
  | bitsLt n k =>
    simp only [dischargeCtx] at h; split at h
    · rename_i u hu; intro w b hv
      exact Nat.lt_of_le_of_lt (bitsUpper_sound hu hv) (of_decide_eq_true h)
    · cases h

theorem ctxHolds_sound {ctx : List CtxFact} (hctx : ∀ c ∈ ctx, c.Holds env dag) {c : CtxFact}
    (h : ctxHolds dag ctx c = true) : c.Holds env dag := by
  simp only [ctxHolds, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.elim (hctx c) dischargeCtx_sound

/-- A non-poison node satisfying `shiftLt` is a clamped word that is a valid shift amount. -/
theorem shift_bits {ctx : List CtxFact} (hctx : ∀ c ∈ ctx, c.Holds env dag) {y : Nat}
    (hy : ctxHolds dag ctx (.nonPoison y) = true) (hs : ctxHolds dag ctx (.shiftLt y) = true) :
    ∃ b, evalDag env dag y = .bits dag.width b ∧ clampWidth dag.width b = b ∧
      b.toNat < (widthBound64 dag.width).toNat := by
  have hw := evalDag_wf (env := env) (dag := dag) y
  have hp := ctxHolds_sound hctx hy; have hl := ctxHolds_sound hctx hs
  simp only [CtxFact.Holds] at hp hl; revert hw hp hl; cases evalDag env dag y with
  | poison => simp
  | bits w b => intro ⟨hw, hb⟩ _ hl; subst hw; exact ⟨b, rfl, hb, hl _ _ rfl⟩

theorem mul_one_clamp (w : IntWidth) (b : BitVec 64) (hb : clampWidth w b = b) :
    clampWidth w (b * clampWidth w 1) = b := by
  cases w <;> simp [clampWidth, maskWidth] at hb ⊢ <;> exact hb

theorem shl_zero_bits (w : IntWidth) (b : BitVec 64) (hb : clampWidth w b = b) :
    evalShl w (.bits w b) (.bits w (clampWidth w 0#64)) = .bits w b := by
  have hcl0 : clampWidth w (0#64 : BitVec 64) = 0#64 := by simp [clampWidth, maskWidth]
  simp only [evalShl, hcl0]
  have hlt : (0#64 : BitVec 64).ult (widthBound64 w) = true := by cases w <;> decide
  simp only [hlt, ite_true]
  have h1 : clampWidth w (b <<< 0#64) = clampWidth w b := by simp
  rw [h1]; exact congrArg (VeIRWord.bits w) hb

theorem lshr_zero_bits (w : IntWidth) (b : BitVec 64) (hb : clampWidth w b = b) :
    evalLshr w (.bits w b) (.bits w (clampWidth w 0#64)) = .bits w b := by
  have hcl0 : clampWidth w (0#64 : BitVec 64) = 0#64 := by simp [clampWidth, maskWidth]
  simp only [evalLshr, hcl0]
  have hlt : (0#64 : BitVec 64).ult (widthBound64 w) = true := by cases w <;> decide
  simp only [hlt, ite_true]
  have h1 : clampWidth w (clampWidth w b >>> 0#64) = clampWidth w b := by
    simp [clampWidth, BitVec.and_assoc, BitVec.and_self]
  rw [h1]; exact congrArg (VeIRWord.bits w) hb

theorem clampWidth_toNat_mask (w : IntWidth) (x : BitVec 64) :
    (clampWidth w x).toNat = x.toNat % ((maskWidth w).toNat + 1) := by
  cases w <;> simp [clampWidth, maskWidth, BitVec.toNat_and] <;>
    (first | (rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, show (256 : Nat) = 2 ^ 8 by decide]; exact Nat.and_two_pow_sub_one_eq_mod _ _)
           | (rw [show (65535 : Nat) = 2 ^ 16 - 1 by decide, show (65536 : Nat) = 2 ^ 16 by decide]; exact Nat.and_two_pow_sub_one_eq_mod _ _)
           | (rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by decide, show (4294967296 : Nat) = 2 ^ 32 by decide]; exact Nat.and_two_pow_sub_one_eq_mod _ _)
           | (rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by decide, show (18446744073709551616 : Nat) = 2 ^ 64 by decide]; exact Nat.and_two_pow_sub_one_eq_mod _ _))

theorem maskWidth_toNat_add_one_dvd (w : IntWidth) : (maskWidth w).toNat + 1 ∣ 2 ^ 64 := by
  cases w <;> decide

theorem mod_pow64_add_congr (M a b c : Nat) (hM : M ∣ 2 ^ 64) (ha : a < M) (hb : b < M) (hc : c < M) :
    ((a + b) % 2 ^ 64 % M + c) % 2 ^ 64 % M = (a + (b + c) % 2 ^ 64 % M) % 2 ^ 64 % M := by
  have h1 : ∀ x : Nat, x % 2 ^ 64 % M = x % M := fun x => Nat.mod_mod_of_dvd x hM
  simp only [h1]
  have hMpos : 0 < M := by
    obtain ⟨k, hk⟩ := hM
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0; have := Nat.pow_pos (by decide : 0 < 2) (n := 64); omega
    · exact hpos
  rw [Nat.mod_add_mod (a + b), show a + b + c = a + (b + c) by omega, Nat.add_mod_mod a (b + c)]

theorem add_assoc_clamp (w : IntWidth) (b c1 c0 : BitVec 64) (hb : clampWidth w b = b) :
    clampWidth w (clampWidth w (b + clampWidth w c1) + clampWidth w c0) =
      clampWidth w (b + clampWidth w (clampWidth w c1 + clampWidth w c0)) := by
  have hpos : 0 < (maskWidth w).toNat + 1 :=
    Nat.pos_of_dvd_of_pos (maskWidth_toNat_add_one_dvd w) (Nat.pow_pos (by decide))
  have hb' : b.toNat < (maskWidth w).toNat + 1 := by
    have h := congrArg BitVec.toNat hb
    rw [clampWidth_toNat_mask] at h
    have := Nat.mod_lt b.toNat hpos
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, clampWidth_toNat_mask]
  exact mod_pow64_add_congr _ _ _ _ (maskWidth_toNat_add_one_dvd w) hb'
    (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)

theorem checkDagStep_sound {ctx : List CtxFact} {facts : Array Fact} {s : DagStep} {f : Fact}
    (hctx : ∀ c ∈ ctx, c.Holds env dag) (hfacts : ∀ g ∈ facts, FactHolds env dag g)
    (h : checkDagStep dag ctx facts s = some f) : FactHolds env dag f := by
  have mem := fun {i : Nat} {g : Fact} (h : facts[i]? = some g) => hfacts g (Array.mem_of_getElem? h)
  have wf := fun x => evalDag_wf (env := env) (dag := dag) x
  have nb := fun {x} (hx : CtxFact.nonPoison x ∈ ctx) => nonPoison_bits hctx hx
  cases s <;> simp only [checkDagStep] at h <;> repeat' (split at h <;> try (cases h; done))
  all_goals cases h; unfold FactHolds
  · exact polarityRel_refl _ _
  · rename_i hi; exact Eq.symm (mem hi)
  · rename_i hi _ _ hj he; exact polarityRel_trans (mem hi) (he ▸ mem hj)
  · -- cong
    rename_i p a b i j _ na ha _ nb hb hc
    obtain ⟨hop, hpm, -, h1, h2⟩ := hc; rw [evalDag_node ha, evalDag_node hb, ← hop]
    have r1 := h1.imp_right (factAt_sound hfacts ·); have r2 := h2.imp_right (factAt_sound hfacts ·)
    cases p
    · exact evalOp_congr r1 r2
    · exact evalOp_refines (hpm.resolve_left (by simp)) r1 r2
  · -- add_zero
    rename_i a _ x z ha hz
    rw [evalDag_node ha, evalDag_const hz]
    have := wf x; revert this
    cases evalDag env dag x <;> simp_all [polarityRel, evalOp, evalBin, WordWf, clampWidth]
  · -- xor_self
    rename_i p a b _ x y ha hc; obtain ⟨rfl, hb, hp⟩ := hc
    rw [evalDag_node ha, evalDag_const hb]
    rcases hp with rfl | hp
    · cases evalDag env dag x <;> simp [polarityRel, wordRefines, evalOp, evalBin, clampWidth]
    · obtain ⟨b, hx, -⟩ := nb hp
      cases p <;> simp [hx, polarityRel, wordRefines, evalOp, evalBin, clampWidth]
  · -- band_idem
    rename_i a _ x y ha hxy; subst hxy; rw [evalDag_node ha]
    have := wf x; revert this
    cases evalDag env dag x <;> simp_all [polarityRel, evalOp, evalBin, WordWf]
  · -- shl_masked_nonPoison
    rename_i a _ s _ ha _ x m hs _ y k hm _ c hk hc
    obtain ⟨hult, hx, hy⟩ := hc; obtain ⟨⟨bx, ex, -⟩, ⟨b, ey, -⟩⟩ := And.intro (nb hx) (nb hy)
    rw [evalDag_node ha, evalDag_node hs, evalDag_node hm, evalDag_const hk, ex, ey]
    simp only [BitVec.ult, clampWidth, BitVec.toNat_and] at hult
    have hlt : b.toNat &&& (c.toNat &&& (maskWidth dag.width).toNat) &&&
        (maskWidth dag.width).toNat &&& (maskWidth dag.width).toNat <
        (widthBound64 dag.width).toNat := Nat.lt_of_le_of_lt (Nat.le_trans
      Nat.and_le_left (Nat.le_trans Nat.and_le_left Nat.and_le_right)) (of_decide_eq_true hult)
    simp [polarityRel, evalOp, evalBin, evalShl, evalFreeze, BitVec.ult, clampWidth,
      BitVec.toNat_and, hlt]
  · -- freeze_nonPoison
    rename_i a _ x _ ha hx; obtain ⟨b, ex, -⟩ := nb hx
    rw [evalDag_node ha, ex]; rfl
  · -- shift_mask_elim
    rename_i a b _ op x m ha _ op' x' y' hb _ y k hm _ c hk hc
    obtain ⟨hop, hop', hx', hy', hcw, hs⟩ := hc
    rw [evalDag_node ha, evalDag_node hb, evalDag_node hm, evalDag_const hk]
    simp only [hop', hx', hy']
    have hl := ctxHolds_sound hctx hs; simp only [CtxFact.Holds] at hl
    have hwy := wf y; revert hl hwy
    cases evalDag env dag y with
    | poison => intro _ _; rcases hop with rfl | rfl <;>
        cases evalDag env dag x <;> simp [polarityRel, evalOp, evalBin, evalShl, evalLshr]
    | bits w yb =>
      rintro hl ⟨rfl, hyb⟩
      obtain ⟨j, hj⟩ := widthBound64_pow dag.width
      have hand : yb &&& clampWidth dag.width c = yb :=
        and_lowmask_eq (hj ▸ hl _ _ rfl) (hj ▸ hcw)
      simp only [polarityRel, evalOp, evalBin, hand, hyb]
  · -- freeze_shift
    rename_i a _ s _ ha _ op x y hs hc
    obtain ⟨hop, hx, hy, hsl⟩ := hc
    obtain ⟨yb, ey, hyb, hlt⟩ := shift_bits hctx hy hsl
    have hpx := ctxHolds_sound hctx hx; simp only [CtxFact.Holds] at hpx
    rw [evalDag_node ha, evalDag_node hs, ey]
    have hult : (clampWidth dag.width yb).ult (widthBound64 dag.width) = true := by
      rw [hyb]; exact decide_eq_true hlt
    revert hpx; cases evalDag env dag x with
    | poison => simp
    | bits _ xb =>
      intro _; rcases hop with rfl | rfl <;>
        simp [polarityRel, evalOp, evalShl, evalLshr, evalFreeze, hult]
  · -- band_lowmask
    rename_i a j _ y k ha _ c hk _ hc
    obtain ⟨hcw, hs⟩ := hc
    rw [evalDag_node ha, evalDag_const hk]
    have hl := ctxHolds_sound hctx hs; simp only [CtxFact.Holds] at hl
    have hwy := wf y; revert hl hwy
    cases evalDag env dag y with
    | poison => intro _ _; simp [polarityRel, evalOp, evalBin]
    | bits w yb =>
      rintro hl ⟨rfl, hyb⟩
      simp only [polarityRel, evalOp, evalBin, and_lowmask_eq (hl _ _ rfl) hcw, hyb]
  · -- xor_cancel
    rename_i p a _ s y ha _ x y' hs hc; obtain ⟨rfl, hp⟩ := hc
    rw [evalDag_node ha, evalDag_node hs]
    have hx := wf x; have hy := wf y'
    have key : ∀ b c : BitVec 64, clampWidth dag.width b = b →
        clampWidth dag.width (clampWidth dag.width (b ^^^ c) ^^^ c) = b := by
      intro b c hb; rw [← hb]; simp only [clampWidth]
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]; cases b.getLsbD i <;> cases c.getLsbD i <;>
        cases (maskWidth dag.width).getLsbD i <;> simp
    revert hx hy
    rcases hp with rfl | hp
    · cases evalDag env dag x <;> cases evalDag env dag y' <;>
        simp_all [polarityRel, wordRefines, evalOp, evalBin, WordWf]
    · obtain ⟨b, hb, -⟩ := nb hp; rw [hb]
      cases evalDag env dag x <;> cases p <;>
        simp_all [polarityRel, wordRefines, evalOp, evalBin, WordWf]

  · -- sub_self
    rename_i p a1 b1 xOpt x y ha hcond
    obtain ⟨rfl, hz, hp⟩ := hcond
    rw [evalDag_node ha, evalDag_const hz]
    have hwx := wf x; revert hwx
    rcases hp with rfl | hp
    · intro hwx
      cases evalDag env dag x <;> simp [polarityRel, wordRefines, evalOp, evalBin, clampWidth]
    · obtain ⟨b', hx, -⟩ := nb hp
      intro _
      cases p <;> rw [hx] <;> simp [polarityRel, wordRefines, evalOp, evalBin, clampWidth]
  · -- sub_zero
    rename_i a1 xOpt x z ha hz
    rw [evalDag_node ha, evalDag_const hz]
    have hwx := wf x; revert hwx
    cases evalDag env dag x <;> simp_all [polarityRel, evalOp, evalBin, WordWf, clampWidth]
  · -- or_zero
    rename_i a1 xOpt x z ha hz
    rw [evalDag_node ha, evalDag_const hz]
    have hwx := wf x; revert hwx
    cases evalDag env dag x <;> simp_all [polarityRel, evalOp, evalBin, WordWf, clampWidth]
  · -- or_idem
    rename_i a1 xOpt x y ha hy; subst hy; rw [evalDag_node ha]
    have hwx := wf x; revert hwx
    cases evalDag env dag x <;> simp_all [polarityRel, evalOp, evalBin, WordWf]
  · -- mul_one
    rename_i a1 xOpt x o ha ho
    rw [evalDag_node ha, evalDag_const ho]
    have hwx := wf x; revert hwx
    cases evalDag env dag x with
    | poison => simp [polarityRel, evalOp, evalBin]
    | bits w' b' =>
      intro hwx; obtain ⟨rfl, hb⟩ := hwx
      simp only [polarityRel, evalOp, evalBin]
      rw [mul_one_clamp _ _ hb]
  · -- shl_zero
    rename_i a1 xOpt x m ha hm
    rw [evalDag_node ha, evalDag_const hm]
    have hwx := wf x; revert hwx
    cases evalDag env dag x with
    | poison => simp [polarityRel, evalOp, evalShl]
    | bits w' b' =>
      intro hwx; obtain ⟨rfl, hb⟩ := hwx
      simp only [polarityRel, evalOp]
      exact shl_zero_bits _ _ hb
  · -- lshr_zero
    rename_i a1 xOpt x z ha hz
    rw [evalDag_node ha, evalDag_const hz]
    have hwx := wf x; revert hwx
    cases evalDag env dag x with
    | poison => simp [polarityRel, evalOp, evalLshr]
    | bits w' b' =>
      intro hwx; obtain ⟨rfl, hb⟩ := hwx
      simp only [polarityRel, evalOp]
      exact lshr_zero_bits _ _ hb
  · -- add_assoc_const
    rename_i a1 b1 x7o x6 z2 ha x5o x4 z1 hs x3o c1 hk1 x2o c0 hk0 x1o x0 zb hb hcond
    obtain ⟨rfl, hk⟩ := hcond
    rw [evalDag_node hb, evalDag_node ha, evalDag_node hs, evalDag_const hk1, evalDag_const hk0,
      evalDag_const hk]
    have hwx := wf x0; revert hwx
    cases evalDag env dag x0 with
    | poison => simp [polarityRel, evalOp, evalBin]
    | bits w' b' =>
      simp only [polarityRel, evalOp, evalBin]
      intro hwx
      have hb' : clampWidth dag.width b' = b' := hwx.2
      exact congrArg (VeIRWord.bits dag.width) (add_assoc_clamp dag.width _ _ _ hb')
  · -- band_zero_lhs
    rename_i a1 b1 xo x1 y1 ha hcond
    rw [evalDag_node ha, evalDag_const hcond.1, evalDag_const hcond.2.1]
    have hnp := ctxHolds_sound hctx hcond.2.2
    simp only [CtxFact.Holds] at hnp
    cases hyv : evalDag env dag y1 with
    | poison => exact absurd hyv hnp
    | bits w' b' =>
      simp only [polarityRel, evalOp, evalBin]
      simp [clampWidth]

theorem runTrace_sound {ctx : List CtxFact} (hctx : ∀ c ∈ ctx, c.Holds env dag) :
    ∀ (steps : List DagStep) (facts out : Array Fact), (∀ g ∈ facts, FactHolds env dag g) →
      runTrace dag ctx facts steps = some out → ∀ g ∈ out, FactHolds env dag g
  | [], _, _, hf, h => by simp only [runTrace, Option.some.injEq] at h; subst h; exact hf
  | s :: rest, facts, out, hf, h => by
    obtain ⟨f, hs, hr⟩ := Option.bind_eq_some_iff.1 h
    exact runTrace_sound hctx rest _ _
      (fun g hg => (Array.mem_push.1 hg).elim (hf g) (· ▸ checkDagStep_sound hctx hf hs)) hr

theorem checkDagTrace_sound {ctx : List CtxFact} {steps : List DagStep} {p : Polarity}
    {src tgt : Nat} (hctx : ∀ c ∈ ctx, c.Holds env dag)
    (h : checkDagTrace dag ctx steps p src tgt = true) :
    polarityRel p (evalDag env dag src) (evalDag env dag tgt) := by
  unfold checkDagTrace at h; split at h
  · exact factAt_sound (runTrace_sound hctx steps #[] _ (by simp) ‹_›) h
  · simp at h

/-- The gated rewrite is sound whatever the untrusted producer emits. -/
theorem dagRewriteGate_sound {ctx : List CtxFact} (hctx : ∀ c ∈ ctx, c.Holds env dag)
    (p : Polarity) (maxSteps src tgt : Nat) (steps : List DagStep) :
    polarityRel p (evalDag env dag src)
      (evalDag env dag ((dagRewriteGate dag ctx p maxSteps).withFallback src steps tgt)) :=
  withFallback_sound _ (fun a b => polarityRel p (evalDag env dag a) (evalDag env dag b))
    (fun _ => polarityRel_refl _ _) (fun _ _ _ hc => checkDagTrace_sound hctx hc) src tgt steps

end Dag

/-! ## Concrete positive witness -/

/-- `(freeze (x << (y & 63)) + (x ^ x))` (node 8) and `x << (y & 63)` (node 4), at `i64`. -/
def demoDag : Dag where
  width := .i64
  nodes := #[⟨.var 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.const 63, 0, 0⟩, ⟨.band, 1, 2⟩, ⟨.shl, 0, 3⟩,
    ⟨.freeze, 4, 0⟩, ⟨.bxor, 0, 0⟩, ⟨.const 0, 0, 0⟩, ⟨.add, 5, 6⟩, ⟨.add, 4, 7⟩]

def demoCtx : List CtxFact := [.nonPoison 0, .nonPoison 1]

def demoTrace : List DagStep :=
  [.shl_masked_nonPoison 5, .xor_self .eqExact 6 7, .cong .eqExact 8 9 0 1, .add_zero 9,
    .trans 2 3]

/-- The certified rewrite fires through `withFallback`, and is exact for every non-poison `x, y`. -/
theorem demo_rewrite_certified (env : Nat → VeIRWord)
    (hctx : ∀ c ∈ demoCtx, c.Holds env demoDag) :
    (dagRewriteGate demoDag demoCtx .eqExact 8).withFallback 8 demoTrace 4 = 4 ∧
      evalDag env demoDag 8 = evalDag env demoDag 4 :=
  ⟨by decide, checkDagTrace_sound (steps := demoTrace) (p := .eqExact) hctx (by decide)⟩

/-- The same `x ^ x ⟶ 0` step is exact only with `nonPoison x`; without it, only `.refines`. -/
theorem xor_self_needs_ctx :
    checkDagTrace demoDag [] [.xor_self .refines 6 7] .refines 6 7 = true ∧
      checkDagTrace demoDag [] [.xor_self .eqExact 6 7] .eqExact 6 7 = false ∧
      evalDag (fun _ => .poison) demoDag 6 ≠ evalDag (fun _ => .poison) demoDag 7 := by
  decide

/-! ## Refuted mutants -/

/-- `.symm` is unsound at `.refines`, and the checker rejects it. -/
theorem symm_refines_unsound :
    polarityRel .refines .poison (.bits .i64 0#64) ∧
      ¬ polarityRel .refines (.bits .i64 0#64) .poison ∧
      checkDagStep demoDag [] #[⟨.refines, 6, 7⟩] (.symm 0) = none := by
  simp [polarityRel, wordRefines, checkDagStep]

def freezeDag : Dag where
  width := .i64
  nodes := #[⟨.var 0, 0, 0⟩, ⟨.const 7, 0, 0⟩, ⟨.freeze, 0, 0⟩, ⟨.freeze, 1, 0⟩]

/-- `.refines` congruence through `freeze` is unsound, and the checker rejects it. -/
theorem cong_freeze_refines_unsound :
    polarityRel .refines .poison (.bits .i64 7#64) ∧
      ¬ polarityRel .refines (evalFreeze .i64 .poison) (evalFreeze .i64 (.bits .i64 7#64)) ∧
      checkDagStep freezeDag [] #[⟨.refines, 0, 1⟩] (.cong .refines 2 3 0 0) = none := by
  refine ⟨?_, ?_, by decide⟩ <;> simp [polarityRel, wordRefines, evalFreeze]

/-- `x ^ x` with `x = freeze %v` (node 3) vs. `freeze %v ^ freeze %v` with two distinct freezes
(node 4), at `i64`. -/
def freezeSplitDag : Dag where
  width := .i64
  nodes := #[⟨.var 0, 0, 0⟩, ⟨.freeze, 0, 0⟩, ⟨.freeze, 0, 0⟩, ⟨.bxor, 1, 1⟩, ⟨.bxor, 1, 2⟩]

/-- Two distinct `freeze`s of a possibly-poison operand may choose different values, so equating
them (and hence `xor %f1, %f1` with `xor %f1, %f2`) is rejected unless the operand is non-poison. -/
theorem cong_freeze_split_rejected :
    checkDagTrace freezeSplitDag [] [.refl 0, .cong .eqExact 1 2 0 0, .refl 1,
        .cong .eqExact 3 4 2 1] .eqExact 3 4 = false ∧
      checkDagTrace freezeSplitDag [.nonPoison 0] [.refl 0, .cong .eqExact 1 2 0 0, .refl 1,
        .cong .eqExact 3 4 2 1] .eqExact 3 4 = true := by
  decide

/-- A valid but oversized trace is rejected before checking, and the source root is kept. -/
theorem oversized_witness_falls_back :
    (dagRewriteGate demoDag demoCtx .eqExact 4).evalGate 8 demoTrace 4 = none ∧
      (dagRewriteGate demoDag demoCtx .eqExact 4).withFallback 8 demoTrace 4 = 8 :=
  ⟨evalGate_rejects_oversized _ _ _ _ (by decide), by decide⟩

/-! ## Discharged guard facts -/

/-- At `i64`: `x << ((y & 63) & 63)` (node 4) and `x << (y & 63)` (node 3); `freeze (x << 5)`
(node 7); `x << y` (node 9). -/
def shiftDag : Dag where
  width := .i64
  nodes := #[⟨.var 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.const 63, 0, 0⟩, ⟨.band, 1, 2⟩, ⟨.band, 3, 2⟩,
    ⟨.shl, 0, 4⟩, ⟨.shl, 0, 3⟩, ⟨.const 5, 0, 0⟩, ⟨.shl, 0, 7⟩, ⟨.freeze, 8, 0⟩, ⟨.shl, 0, 1⟩]

/-- `shiftLt (y & 63)` is discharged structurally, so the mask is dropped with no caller
assumption, and the rewrite is exact in every environment. -/
theorem shift_mask_elim_discharged (env : Nat → VeIRWord) :
    dischargeCtx shiftDag (.shiftLt 3) = true ∧
      (dagRewriteGate shiftDag [] .eqExact 4).withFallback 5 [.shift_mask_elim 5 6] 6 = 6 ∧
      evalDag env shiftDag 5 = evalDag env shiftDag 6 :=
  ⟨by decide, by decide,
    checkDagTrace_sound (steps := [.shift_mask_elim 5 6]) (p := .eqExact) (ctx := [])
      (by simp) (by decide)⟩

/-- `freeze (x << 5) ⟶ x << 5`: `nonPoison 7` and `shiftLt 7` are discharged from the constant,
only `nonPoison x` is assumed. -/
theorem freeze_shift_discharged (env : Nat → VeIRWord)
    (hx : CtxFact.Holds env shiftDag (.nonPoison 0)) :
    evalDag env shiftDag 9 = evalDag env shiftDag 8 :=
  checkDagTrace_sound (steps := [.freeze_shift 9]) (p := .eqExact) (ctx := [.nonPoison 0])
    (by simpa using hx) (by decide)

/-- Without a dischargeable `shiftLt y`, dropping the mask is rejected; it is wrong at `y = 64`. -/
theorem shift_mask_elim_needs_shiftLt :
    dischargeCtx shiftDag (.shiftLt 1) = false ∧
      checkDagStep shiftDag [] #[] (.shift_mask_elim 6 10) = none ∧
      evalDag (fun i => if i = 0 then .bits .i64 1 else .bits .i64 64) shiftDag 6 ≠
        evalDag (fun i => if i = 0 then .bits .i64 1 else .bits .i64 64) shiftDag 10 := by
  decide

end LeanNative.Proofs.Passes.CongruenceDagProofs
