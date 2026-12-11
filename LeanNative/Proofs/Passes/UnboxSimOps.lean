import LeanNative.Proofs.Passes.UnboxSimJP

/-!
# UnboxScalarTuple simulation: `letOp` (`LeanNative.Proofs.Passes.UnboxSimOps`)

`sim_letOp`: the simulation step for `letOp`, covering every shape of `unboxCode_letOp`:
a removed or kept `box`, `unbox` of a known box replaced by a copy of the raw scalar,
`projObj`/`projScalar` of a known local tuple replaced by a copy of the field variable, and
the generic step. The copies return the reference value because optimized words are
normalized (`EnvNorm`).
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm

theorem mapM_single {f : VarId → Option Val} {x : VarId} {vs : List Val}
    (h : [x].mapM f = some vs) : ∃ v, f x = some v ∧ vs = [v] := by
  cases hx : f x with
  | none => simp [hx] at h
  | some v => simp [hx] at h; exact ⟨v, rfl, h.symm⟩

theorem mapM_single' {f : VarId → Option Val} {x : VarId} {v : Val} (h : f x = some v) :
    [x].mapM f = some [v] := by simp [h]

theorem notDead_of_args {D : List VarId} {dst : VarId} {ty : LNIRType} {op : PrimOp}
    {args : List VarId} {k : Code} (hU : ∀ x ∈ D, (Code.letOp dst ty op args k).usesVar x = false) :
    ∀ y ∈ args, y ∉ D := fun y hy hD => by
  have := hU y hD; simp [Code.usesVar, hy] at this

/-- One optimized `letOp` step that binds a value related to the reference one. -/
theorem letOp_step {n₀ : Nat} {progO : ProgEnv} {envR : VarEnv} {jpsR : JPEnv} {hR : Heap}
    {dst : VarId} {v : Val} {k : Code} {Q : Val → Heap → Prop}
    (ih : SimGoal n₀ progO (envR.bind dst v) jpsR hR k Q) {u' : UnboxEnv} {ρ : AMap}
    {D : List VarId} {envO : VarEnv} {jpsO : JPEnv} {hO : Heap} {ty : LNIRType} {op : PrimOp}
    {args : List VarId} {ws : List Val} {w : Val}
    (H : HeapRel n₀ ρ hR hO) (hE : EnvRel ρ D envR envO) (hJ : UJpsRel ρ jpsR jpsO)
    (hNe : EnvNorm envO) (hNh : HeapNorm hO) (hNj : JpsNorm jpsO)
    (hU : ∀ x ∈ D, (Code.letOp dst ty op args (unboxCode u' k)).usesVar x = false)
    (hF : UFacts u' (envR.bind dst v) hR)
    (hm : args.mapM envO.lookup? = some ws) (he : evalPrimOp op ws hO = some w) (hv : ValRel ρ v w) :
    OmniEval progO envO jpsO hO (.letOp dst ty op args (unboxCode u' k)) (Lift n₀ ρ Q) := by
  refine .letOp hm he (ih u' ρ (D.filter (· != dst)) _ jpsO hO ⟨H, envRel_bind dst hv hE, ?_, hF, hJ,
    bind_norm hNe (evalPrimOp_norm (mapM_norm hNe hm) hNh he), hNh, hNj⟩)
  intro x hx
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  have := hU x h1
  simp only [bne_iff_ne, ne_eq] at h2
  simp [Code.usesVar] at this
  exact this.2 (fun e => h2 e.symm)

theorem clamp_ofNat_toNat (s : ScalarTy) (a : BitVec 64) :
    s.clamp (BitVec.ofNat 64 (s.clamp a).toNat) = s.clamp a := by
  simp [clamp_clamp]

theorem sim_letOp {n₀ : Nat} {progO : ProgEnv} {envR : VarEnv} {jpsR : JPEnv} {hR : Heap}
    {dst : VarId} {ty : LNIRType} {op : PrimOp} {args : List VarId} {argVals : List Val} {v : Val}
    {k : Code} {Q : Val → Heap → Prop} (hm : args.mapM envR.lookup? = some argVals)
    (hop : evalPrimOp op argVals hR = some v) (ih : SimGoal n₀ progO (envR.bind dst v) jpsR hR k Q) :
    SimGoal n₀ progO envR jpsR hR (.letOp dst ty op args k) Q := by
  intro u ρ D envO jpsO hO hI
  obtain ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩ := hI
  rcases unboxCode_letOp u dst ty op args k with
    ⟨s, src, rfl, rfl, rfl, hs, hr⟩ | ⟨s, src, raw, rfl, rfl, rfl, hs, hl, hr⟩ |
    ⟨idx, src, fv, rfl, rfl, rfl, hl, hr⟩ | ⟨s, off, src, fv, rfl, rfl, rfl, hl, hr⟩ | hr
  · -- box
    obtain ⟨vs, hvs, rfl⟩ := mapM_single hm
    have hbox : ∃ a, vs = .word s a ∧ v = .imm (s.clamp a).toNat := by
      cases vs with
      | word s1 a =>
        simp only [evalPrimOp] at hop
        by_cases c : (s == s1 && decide (s.bits ≤ 32)) = true
        · simp only [c, ↓reduceIte, Option.some.injEq] at hop
          simp only [Bool.and_eq_true] at c
          have := sty_eq_of_beq c.1; subst this
          exact ⟨a, rfl, hop.symm⟩
        · simp [c] at hop
      | ptr _ => simp [evalPrimOp] at hop
      | imm _ => simp [evalPrimOp] at hop
      | unit => simp [evalPrimOp] at hop
    obtain ⟨a, rfl, rfl⟩ := hbox
    have hF' := ufacts_bindBox (dst := dst) hF hs hvs
    rw [hr] at hU ⊢
    split
    · rename_i hc
      simp only [hc, ↓reduceIte] at hU
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine ih _ ρ (dst :: D) envO jpsO hO ⟨H, envRel_bind_dead dst _ hE, ?_, hF', hJ, hNe, hNh, hNj⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact hU x hx
    · rename_i hc
      simp only [hc] at hU
      obtain ⟨ws, hm', hws⟩ := mapM_rel hE (notDead_of_args hU) hm
      obtain ⟨w, he', hw⟩ := evalPrimOp_rel H hws hop
      exact letOp_step ih H hE hJ hNe hNh hNj hU hF' hm' he' hw
  · -- unbox of a known box
    obtain ⟨vs, hvs, rfl⟩ := mapM_single hm
    obtain ⟨-, a, hraw, hsrc⟩ := lookupBox_fact hF hl
    rw [hsrc] at hvs; cases hvs
    simp only [evalPrimOp, hs, ↓reduceIte, Option.some.injEq,
      clamp_ofNat_toNat] at hop
    subst hop
    rw [hr] at hU ⊢
    have hraw' : raw ∉ D := notDead_of_args hU raw (List.mem_singleton_self _)
    obtain ⟨w, hw, hvw⟩ := envRel_lookup hE hraw' hraw
    rw [show w = .word s a from hvw] at hw
    have hn : s.clamp a = a := lookup_norm hNe hw
    refine letOp_step ih H hE hJ hNe hNh hNj hU (ufacts_bind dst _ hF) (mapM_single' hw)
      (w := .word s a) (by simp [evalPrimOp, valWellFormed]) ?_
    rw [hn]; exact valRel_refl_nonptr (fun _ h => by cases h)
  · -- projObj of a known tuple
    obtain ⟨vs, hvs, rfl⟩ := mapM_single hm
    obtain ⟨a, o, v0, hsrc, ho, hidx, hfv, hwf⟩ := lookupObjField_fact hF hl
    rw [hsrc] at hvs; cases hvs
    simp only [evalPrimOp, ho, Option.bind_some, hidx, Option.some.injEq] at hop
    subst hop
    rw [hr] at hU ⊢
    have hfv' : fv ∉ D := notDead_of_args hU fv (List.mem_singleton_self _)
    obtain ⟨w, hw, hvw⟩ := envRel_lookup hE hfv' hfv
    refine letOp_step ih H hE hJ hNe hNh hNj hU (ufacts_bind dst _ hF) (mapM_single' hw) ?_ hvw
    simp [evalPrimOp, (valWellFormed_rel H hvw).trans hwf]
  · -- projScalar of a known tuple
    obtain ⟨vs, hvs, rfl⟩ := mapM_single hm
    obtain ⟨a, o, bv, hsrc, ho, hoff, hsc, hfv⟩ := lookupScalarField_fact hF hl
    rw [hsrc] at hvs; cases hvs
    simp only [evalPrimOp, ho, hoff, hsc, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
      Option.some.injEq] at hop
    subst hop
    rw [hr] at hU ⊢
    have hfv' : fv ∉ D := notDead_of_args hU fv (List.mem_singleton_self _)
    obtain ⟨w, hw, hvw⟩ := envRel_lookup hE hfv' hfv
    rw [show w = .word s bv from hvw] at hw
    have hn : s.clamp bv = bv := lookup_norm hNe hw
    refine letOp_step ih H hE hJ hNe hNh hNj hU (ufacts_bind dst _ hF) (mapM_single' hw)
      (w := .word s bv) (by simp [evalPrimOp, valWellFormed]) ?_
    rw [hn]; exact valRel_refl_nonptr (fun _ h => by cases h)
  · rw [hr] at hU ⊢
    obtain ⟨ws, hm', hws⟩ := mapM_rel hE (notDead_of_args hU) hm
    obtain ⟨w, he', hw⟩ := evalPrimOp_rel H hws hop
    exact letOp_step ih H hE hJ hNe hNh hNj hU (ufacts_bind dst _ hF) hm' he' hw

end LeanNative.Proofs.Passes.UnboxSim
