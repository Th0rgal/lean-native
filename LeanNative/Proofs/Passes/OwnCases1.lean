import LeanNative.Proofs.Passes.OwnStep

/-!
# Simple cases of `perceus_osim` (`LeanNative.Proofs.Passes.OwnCases1`)

`ret`, `letLit` and `guard`.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

theorem older_fresh {S S' : OSt} {x : VarId} {i : CInfo} (hf : fresh S x i = some S') : Older S S' := by
  obtain ⟨-, rfl⟩ := fresh_eq hf
  exact ⟨⟨[(x, x)], rfl⟩, [(x, i)], S.2.1, rfl, shp_refl _⟩

theorem ojps_fresh {sig : Sig} {rt : Bool} {ρ : AMap} {S S' : OSt} {env : VarEnv} {x : VarId} {i : CInfo}
    {v : Val} {l1 l2 : List JPEntry} (hW : SWF S) (hf : fresh S x i = some S')
    (hJ : OJpsRel sig rt ρ S env S S.2.2 l1 l2) : OJpsRel sig rt ρ S' (env.bind x v) S' S'.2.2 l1 l2 := by
  have hx := (fresh_eq hf).1
  have h22 : S'.2.2 = S.2.2 := by rw [(fresh_eq hf).2]
  rw [h22]
  have hne : ∀ y, lk S.1 y ≠ none → y ≠ x := fun y hy e => by subst e; exact hy hx
  refine ojps_transfer (older_fresh hf) (fun y hy => ?_) (fun y hy hu => ?_) (fun _ _ _ _ _ _ h => h) hJ
  · rw [lookup_bind, ifn (hne y hy)]
  · rwa [varU_fresh hW hf (hne y hy)] at hu

/-- The value of a variable is its class value. -/
theorem lookup_cv {S : OSt} {R : List Val} {env : VarEnv} {h : Heap} (hF : FInv S R env h) {x c : VarId}
    (hc : lk S.1 x = some c) : env.lookup? x = some (cv env c) := by
  obtain ⟨w, hw, hcw⟩ := hF.2.2.1 x c hc
  rw [hw, hcw]

theorem nonptr_of_varNonPtr {S : OSt} {R : List Val} {env : VarEnv} {h : Heap} (hF : FInv S R env h)
    {x : VarId} (hn : varNonPtr S x = true) {v : Val} (hv : env.lookup? x = some v) : ∀ a, v ≠ .ptr a := by
  unfold varNonPtr at hn
  split at hn
  · rename_i c hc
    split at hn
    · rename_i t k p hl
      have hk : k = 1 ∨ k = 4 := by simpa using hn
      rw [← Option.some.inj ((lookup_cv hF hc).symm.trans hv)]
      exact (kone_of_lk hF.2.2.2.2.2.2 hl).1 hk
    · cases hn
  · cases hn

theorem valRel_nonptr {ρ : AMap} {v w : Val} (hv : ValRel ρ v w) (hn : ∀ a, v ≠ .ptr a) : w = v := by
  cases v with
  | ptr a => exact absurd rfl (hn a)
  | word _ _ => exact hv
  | imm _ => exact hv
  | unit => exact hv

theorem osim_ret {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap} {x : VarId}
    {v : Val} {Q : Val → Heap → Prop} (hl : env.lookup? x = some v) (hw : valWellFormed h v = true)
    (hq : Q v h) : OMotive progO sig rt env jps h (.ret x) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr _ H hE _ _ _ hS
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨hu, hk⟩ := hS
  obtain ⟨w, hlw, hv⟩ := envRel_lookup hE (not_dead_of_usable hu) hl
  refine .ret hlw ((valWellFormed_rel H hv).trans hw) ⟨ρ, h0, hr, v, h, ⟨hq, ?_⟩, hv, H⟩
  have hI := hF.2.2.2.2.1
  cases hrt : rt
  · rw [hrt] at hk
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_iff_exists] at hk
    obtain ⟨S', hT⟩ := hk
    obtain ⟨c, hc, -, -, -, -, hsh, hpc⟩ := take_spec hF.1 hF.2.2.2.2.2.2 hT
    rw [Option.some.inj ((lookup_cv hF hc).symm.trans hl)] at hsh hpc
    simp only [List.replicate_one] at hpc
    refine ⟨rcInv_sub hI (fun a => ?_), hP, hF.2.2.2.2.2.1, fun e => absurd e (by decide), fun _ => hsh⟩
    have := hpc a
    simp only [pc_append]; omega
  · rw [hrt] at hk
    simp only [↓reduceIte] at hk
    have hn := nonptr_of_varNonPtr hF hk hl
    refine ⟨rcInv_sub hI (fun a => ?_), hP, hF.2.2.2.2.2.1, fun _ => hn, fun e => absurd e (by decide)⟩
    simp only [pc_append]
    have : pc a [v] = 0 := by have := pc_nonptr hn a 1; simpa using this
    omega

theorem kone_nonptr {R : List Val} {h : Heap} {env : VarEnv} {rest : CList} {c : VarId} {v : Val}
    (hv : ∀ a, v ≠ .ptr a) (hc : cv env c = v) : KOne R h env rest c 1 0 := by
  refine ⟨fun _ a => ?_, fun e => absurd rfl e, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
  rw [hc]; exact hv a

theorem kone_imm {R : List Val} {h : Heap} {env : VarEnv} {rest : CList} {c : VarId} {n : Nat}
    (hc : cv env c = .imm n) : KOne R h env rest c 4 0 := by
  refine ⟨fun _ a => ?_, fun _ => ?_, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
  · rw [hc]; simp
  · rw [hc]; trivial

theorem osim_letLit {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {dst : VarId} {ty : LNIRType} {lit : Lit} {k : Code} {Q : Val → Heap → Prop}
    (ih : OMotive progO sig rt (env.bind dst (evalLit lit)) jps h k Q) :
    OMotive progO sig rt env jps h (.letLit dst ty lit k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode] at hS
  split at hS
  · rename_i S' hf
    have hv : ValRel ρ (evalLit lit) (evalLit lit) := valRel_refl_nonptr (evalLit_ne_ptr lit)
    refine .letLit (ih (finv_fresh hF hf ?_ ?_ ?_) hP h0 hr hd H (envRel_fresh hF.1 hE hf hv)
      (inRange_bind hIR dst hv) hJR (ojps_fresh hF.1 hf hJ) hS)
    · intro h3; unfold litInfo at h3; split at h3 <;> simp at h3
    · unfold litInfo; split
      · rename_i n; exact kone_imm (by rw [cv_bind_self]; rfl)
      · exact kone_nonptr (evalLit_ne_ptr lit) (cv_bind_self _ _ _)
    · have : (litInfo lit).1 = 0 := by unfold litInfo; split <;> rfl
      rw [this, List.replicate_zero, List.nil_append]; exact hF.2.2.2.2.1
  · cases hS

theorem osim_guardTrue {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {cond : GuardCond} {fast ref : Code} {Q : Val → Heap → Prop} (hg : evalGuard cond env h = some true)
    (ih : OMotive progO sig rt env jps h fast Q) : OMotive progO sig rt env jps h (.guard cond fast ref) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  exact .guardTrue ((evalGuard_rel H hE cond (fun x hx => not_dead_of_usable (hS.1.1 x hx))).trans hg)
    (ih hF hP h0 hr hd H hE hIR hJR hJ hS.1.2)

theorem osim_guardFalse {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {cond : GuardCond} {fast ref : Code} {Q : Val → Heap → Prop} (hg : evalGuard cond env h = some false)
    (ih : OMotive progO sig rt env jps h ref Q) : OMotive progO sig rt env jps h (.guard cond fast ref) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  exact .guardFalse ((evalGuard_rel H hE cond (fun x hx => not_dead_of_usable (hS.1.1 x hx))).trans hg)
    (ih hF hP h0 hr hd H hE hIR hJR hJ hS.2)

end LeanNative.Proofs.Passes.Own
