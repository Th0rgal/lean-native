import LeanNative.Proofs.Passes.InlOwnOwn2

/-!
# The ownership invariant for the inlining simulation, part 3 (`InlOwnOwn3`)

Straight-line steps: `letLit`, `letOp`, `rcDec` and `guard`, as the reference halves of
`osim_letLit`, `osim_letOp`, `osim_rcDec` and `osim_guard*`, with the identity renaming.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.Own

variable {sig : Sig} {P : String → Bool}

theorem envRel_idA (D : List VarId) (env : VarEnv) : EnvRel idA D env env := fun _ _ => optValRel_idA _

theorem oI_letLit {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {d : VarId} {t : LNIRType} {l : Lit}
    {k : Code} (hI : oI sig P F env jps h (.letLit d t l k)) : oI sig P F (env.bind d (evalLit l)) jps h k := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  simp only [okCode] at hS
  split at hS
  · rename_i S' hf
    refine ⟨S', jpsO, finv_fresh hF hf ?_ ?_ ?_, hP, ojps_fresh hF.1 hf hJ, hS, hd, hc, hjc, hH⟩
    · intro h3; unfold litInfo at h3; split at h3 <;> simp at h3
    · unfold litInfo; split
      · rename_i n; exact kone_imm (by rw [cv_bind_self]; rfl)
      · exact kone_nonptr (evalLit_ne_ptr l) (cv_bind_self _ _ _)
    · have : (litInfo l).1 = 0 := by unfold litInfo; split <;> rfl
      rw [this, List.replicate_zero, List.nil_append]; exact hF.2.2.2.2.1
  · cases hS

theorem oI_letOp {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {dst : VarId} {ty : LNIRType} {op : PrimOp}
    {args : List VarId} {argVals : List Val} {v : Val} {k : Code} (hI : oI sig P F env jps h (.letOp dst ty op args k))
    (hm : args.mapM env.lookup? = some argVals) (he : evalPrimOp op argVals h = some v) :
    oI sig P F (env.bind dst v) jps h k := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  have hE := envRel_idA (deadOf S) env
  have hv := valRel_idA v
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨hu, hS⟩ := hS
  split at hS
  · rename_i S' hM
    have key : FInv S' F.2.1 (env.bind dst v) h ∧ EnvRel idA (deadOf S') (env.bind dst v) (env.bind dst v) ∧
        OJpsRel sig F.1 idA S' (env.bind dst v) S' S'.2.2 jps jpsO := by
      split at hM
      · rename_i x
        obtain ⟨u, rfl, hx⟩ := mapM_single hm
        have := evalPrimOp_copy he
        simp only [List.cons.injEq, and_true] at this; subst this
        exact ⟨finv_alias hF hM hx, envRel_idA _ _, ojps_alias hM hJ⟩
      · rename_i i x
        split at hM
        · rename_i c hc
          obtain ⟨a, o, hav, ho, hvo⟩ := evalPrimOp_proj he
          obtain ⟨u, hu1, hx⟩ := mapM_single hm
          rw [hav] at hu1; simp only [List.cons.injEq, and_true] at hu1; subst hu1
          have hck : c ∈ keys S.2.1 := hF.1.2.2.1 x c hc
          have hcne : c ≠ dst := fun e => not_key_of_fresh hF.1 (fresh_eq hM).1 (e ▸ hck)
          refine step_fresh0 hF hE hJ hM (fun _ => hck) ⟨fun e => ?_, fun _ => ?_, fun e => absurd e (by decide),
            fun _ _ a' ha' => ⟨a, o, ?_, ho, ?_⟩⟩ hv
          · rcases e with e | e <;> exact absurd e (by decide)
          · rw [cv_bind_self]; exact hF.2.2.2.2.2.1 a o ho v hvo
          · rw [cv_bind_ne _ _ hcne, Option.some.inj ((lookup_cv hF hc).symm.trans hx)]
          · rw [cv_bind_self] at ha'; rw [← ha']; exact hvo
        · cases hM
      · obtain ⟨n, hn⟩ := evalPrimOp_imm (Or.inl ⟨_, rfl⟩) he
        exact step_fresh0 hF hE hJ hM (fun e => absurd e (by decide))
          (kone_imm (by rw [cv_bind_self]; exact hn)) hv
      · obtain ⟨n, hn⟩ := evalPrimOp_imm (Or.inr ⟨_, rfl⟩) he
        exact step_fresh0 hF hE hJ hM (fun e => absurd e (by decide))
          (kone_imm (by rw [cv_bind_self]; exact hn)) hv
      · rename_i _ _ hcp hpo
        have hn : ∀ a, v ≠ .ptr a := by
          rcases evalPrimOp_nonptr he with rfl | ⟨i, rfl⟩ | hn
          · obtain ⟨x, hx, -⟩ := mapM_to_single (hm.trans (congrArg some (evalPrimOp_copy he)))
            exact absurd hx (hcp x rfl)
          · obtain ⟨a, o, hav, -, -⟩ := evalPrimOp_proj he
            obtain ⟨x, hx, -⟩ := mapM_to_single (hm.trans (congrArg some hav))
            exact absurd hx (hpo i x rfl)
          · exact hn
        exact step_fresh0 hF hE hJ hM (fun e => absurd e (by decide))
          (kone_nonptr hn (cv_bind_self _ _ _)) hv
    exact ⟨S', jpsO, key.1, hP, key.2.2, hS, hd, hc, hjc, hH⟩
  · cases hS

theorem oI_rcDec {F : OFr} {env : VarEnv} {jps : JPEnv} {h h' : Heap} {src : VarId} {n : Nat} {k : Code}
    {v : Val} (hI : oI sig P F env jps h (.rcDec src n k)) (hl : env.lookup? src = some v)
    (hD : heapRcDec h v n = some h') : oI sig P F env jps h' k := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  simp only [okCode, Bool.and_eq_true] at hS
  simp only [decOK, Bool.and_eq_true] at hd
  obtain ⟨hu, hS⟩ := hS
  split at hS
  · rename_i S' hT
    obtain ⟨hF', hPR, e1, e2, hle, -⟩ := take_step hF hT hl hD
    obtain ⟨-, hJ'⟩ := take_rel e1 e2 hle (fun _ _ _ _ _ h => h) hF.2.2.2.1 (envRel_idA _ env) hJ
    exact ⟨S', jpsO, hF', pres_trans hP hPR (fun _ h => h), hJ', hS, hd.2, hc, hjc,
      hself_rcDec hH (usable_wf hF hu hl) hD⟩
  · cases hS

theorem oI_guard {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {g : GuardCond} {f r : Code}
    (hI : oI sig P F env jps h (.guard g f r)) :
    (evalGuard g env h = some true → oI sig P F env jps h f) ∧
      (evalGuard g env h = some false → oI sig P F env jps h r) := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  simp only [okCode, decOK, callsIn, Bool.and_eq_true] at hS hd hc
  exact ⟨fun _ => ⟨S, jpsO, hF, hP, hJ, hS.1.2, hd.1, hc.1, hjc, hH⟩,
    fun _ => ⟨S, jpsO, hF, hP, hJ, hS.2, hd.2, hc.2, hjc, hH⟩⟩

end LeanNative.Proofs.Passes.InlOwn
