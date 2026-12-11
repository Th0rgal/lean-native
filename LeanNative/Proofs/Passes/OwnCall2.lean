import LeanNative.Proofs.Passes.OwnCall1

/-!
# Calls: back in the caller (`LeanNative.Proofs.Passes.OwnCall2`)

`after_call` re-establishes every hypothesis of the caller's continuation once the callee (or an
external function) returned `v` in `hR'` with the callee postcondition for the credit the caller
lent, and the renaming grew to `ρ'` without changing the caller's reachable addresses.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

theorem optValRel_transfer {ρ ρ' : AMap} {P : Addr → Prop} {o1 o2 : Option Val} (h : OptValRel ρ o1 o2)
    (hP : ∀ v, o1 = some v → ∀ a, v = .ptr a → P a) (hag : ∀ a b, P a → ρ a = some b → ρ' a = some b) :
    OptValRel ρ' o1 o2 := by
  cases o1 with
  | none => cases o2 <;> simp_all [OptValRel]
  | some v =>
    cases o2 with
    | none => simp [OptValRel] at h
    | some w =>
      simp only [OptValRel] at h ⊢
      cases v with
      | ptr a =>
        obtain ⟨b, hb, rfl⟩ := h
        exact ⟨b, hag a b (hP _ rfl a rfl) hb, rfl⟩
      | _ => exact h

/-- **The caller's continuation after a call.** -/
theorem after_call {sig : Sig} {rt rt' : Bool} {S S1 S2 : OSt} {R : List Val} {env envO : VarEnv}
    {h h₀ hR' : Heap} {jps jpsO : List JPEntry} {ρ₀ ρr ρ ρ' : AMap} {dst : VarId} {v w : Val}
    (hF : FInv S R env h) (hF1 : FInv S1 R env h) (hTL : TokLe S1.2.1 S.2.1) (e11 : S1.1 = S.1)
    (e12 : S1.2.2 = S.2.2) (hf : fresh S1 dst (if rt' then (0, 1, 0) else (1, 0, 0)) = some S2)
    (hP : Pres R h₀ h) (h0 : AExt ρ₀ ρ) (hr : RangeSub ρr ρ) (hd : ∀ a b, ρ₀ a = some b → Reach R h a)
    (hE : EnvRel ρ (deadOf S) env envO) (hIR : InRange ρ envO) (hJR : JsInR ρ jpsO)
    (hJ : OJpsRel sig rt ρ S env S S.2.2 jps jpsO)
    (hag : ∀ a b, Reach (R ++ FT S1.2.1 env) h a → ρ a = some b → ρ' a = some b) (hRS : RangeSub ρ ρ')
    (hpost : OPost rt' (R ++ FT S1.2.1 env) h v hR') (hv : ValRel ρ' v w) :
    FInv S2 R (env.bind dst v) hR' ∧ Pres R h₀ hR' ∧ AExt ρ₀ ρ' ∧ RangeSub ρr ρ' ∧
      (∀ a b, ρ₀ a = some b → Reach R hR' a) ∧ EnvRel ρ' (deadOf S2) (env.bind dst v) (envO.bind dst w) ∧
      InRange ρ' (envO.bind dst w) ∧ JsInR ρ' jpsO ∧
      OJpsRel sig rt ρ' S2 (env.bind dst v) S2 S2.2.2 jps jpsO := by
  obtain ⟨hI', hPres, hSh, hrt, hnrt⟩ := hpost
  have hPR : Pres R h hR' := fun c hc => hPres c (reach_append_left hc)
  have hK1 := hF1.2.2.2.2.2.2
  have hF1' : FInv S1 R env hR' := ⟨hF1.1, hF1.2.1, hF1.2.2.1, hF1.2.2.2.1,
    rcInv_sub hI' (fun a => by simp only [pc_append]; omega), hSh,
    kindL_transport hK1 hPres (fun _ he => he) hK1⟩
  obtain ⟨hdn, hS2⟩ := fresh_eq hf
  have hdS : lk S.1 dst = none := e11 ▸ hdn
  have hne : ∀ x, lk S.1 x ≠ none → x ≠ dst := fun x hx he => hx (he ▸ hdS)
  have hF2 : FInv S2 R (env.bind dst v) hR' := by
    cases rt'
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf
      refine finv_fresh hF1' hf (fun e => by simp at e) ⟨fun e => by rcases e with e | e <;> simp at e,
        fun _ => by rw [cv_bind_self]; exact hnrt rfl, fun e => by simp at e, fun e => by simp at e⟩
        (rcInv_sub hI' (fun a => by simp only [pc_append, List.replicate]; omega))
    · simp only [↓reduceIte] at hf
      exact finv_fresh hF1' hf (fun e => by simp at e) (kone_nonptr (hrt rfl) (cv_bind_self _ _ _))
        (rcInv_sub hI' (fun a => by simp only [pc_append, List.replicate, List.nil_append]; omega))
  have hU : ∀ x, varU S2 x = true → x ≠ dst → varU S x = true := fun x hx hn => by
    rw [varU_fresh hF1.1 hf hn] at hx
    unfold varU at hx ⊢
    rw [e11] at hx
    split at hx
    · exact usableL_mono hTL hx
    · cases hx
  have hreach : ∀ x v0, varU S2 x = true → x ≠ dst → env.lookup? x = some v0 → ∀ a, v0 = .ptr a →
      Reach (R ++ FT S1.2.1 env) h a := fun x v0 hx hn hl a ha => by
    rw [varU_fresh hF1.1 hf hn] at hx
    unfold varU at hx
    split at hx
    · rename_i c hc
      have hcv : cv env c = .ptr a := by
        rw [← ha]; exact Option.some.inj ((lookup_cv hF1 hc).symm.trans hl)
      exact usable_reach' hK1 hx a hcv
    · cases hx
  have hOl : Older S S2 :=
    older_trans ⟨⟨[], by rw [e11, List.nil_append]⟩, [], S1.2.1, rfl, shp_symm (shp_of_tokLe hTL)⟩
      (older_fresh hf)
  refine ⟨hF2, pres_trans hP hPR (fun _ ha => ha),
    fun a b hab => hag a b (reach_append_left (hd a b hab)) (h0 a b hab), rangeSub_trans hr hRS,
    fun a b hab => reach_transport hPR (fun _ ha => ha) (hd a b hab), fun y hy => ?_,
    inRange_bind (inRange_mono hRS hIR) dst hv, jsInR_mono hRS hJR, ?_⟩
  · rw [lookup_bind, lookup_bind]
    by_cases hyd : y = dst
    · subst hyd; simpa [OptValRel] using hv
    · simp only [hyd, ↓reduceIte]
      cases hl : lk S2.1 y with
      | none =>
        have hl0 : lk S.1 y = none := by rw [← e11, ← lk_fresh_ne hf hyd]; exact hl
        refine optValRel_transfer (hE y (not_dead_of_unbound hl0)) (P := fun _ => False)
          (fun v0 hv0 => by rw [hF.2.2.2.1 y hl0] at hv0; cases hv0) (fun _ _ f => f.elim)
      | some c =>
        have hu2 : varU S2 y = true := varU_of_not_dead hy (by rw [hl]; simp)
        exact optValRel_transfer (hE y (not_dead_of_usable (hU y hu2 hyd)))
          (fun v0 hv0 => hreach y v0 hu2 hyd hv0) hag
  · have e2 : S2.2.2 = S.2.2 := by rw [hS2]; exact e12
    rw [e2]
    refine ojps_transfer hOl (fun x hx => ?_) (fun x hx hu => hU x hu (hne x hx))
      (fun x v0 w0 hx hu hl hv0 => ?_) hJ
    · rw [lookup_bind]; simp [hne x hx]
    · cases v0 with
      | ptr a =>
        obtain ⟨b, hb, rfl⟩ := hv0
        exact ⟨b, hag a b (hreach x _ hu (hne x hx) hl a rfl) hb, rfl⟩
      | _ => exact hv0

end LeanNative.Proofs.Passes.Own
