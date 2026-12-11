import LeanNative.Proofs.Passes.OwnJmp3

/-!
# The `jmp` case of `perceus_osim` (`LeanNative.Proofs.Passes.OwnJmp4`)

The body runs under the credit `R ++ L` from the current heap; its postcondition gives back the
caller's `OPost` (`opost_credit`). The captured environments are related on the defining
variables usable at the jump, which covers every variable usable in the body (`finv_body`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-- A callee or body run under a larger credit from a later heap gives the caller's postcondition. -/
theorem opost_credit {rt : Bool} {R L : List Val} {h₀ h h' : Heap} {v : Val} (hP : Pres R h₀ h)
    (hp : OPost rt (R ++ L) h v h') : OPost rt R h₀ v h' :=
  ⟨rcInv_sub hp.1 (fun a => by simp only [pc_append]; omega),
    pres_trans hP (fun c hc => hp.2.1 c (reach_append_left hc)) (fun _ ha => ha), hp.2.2.1, hp.2.2.2.1,
    hp.2.2.2.2⟩

theorem osim_jmp {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {id : JoinPointId} {args : List VarId} {argVals : List Val} {params : List Param} {capEnv : VarEnv}
    {capJps : List JPEntry} {body : Code} {env' : VarEnv} {Q : Val → Heap → Prop}
    (hm : args.mapM env.lookup? = some argVals)
    (hf : jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body))
    (hb : bindParamList params argVals capEnv = some env')
    (ih : decOK body = true → OMotive progO sig rt env'
      (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q) :
    OMotive progO sig rt env jps h (.jmp id args) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨hu, hS⟩ := hS
  split at hS
  · rename_i a need ps rel hfs
    simp only [Bool.and_eq_true] at hS
    obtain ⟨-, hS⟩ := hS
    split at hS
    · rename_i S1 hpay
      simp only [Bool.and_eq_true] at hS
      obtain ⟨hbj, hneed⟩ := hS
      obtain ⟨je, eO, hjf, hof, hrel⟩ := ojps_find id hJ hf
      rw [hfs, Option.some.injEq] at hjf
      subst hjf
      cases eO with
      | mk i' ps' capO cjO bO =>
      simp only [OJPRel] at hrel
      obtain ⟨h1, h2, h3, h4, Sd, ov', hn, hr', ⟨Sb, hbp, hokb⟩, hdk, rfl, hW, hOl, hcap, hun, hrelv, hJn⟩ :=
        hrel
      subst h1; subst h2; subst h3; subst h4; subst hn
      obtain ⟨L, hFb, hUb⟩ := finv_body hF hpay hm hbj hneed hW hOl hcap (fun x hx => (hun x hx).1) hbp hb
      obtain ⟨hb1, hb2, hb3, -, -, hfr⟩ := bindParams_spec (swf_restrict hW _ _) hbp
      -- the optimized arguments and captured environment
      obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y hy => not_dead_of_usable (List.all_eq_true.mp hu y hy)) hm
      have hEc : EnvRel ρ ((Sd.1.filter (fun e => !varU S e.1)).map (·.1)) capEnv capO := by
        intro x hx
        cases hc : lk Sd.1 x with
        | none => rw [(hun x hc).1, (hun x hc).2]; trivial
        | some c =>
          refine hrelv x c hc ?_
          cases hux : varU S x
          · exact absurd (List.mem_map.mpr ⟨(x, c), List.mem_filter.mpr ⟨mem_of_lk hc, by simp [hux]⟩, rfl⟩) hx
          · rfl
      obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hEc hb
      have hnotp : ∀ x, lk Sd.1 x ≠ none → x ∉ ps'.map (·.id) := fun x hx hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hx (hfr p hp)
      have hEnv : ∀ x, lk Sd.1 x ≠ none → env'.lookup? x = env.lookup? x := fun x hx => by
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hx
        rw [bpl_notin hb (hnotp x hx), hcap x c hc]
      have hDead : ∀ x, x ∈ ((Sd.1.filter (fun e => !varU S e.1)).map (·.1)).filter
          (fun x => !(ps'.map (·.id)).contains x) → x ∈ deadOf Sb := fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
        obtain ⟨he1, he2⟩ := List.mem_filter.mp he
        have hb0 : lk Sd.1 e.1 ≠ none := lk_ne_none_of_mem he1
        refine mem_dead.mpr ⟨by rw [hb1]; exact lk_ne_none_append hb0 _, ?_⟩
        cases hv : varU Sb e.1
        · rfl
        · have := hUb e.1 hb0 hv; simp [this] at he2
      have hEb : EnvRel ρ (deadOf Sb) env' envO' := envRel_mono (aext_refl ρ) hDead hE'
      have hJO : JInR ρ (JPEntry.mk _ ps' capO cjO (perceusCode ov' body)) := jsInR_find hJR hof
      have hIRb : InRange ρ envO' := fun x b hx => by
        by_cases hxD : x ∈ ((Sd.1.filter (fun e => !varU S e.1)).map (·.1)).filter
            (fun x => !(ps'.map (·.id)).contains x)
        · have hxp : x ∉ ps'.map (·.id) := by
            have := (List.mem_filter.mp hxD).2; simpa using this
          rw [bpl_notin hb' hxp] at hx
          exact hJO.1 x b hx
        · exact inRange_of_rel hE' hxD hx
      have hOSb : Older Sd Sb := ⟨⟨_, hb1⟩, _, restrict Sd _, hb2, shp_symm (shp_restrict _ _)⟩
      have hU' : ∀ x, lk Sd.1 x ≠ none → varU Sb x = true → varU S x = true := hUb
      refine .jmp hm' hof hb' (OmniEval.mono (ih hdk (S := Sb) (R := R ++ L) (h₀ := h) (ρ₀ := ρ₀) (ρr := ρr)
        hFb (pres_refl (rcInv_sub hFb.2.2.2.2.1 (fun a => by simp only [pc_append]; omega))) h0 hr
        (fun a b hab => reach_append_left (hd a b hab)) H hEb hIRb ⟨hJO, jsInR_filter _ hJO.2⟩ ?_ hokb) ?_)
      · rw [hb3]
        refine ⟨⟨rfl, rfl, rfl, rfl, Sd, ov', rfl, hr', ⟨Sb, hbp, hokb⟩, hdk, rfl, hW, hOSb,
          fun x c hc => (hEnv x (by rw [hc]; simp)).symm ▸ hcap x c hc ▸ rfl, hun,
          fun x c hc hu => hrelv x c hc (hU' x (by rw [hc]; simp) hu), ?_⟩, ?_⟩
        · exact ojps_transfer (older_refl Sd) hEnv hU' (fun _ _ _ _ _ _ h => h) hJn
        · exact ojps_transfer hOSb hEnv hU' (fun _ _ _ _ _ _ h => h) (ojps_filter _ hJn)
      · rintro w hw ⟨ρ', hA, hRS, v, hR', ⟨hq, hpost⟩, hv, H'⟩
        exact ⟨ρ', hA, hRS, v, hR', ⟨hq, opost_credit hP hpost⟩, hv, H'⟩
    · cases hS
  · cases hS

end LeanNative.Proofs.Passes.Own
