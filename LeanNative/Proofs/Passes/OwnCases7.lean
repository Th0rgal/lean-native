import LeanNative.Proofs.Passes.OwnCases6

/-!
# The `cases` case of `perceus_osim`, continued (`LeanNative.Proofs.Passes.OwnCases7`)
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

theorem okAltList_mem {sig : Sig} {rt : Bool} {S : OSt} {sc : VarId} :
    ∀ {alts : List (Alt Code)}, okAltList sig rt S sc alts = true → ∀ a ∈ alts, okAlt sig rt S sc a = true
  | [], _, _, h => by cases h
  | b :: r, h, a, ha => by
    simp only [okAltList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact okAltList_mem h.2 a ha

/-- The binders of a checked alternative are fresh. -/
theorem okAlt_binders {sig : Sig} {rt : Bool} {S : OSt} {sc : VarId} (hW : SWF S) :
    ∀ {a : Alt Code}, okAlt sig rt S sc a = true → ∀ x ∈ altBinders a, lk S.1 x = none
  | .litAlt _ _, _, x, hx => by simp [altBinders] at hx
  | .ctorAlt _ ob sb _, h, x, hx => by
    simp only [okAlt] at h
    split at h
    · cases h
    · rename_i c hc
      split at h
      · cases h
      · rename_i S1 hb1
        split at h
        · cases h
        · rename_i S2 hb2
          obtain ⟨e1, -, -, hW1, -, hn1⟩ := bindFields_spec hW (hW.2.2.1 sc c hc) hb1
          obtain ⟨-, -, -, -, -, hn2⟩ := bindScalars_spec hW1 hb2
          simp only [altBinders, List.mem_append] at hx
          rcases hx with hx | hx
          · exact hn1 x hx
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
            have := hn2 q hq
            rw [e1] at this; exact lk_append_none this

theorem altBinders_perceusAlt (ov : List VarId) : ∀ a : Alt Code, altBinders (perceusAlt ov a) = altBinders a
  | .ctorAlt _ _ _ _ => rfl
  | .litAlt _ _ => rfl

/-- The reference branch: a static state checking it, the frame invariant, and the extension. -/
theorem branch_ref {sig : Sig} {rt : Bool} {S : OSt} {R : List Val} {env : VarEnv} {h : Heap}
    {sc : VarId} {sv : Val} {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {br : Code}
    (hF : FInv S R env h) (hA : okAltList sig rt S sc alts = true) (hD : okOpt sig rt S d = true)
    (hs : env.lookup? sc = some sv) (hM : matchCases sv h env alts d = some (env', br)) :
    ∃ S2, okCode sig rt S2 br = true ∧ FInv S2 R env' h ∧ ExtE S env S2 env' := by
  rcases matchCases_ref hM with ⟨rfl, rfl⟩ | ⟨a, ha, rfl, ⟨rfl, hemp⟩ | ⟨tag, ob, sb, body, a0, o, rfl, rfl, ho, hl1, hl2, rfl⟩⟩
  · exact ⟨S, by simpa [okOpt] using hD, hF, ⟨older_refl _, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩⟩
  · have hok := okAltList_mem hA a ha
    refine ⟨S, ?_, hF, ⟨older_refl _, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩⟩
    cases a with
    | litAlt _ _ => simpa [okAlt, altBody] using hok
    | ctorAlt tag ob sb body =>
      obtain ⟨rfl, rfl⟩ := hemp tag ob sb body rfl
      simp only [okAlt, altBody] at hok ⊢
      split at hok
      · cases hok
      · simpa [bindFields, bindScalars] using hok
  · have hok := okAltList_mem hA _ ha
    simp only [okAlt] at hok
    split at hok
    · cases hok
    · rename_i c hc
      split at hok
      · cases hok
      · rename_i S1 hb1
        split at hok
        · cases hok
        · rename_i S2 hb2
          have hck := hF.1.2.2.1 sc c hc
          have hca : cv env c = .ptr a0 := by
            have := (lookup_cv hF hc).symm.trans hs; exact Option.some.inj this
          have hF1 := finv_bindFields ho hF hb1 hl1 hck hca (fun _ hv => hv)
          have hF2 := finv_bindScalars (vs := o.scalars.map fun (s, bv) => Val.word s (s.clamp bv)) hF1 hb2
            (by simpa using hl2) (fun v hv a => by
              obtain ⟨⟨s, bv⟩, -, rfl⟩ := List.mem_map.mp hv; simp)
          refine ⟨S2, hok, hF2, extE_trans (extE_bindFields hF.1 hck hb1 env o.objs).1
            (extE_bindScalars hF1.1 hb2 _ _).1⟩

theorem inRange_of_rel {ρ : AMap} {D : List VarId} {envR envO : VarEnv} (hE : EnvRel ρ D envR envO)
    {x : VarId} (hx : x ∉ D) {b : Addr} (hb : envO.lookup? x = some (.ptr b)) : ∃ a, ρ a = some b := by
  have := hE x hx
  rw [hb] at this
  revert this
  cases envR.lookup? x with
  | none => exact fun h => h.elim
  | some v =>
    intro hv
    rcases valRel_cases hv with ⟨a, b', rfl, e, hab⟩ | ⟨rfl, hn⟩
    · cases e; exact ⟨a, hab⟩
    · exact absurd rfl (hn b)

/-- The optimized branch environment stays in the range of the renaming. -/
theorem inRange_matchCases {ρ : AMap} {hO : Heap} {envO envO' envR' : VarEnv} {sO : Val}
    {alts' : List (Alt Code)} {dO : Option Code} {br' : Code} {D : List VarId}
    (hIR : InRange ρ envO) (hM : matchCases sO hO envO alts' dO = some (envO', br'))
    (hE : EnvRel ρ D envR' envO') (hB : ∀ a ∈ alts', ∀ x ∈ altBinders a, x ∉ D) : InRange ρ envO' := by
  intro x b hx
  by_cases hxD : x ∈ D
  · rcases matchCases_ref hM with ⟨-, rfl⟩ | ⟨a, ha, -, ⟨rfl, -⟩ | ⟨tag, ob, sb, body, a0, o, rfl, -, -, -, -, rfl⟩⟩
    · exact hIR x b hx
    · exact hIR x b hx
    · have hnb : x ∉ ob ++ sb.map Prod.fst := fun hm => hB _ ha x hm hxD
      simp only [List.mem_append, not_or] at hnb
      unfold fieldEnv at hx
      rw [lookup_foldl_agree hnb.2, lookup_foldl_agree hnb.1] at hx
      exact hIR x b hx
  · exact inRange_of_rel hE hxD hx

/-! ## The `cases` case -/

theorem osim_cases {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {scrut : VarId} {alts : List (Alt Code)} {d : Option Code} {sv : Val} {env' : VarEnv} {br : Code}
    {Q : Val → Heap → Prop} (hs : env.lookup? scrut = some sv)
    (hm : matchCases sv h env alts d = some (env', br)) (ih : OMotive progO sig rt env' jps h br Q) :
    OMotive progO sig rt env jps h (.cases scrut alts d) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨⟨hu, hA⟩, hD⟩ := hS
  obtain ⟨S2, hS2, hF2, hX⟩ := branch_ref hF hA hD hs hm
  obtain ⟨sw, hs', hsv⟩ := envRel_lookup hE (not_dead_of_usable hu) hs
  obtain ⟨envO', br', hmc', hor⟩ := matchCases_rel H hE hsv
    (fun a a' => a' = perceusAlt ov a ∧ a ∈ alts)
    (fun c c' => c' = perceusCode ov c ∧ d = some c)
    (dO := perceusOpt ov d) (altsRel_perceus ov alts)
    (fun c hc => ⟨perceusCode ov c, by rw [hc]; rfl, rfl, hc⟩) hm
  have hB : ∀ a' ∈ perceusAltList ov alts, ∀ x ∈ altBinders a', x ∉ deadOf S := by
    intro a' ha' x hx
    rw [perceusAltList_eq] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rw [altBinders_perceusAlt] at hx
    exact not_dead_of_unbound (okAlt_binders hF.1 (okAltList_mem hA a ha) x hx)
  have hsub : ∀ (D' : List VarId), (∀ x ∈ D', x ∈ deadOf S) → EnvRel ρ D' env' envO' →
      EnvRel ρ (deadOf S2) env' envO' ∧ InRange ρ envO' := fun D' hD' hE' =>
    ⟨envRel_mono (aext_refl ρ) (fun x hx => dead_extE hX (hD' x hx)) hE',
      inRange_matchCases hIR hmc' hE' (fun a ha x hx hxD => hB a ha x hx (hD' x hxD))⟩
  refine .cases hs' hmc' ?_
  rcases hor with ⟨a, a', -, ⟨rfl, hmem⟩, rfl, rfl, hE'⟩ | ⟨⟨rfl, -⟩, hE'⟩
  · rw [altBody_perceusAlt]
    obtain ⟨hE2, hIR2⟩ := hsub _ (fun x hx => (List.mem_filter.mp hx).1) hE'
    exact ih hF2 hP h0 hr hd H hE2 hIR2 hJR (ojps_extE hX hJ) hS2
  · obtain ⟨hE2, hIR2⟩ := hsub _ (fun _ hx => hx) hE'
    exact ih hF2 hP h0 hr hd H hE2 hIR2 hJR (ojps_extE hX hJ) hS2

end LeanNative.Proofs.Passes.Own
