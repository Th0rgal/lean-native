import LeanNative.Proofs.Passes.UnboxSimAlloc
import LeanNative.Proofs.Passes.PerceusRC

/-!
# UnboxScalarTuple: the simulation theorem (`LeanNative.Proofs.Passes.UnboxSim`)

`unbox_sim`: every reference derivation `OmniEval progR envR jpsR hR c Q` is simulated by the
optimized program `progO` (the module after `runModule`) running `unboxCode u c` from any
state satisfying `SimInv`, with postcondition `Lift n₀ ρ Q`. The hypotheses on the oracle are
explicit: `ExtRename n₀ progO` (address-insensitive) and `ExtNorm progO` (normalizing).
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm

theorem altBinders_unboxAlt (u : UnboxEnv) : ∀ a : Alt Code, altBinders (unboxAlt u a) = altBinders a
  | .ctorAlt _ _ _ _ => rfl
  | .litAlt _ _ => rfl

theorem foldl_erase_params (u : UnboxEnv) (ps : List Param) :
    ps.foldl (fun acc p => acc.erase p.id) u = (ps.map (·.id)).foldl UnboxEnv.erase u := by
  rw [List.foldl_map]

theorem dst_filter {D : List VarId} {dst : VarId} {k : Code} {pre : VarId → Bool}
    (hU : ∀ x ∈ D, (pre x || if dst == x then false else k.usesVar x) = false) :
    ∀ x ∈ D.filter (· != dst), k.usesVar x = false := by
  intro x hx
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  have := hU x h1
  simp only [bne_iff_ne, ne_eq] at h2
  simp only [Bool.or_eq_false_iff, beq_iff_eq, Ne.symm h2, ↓reduceIte] at this
  exact this.2

theorem unbox_sim {n₀ : Nat} {progR progO : ProgEnv} (hDecls : progO.decls = progR.decls.map runDecl)
    (hExtEq : progO.extCall = progR.extCall) (hX : ExtRename n₀ progO) (hXN : ExtNorm progO)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR envR jpsR hR c Q) : SimGoal n₀ progO envR jpsR hR c Q := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, -⟩
    simp only [unboxCode] at hU ⊢
    have hx : x ∉ D := fun hm => by have := hU x hm; simp [Code.usesVar] at this
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE hx hl
    exact .ret hlw ((valWellFormed_rel H hv).trans hw) ⟨ρ, aext_refl ρ, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    refine .letLit (ih _ ρ _ _ jpsO hO ⟨H, envRel_bind dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE,
      ?_, ufacts_bind dst _ hF, hJ, bind_norm hNe (evalLit_norm lit), hNh, hNj⟩)
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp only [Code.usesVar, beq_iff_eq, Ne.symm h2, ↓reduceIte] at this
    exact this
  | letOp hm he _ ih => exact sim_letOp hm he ih
  | alloc hm hs ha _ ih => exact sim_alloc hX hm hs ha ih
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    have hslot : slot ∉ D := fun hD => by have := hU slot hD; simp [Code.usesVar] at this
    have hobjs : ∀ y ∈ objs, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscs : ∀ p ∈ scalars, p.1 ∉ D := fun p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE hslot hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hobjs hm
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_rel H hsv hvs ha
    obtain ⟨hvn, hHn⟩ := heapReuse_norm hNh (mapM_norm hNe hm') ha'
    obtain ⟨a, rfl, hcell, hwf⟩ := heapReuse_cell ha
    have hF' := ufacts_bindTuple (dst := dst) (tag := tag) (objs := objs) (scs := scalars)
      (ufacts_clear (ufacts_erase slot hF (fun _ _ => rfl)) h') a
      (fun a o h => ⟨o, h, rfl, rfl, rfl⟩) hm hs hcell rfl rfl rfl hwf
    refine .reuse hsl' hm' (scalars_rel hE hscs hs) ha' (OmniEval.mono (ih _ ρ' _ _ jpsO hO'
      ⟨H', envRel_bind dst hv (envRel_mono hext (fun _ hm => hm) hE), ?_, hF', ujpsRel_mono hext hJ,
        bind_norm hNe hvn, hHn, hNj⟩) (fun _ _ hq => lift_mono hext hq))
    intro x hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp only [Code.usesVar, Bool.or_eq_false_iff, beq_iff_eq, Ne.symm h2, ↓reduceIte] at this
    exact this.2
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE hsrc hl
    obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H hv hi
    exact .rcInc hl' hi' (ih u ρ D envO jpsO hO' ⟨H', hE, fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2,
      ufacts_heap hF (heapRcInc_keep hi), hJ, hNe, heapRcInc_norm hNh hi', hNj⟩)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    by_cases hn : (n == 0) = true
    · simp only [hn, ↓reduceIte] at hU ⊢
      simp only [beq_iff_eq] at hn
      subst hn
      have := PerceusRC.heapRcDec_zero hi
      subst this
      exact ih u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hU ⊢
      have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
      obtain ⟨w, hl', hv⟩ := envRel_lookup hE hsrc hl
      obtain ⟨hO', hi', H'⟩ := heapRcDec_rel H hv hi
      exact .rcDec hl' hi' (ih _ ρ D envO jpsO hO' ⟨H', hE, fun x hx => by
        have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2,
        ufacts_clear (ufacts_erase src hF (fun _ _ => rfl)) h', hJ, hNe, heapRcDec_norm hNh hi', hNj⟩)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    have hcN : EnvNorm cO := bindParamList_norm (mapM_norm hNe hm')
      (fun _ h => absurd h List.not_mem_nil) hb'
    have hbody := ihb {} ρ _ cO [] hO ⟨H, hEc, fun x hx => by simp at hx, ufacts_empty _ _, trivial,
      hcN, hNh, by simp [JpsNorm]⟩
    have hpost := OmniEval.norm_post hXN hbody hcN (by simp [JpsNorm]) hNh
    refine .callInternal (d := runDecl d) hm' (by rw [hDecls]; exact find_runDecl hf) hb' hpost ?_
    rintro w hMid ⟨⟨ρ', hext, v, hR', hq, hv, H'⟩, hwn, hHn⟩
    refine OmniEval.mono (ihk v hR' hq _ ρ' _ _ jpsO hMid ⟨H', envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE),
      dst_filter (pre := fun x => args.contains x) (fun x hx => by have := hU x hx; simpa only [Code.usesVar] using this),
      ufacts_clear (ufacts_erase_list args (ufacts_bind dst v hF) (fun _ _ => rfl)) hR',
      ujpsRel_mono hext hJ, bind_norm hNe hwn, hHn, hNj⟩) (fun _ _ hq => lift_mono hext hq)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    have hxO := hX fn argVals ws h hO ρ Qmid (by rw [hExtEq]; exact hx) H hvs
    refine .callExtern hm' (by rw [hDecls]; exact find_runDecl_none hf)
      (hXN _ _ _ _ hxO (mapM_norm hNe hm') hNh) ?_
    rintro w hMid ⟨⟨ρ', hext, v, hR', hq, hv, H'⟩, hwn, hHn⟩
    refine OmniEval.mono (ihk v hR' hq _ ρ' _ _ jpsO hMid ⟨H', envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE),
      dst_filter (pre := fun x => args.contains x) (fun x hx => by have := hU x hx; simpa only [Code.usesVar] using this),
      ufacts_clear (ufacts_erase_list args (ufacts_bind dst v hF) (fun _ _ => rfl)) hR',
      ujpsRel_mono hext hJ, bind_norm hNe hwn, hHn, hNj⟩) (fun _ _ hq => lift_mono hext hq)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    have hsc : scrut ∉ D := fun hD => by
      have := hU scrut hD; unfold Code.usesVar at this; simp at this
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE hsc hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_rel_agree (dO := unboxOpt u default?) H hE hsv
      (fun a a' => a' = unboxAlt u a ∧ a' ∈ unboxAltList u alts)
      (fun c c' => c' = unboxCode u c ∧ default? = some c)
      (altsRel_unbox u _ alts (fun a ha => by rw [unboxAltList_eq]; exact List.mem_map_of_mem ha))
      (fun c hc => ⟨unboxCode u c, by simp [hc, unboxOpt], rfl, hc⟩) hmc
    have hEn := matchCases_norm hNe hNh hmc'
    rcases hor with ⟨a, a', -, ⟨rfl, hmem⟩, rfl, rfl, hE', hag⟩ | ⟨⟨rfl, hd⟩, hE', rfl⟩
    · rw [altBody_unboxAlt] at hmc'
      refine .cases hl' hmc' (ih _ ρ _ envO' jpsO hO ⟨H, hE', ?_,
        ufacts_erase_list _ hF (fun y hy => hag y (by simpa using hy)), hJ, hEn, hNh, hNj⟩)
      intro x hx
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      have := hU x h1
      unfold Code.usesVar at this
      simp only [Bool.or_eq_false_iff] at this
      have := usesVarAlt_body (usesVarAltList_mem this.1.2 hmem)
        (by rw [altBinders_unboxAlt]; exact h2)
      rwa [altBody_unboxAlt] at this
    · refine .cases hl' hmc' (ih u ρ D envO' jpsO hO ⟨H, hE', ?_, hF, hJ, hEn, hNh, hNj⟩)
      intro x hx
      have := hU x hx
      unfold Code.usesVar at this
      simp only [Bool.or_eq_false_iff, hd, unboxOpt] at this
      exact this.2
  | @jp env jps h id params body k Q _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    refine .jp (ih u ρ D envO _ hO ⟨H, hE, fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2,
      hF, ⟨?_, ujpsRel_filter id hJ⟩, hNe, hNh, ⟨⟨hNe, hNj⟩, jpsNorm_filter _ hNj⟩⟩)
    simp only [UJPRel]
    refine ⟨trivial, trivial, hJ, D, _, hE, fun x hx hn => ?_, rfl, rfl, fun f hf => ?_⟩
    · have := hU x hx
      have hn' : params.any (·.id == x) = false := by
        simpa [List.contains_map] using hn
      simp only [Code.usesVar, hn', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at this
      exact this.1
    · simp only at hf
      rw [foldl_erase_params] at hf
      obtain ⟨h1, h2, h3⟩ := mem_foldl_erase_box _ hf
      exact ⟨hF.1 f h1, by simpa using h2, by simpa using h3⟩
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, hf', hrel⟩ := ujpsRel_find id hJ hf
    have hrel0 := hrel
    simp only [UJPRel] at hrel
    obtain ⟨rfl, rfl, hJc, Dc, uB, hEc, hUc, rfl, hlt, hbf⟩ := hrel
    obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hEc hb
    have hen := jpsNorm_find hNj hf'
    simp only [JPEntryNorm] at hen
    refine .jmp hm' hf' hb' (ih uB ρ _ envO' _ hO ⟨H, hE', fun x hx => ?_, ⟨fun f hf => ?_, ?_⟩,
      ⟨hrel0, ujpsRel_filter id hJc⟩, bindParamList_norm (mapM_norm hNe hm') hen.1 hb', hNh,
      ⟨⟨hen.1, hen.2⟩, jpsNorm_filter _ hen.2⟩⟩)
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      exact hUc x h1 h2
    · obtain ⟨hbx, h1, h2⟩ := hbf f hf
      exact boxFact_congr hbx (bindParamList_lookup_notin hb h1) (bindParamList_lookup_notin hb h2)
    · intro f hf; rw [hlt] at hf; simp at hf
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    have hrv : ∀ x ∈ cond.readVars, x ∉ D := fun x hx hD => by
      have := hU x hD; simp [Code.usesVar, hx] at this
    refine .guardTrue ((evalGuard_rel H hE cond hrv).trans hg) (ih u ρ D envO jpsO hO
      ⟨H, hE, fun x hx => ?_, hF, hJ, hNe, hNh, hNj⟩)
    have := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at this
    exact this.1.2
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    rintro u ρ D envO jpsO hO ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩
    simp only [unboxCode] at hU ⊢
    have hrv : ∀ x ∈ cond.readVars, x ∉ D := fun x hx hD => by
      have := hU x hD; simp [Code.usesVar, hx] at this
    refine .guardFalse ((evalGuard_rel H hE cond hrv).trans hg) (ih u ρ D envO jpsO hO
      ⟨H, hE, fun x hx => ?_, hF, hJ, hNe, hNh, hNj⟩)
    have := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at this
    exact this.2

end LeanNative.Proofs.Passes.UnboxSim
