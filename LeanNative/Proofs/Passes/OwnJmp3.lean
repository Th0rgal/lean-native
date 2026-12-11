import LeanNative.Proofs.Passes.OwnJmp2

/-!
# The body's frame invariant at a jump, continued (`LeanNative.Proofs.Passes.OwnJmp3`)
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-- **The body's frame invariant at a jump.** The credit grows by `L`, the jumping frame's tokens
    the body does not receive; usability in the body implies usability at the jump. -/
theorem finv_body {S S1 Sd Sb : OSt} {R : List Val} {env capR env' : VarEnv} {h : Heap}
    {ps : List Param} {args : List VarId} {vs : List Val} {rel : List VarId} {J : List JEnt}
    (hF : FInv S R env h) (hpay : payArgs S ps args = some S1) (hm : args.mapM env.lookup? = some vs)
    (hbj : argsBorrowJmp S1 rel ps args = true)
    (hneed : (needOf Sd rel).all (fun e => decide (e.2 ≤ tokOf S1 e.1)) = true)
    (hW : SWF Sd) (hO : Older Sd S)
    (hcap : ∀ x c, lk Sd.1 x = some c → capR.lookup? x = env.lookup? x)
    (hun : ∀ x, lk Sd.1 x = none → capR.lookup? x = none)
    (hbp : bindParams (Sd.1, restrict Sd rel, J) ps = some Sb)
    (hbl : bindParamList ps vs capR = some env') :
    ∃ L, FInv Sb (R ++ L) env' h ∧ ∀ x, lk Sd.1 x ≠ none → varU Sb x = true → varU S x = true := by
  have hF' := hF
  obtain ⟨hW0, hN, hC, hU, hI, hS, hK⟩ := hF
  obtain ⟨e11, -, hW1, hTL, hpc, hobj, hnp⟩ := payArgs_spec hW0 hK hC hpay hm
  obtain ⟨hb1, hb2, -, hWb, hnd, hfr⟩ := bindParams_spec (swf_restrict hW rel J) hbp
  obtain ⟨⟨P, hP⟩, P0, I0, hS0, hshp⟩ := hO
  obtain ⟨P1, I1, hS1, -, hI1⟩ := tokLe_split (hS0 ▸ hTL)
  have hshp1 : Shp Sd.2.1 I1 := shp_trans hshp (shp_symm (shp_of_tokLe hI1))
  have hn1 : (keys (P1 ++ I1)).Nodup := hS1 ▸ hW1.1
  have hnI1 : (keys I1).Nodup := by rw [keys_append] at hn1; exact (List.nodup_append.mp hn1).2.1
  have hkI1 : keys I1 = keys Sd.2.1 := (keys_shp hshp1).symm
  have hkR : keys (restrict Sd rel) = keys Sd.2.1 := keys_shp (shp_restrict Sd.2.1 rel)
  have hTR : TokLe (restrict Sd rel) I1 := tokLe_restrict_need rel hshp1 hnI1 (fun e he hr ht => by
    have hr' : e.1 ∈ rel := by simpa using hr
    have hmem : (e.1, e.2.1) ∈ needOf Sd rel := List.mem_filterMap.mpr ⟨e, he, by simp [hr', ht]⟩
    have hle := of_decide_eq_true (List.all_eq_true.mp hneed _ hmem)
    have hk : e.1 ∈ keys I1 := by rw [hkI1]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    obtain ⟨⟨t, i⟩, hl⟩ := lk_some_of_mem_keys hk
    refine ⟨t, i, hl, ?_⟩
    have : tokOf S1 e.1 = t := by unfold tokOf; rw [hS1, lk_suffix hn1 hl]
    simpa [this] using hle)
  have hnotp : ∀ x, lk Sd.1 x ≠ none → x ∉ ps.map (·.id) := fun x hx hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hx (hfr p hp)
  have hlkS : ∀ x c, lk Sd.1 x = some c → lk S.1 x = some c := fun x c hx => by
    rw [hP]; exact lk_suffix (hP ▸ hN) hx
  have hcv : ∀ c ∈ keys Sd.2.1, cv env c = cv env' c := fun c hc => by
    have hcc := hW.2.1 c hc
    unfold cv; rw [bpl_notin hbl (hnotp c (by rw [hcc]; simp)), hcap c c hcc]
  have hcvR : ∀ c ∈ keys (restrict Sd rel), cv env c = cv env' c := fun c hc => hcv c (hkR ▸ hc)
  have hvp : ∀ p v, (p, v) ∈ ps.zip vs → cv env' p.id = v := fun p v hpv => by
    unfold cv; rw [bpl_mem hbl hnd p v hpv]; rfl
  have hKS1 : KindL R h env S1.2.1 := kindL_tokLe hTL hK
  have hRR : RcInv h R := rcInv_sub hI (fun a => by rw [pc_append]; omega)
  refine ⟨FT P1 env ++ FTD env (restrict Sd rel) I1, ⟨hWb, ?_, ?_, ?_, ?_, hS, ?_⟩, ?_⟩
  · -- distinct variables
    rw [hb1, keys_append, List.nodup_append]
    rw [hP, keys_append, List.nodup_append] at hN
    refine ⟨by simp only [keys, List.map_reverse, List.map_map]; exact (List.reverse_perm _).nodup_iff.mpr hnd, hN.2.1,
      fun a ha b hb hab => ?_⟩
    have hpa : a ∈ ps.map (·.id) := by simpa [keys] using ha
    obtain ⟨c, hc⟩ := lk_some_of_mem_keys hb
    exact hnotp b (by rw [hc]; simp) (hab ▸ hpa)
  · -- class values
    intro x c hx
    rw [hb1, lk_append] at hx
    split at hx
    · rename_i c' hc'
      cases hx
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.mem_reverse.mp (mem_of_lk hc'))
      simp only [Prod.mk.injEq] at hpe; obtain ⟨rfl, rfl⟩ := hpe
      obtain ⟨v, hv⟩ := bpl_some hbl p.id (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact ⟨v, hv, by unfold cv; rw [hv]; rfl⟩
    · obtain ⟨v, hv, hcv'⟩ := hC x c (hlkS x c hx)
      refine ⟨v, ?_, ?_⟩
      · rw [bpl_notin hbl (hnotp x (by rw [hx]; simp)), hcap x c hx]; exact hv
      · rw [← hcv c (hW.2.2.1 x c hx)]; exact hcv'
  · -- unbound variables
    intro x hx
    rw [hb1, lk_append] at hx
    split at hx
    · cases hx
    · rename_i hps
      have hxp : x ∉ ps.map (·.id) := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        exact lk_ne_none_of_mem (e := (p.id, p.id)) (List.mem_reverse.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hps
      rw [bpl_notin hbl hxp]; exact hun x hx
  · -- counts
    refine rcInv_sub hI (fun a => ?_)
    rw [hb2, FT_append, ← FT_congr hcvR]
    have h1 := hpc a
    rw [hS1, FT_append] at h1
    have h2 := pc_FTD (env := env) a hTR
    have h3 := pc_FT_reverse (env := env') a (ps.map fun p => (p.id, pInfo p))
    have h4 := pc_FT_params (env := env') a hvp (bpl_length hbl)
    simp only [pc_append] at h1 ⊢
    omega
  · -- kinds
    rw [hb2]
    refine kindL_append_left ?_ (fun e he => ?_)
    · have k1 := hKS1
      rw [hS1] at k1
      exact kindL_congr hcvR (swf_restrict hW rel J).2.2.2 (fun _ he => he)
        (kindL_credit (fun a hr => reach_append_left hr) (kindL_tokLe hTR (kindL_append_right k1)))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
      refine ⟨pInfo_kind p, ?_⟩
      have hl : ps.length = (args.zip vs).length := by
        rw [List.length_zip, ← mapM_length' hm, payArgs_length hpay]; simp
      obtain ⟨⟨x, v⟩, hxv⟩ := mem_zip_of_mem hp hl
      obtain ⟨hpx, hpv⟩ := mem_zip3 hxv
      have hxv' : env.lookup? x = some v := mapM_lookup_mem hm x v (List.of_mem_zip hxv).2
      refine kone_param (hvp p v hpv) (fun ht => nonptr_of_varNonPtr hF' (hnp p x hpx ht) hxv')
        (fun ht => ?_) (fun ht hb a hva => ?_)
      · cases hbw : p.borrow
        · exact hobj p v hpv ht hbw
        · exact objShaped_of_varAny hF' e11 hKS1 (argsBorrowJmp_mem hbj p x hpx ht hbw).2 hxv'
      · have hor := (argsBorrowJmp_mem hbj p x hpx ht hb).1
        simp only [Bool.or_eq_true] at hor
        rcases hor with hst | hkp
        · unfold varStable at hst
          split at hst
          · rename_i c hc
            rw [e11] at hc
            have hst' : stableL S.2.1 c = true := by rw [← stableL_shp (shp_of_tokLe hTL) c]; exact hst
            have hcv0 : cv env c = .ptr a := by
              rw [← hva]; exact Option.some.inj ((lookup_cv hF' hc).symm.trans hxv')
            exact reach_append_left (stable_reach hRR hK hst' a hcv0)
          · cases hst
        · unfold keptFor at hkp
          split at hkp
          · rename_i c hc
            simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hkp
            rw [e11] at hc
            have hcv0 : cv env c = .ptr a := by
              rw [← hva]; exact Option.some.inj ((lookup_cv hF' hc).symm.trans hxv')
            unfold tokOf at hkp
            split at hkp
            · rename_i t k q hl
              have hmem : cv env c ∈ FT P1 env ++ FTD env (restrict Sd rel) I1 := by
                have hm2 := mem_of_lk hl
                rw [hS1] at hm2
                rcases List.mem_append.mp hm2 with hm2 | hm2
                · exact List.mem_append.mpr (.inl (mem_FT hkp.2 hm2))
                · exact List.mem_append.mpr (.inr (mem_FTD_restrict rel hkp.1 hkp.2 hshp1 hm2))
              rw [hcv0] at hmem
              exact reach_append_right (reach_of_pc (pc_pos_of_mem hmem))
            · exact absurd rfl hkp.2
          · cases hkp
  · -- usability
    intro x hx hu
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hx
    have hxp := hnotp x hx
    have hck : c ∈ keys Sd.2.1 := hW.2.2.1 x c hc
    have hcp : c ∉ ps.map (·.id) := hnotp c (by rw [hW.2.1 c hck]; simp)
    unfold varU at hu ⊢
    rw [hb1, lk_append_right (by simpa [keys] using hxp), hc] at hu
    rw [hlkS x c hc]
    simp only at hu ⊢
    rw [hb2, usableL_append _ (by simpa [keys] using hcp)] at hu
    have hu1 := usableL_mono hTR hu
    have hcI : c ∉ keys P1 := by
      rw [keys_append, List.nodup_append] at hn1
      exact fun hm => hn1.2.2 c hm c (hkI1 ▸ hck) rfl
    have hu2 : usableL S1.2.1 c = true := by rw [hS1, usableL_append _ hcI]; exact hu1
    exact usableL_mono hTL hu2

end LeanNative.Proofs.Passes.Own
