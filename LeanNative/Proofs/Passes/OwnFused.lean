import LeanNative.Proofs.Passes.OwnCases5

/-!
# The fused case of `perceus_osim` (`LeanNative.Proofs.Passes.OwnFused`)

`rcDec slot 1; alloc …` in the reference against `reuse … slot …` in the optimized program, for
a slot holding an immediate, a shared cell (`rc ≥ 2`) or the unique reference (`rc = 1`). In the
last case the ownership invariant gives what `fused_step` needs: no cell and no remaining token
refers to the freed cell (`fused_unreachable`), so the fields and every usable variable are
related by `eraseA ρ a`.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusUniq

/-- `fused_step`, also keeping the reused address in the range of the new renaming. -/
theorem fused_step' {ρ : AMap} {hR0 hR hO : Heap} (H : HeapRel 0 ρ hR0 hO) {a b : Addr}
    (hab : ρ a = some b) (hCA : CellAvoid hR0 a)
    (hD : heapRcDec hR0 (.ptr a) 1 = some hR) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} (hobjs : ValsRel (eraseA ρ a) objs objs') {v : Val}
    {hR' : Heap} (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapReuse hO (.ptr b) tag objs' scs = some (w, hO') ∧ ValRel ρ' v w ∧
      HeapRel 0 ρ' hR' hO' ∧ AExt (eraseA ρ a) (eraseA ρ' hR.nextAddr) ∧
      ρ hR.nextAddr = none ∧ (∃ c, ρ' c = some b) := by
  obtain ⟨hO1, hd', HD⟩ := heapRcDec_rel H (v := .ptr a) (w := .ptr b) ⟨b, hab, rfl⟩ hD
  have hobjs' : ValsRel ρ objs objs' := valsRel_mono (aext_eraseA ρ a) hobjs
  obtain ⟨hwf, rfl, rfl⟩ := heapAlloc_eq hA
  have hnR := rho_next_none HD
  have hane : a ≠ hR.nextAddr := fun e => by rw [e, hnR] at hab; cases hab
  have halloc : ∃ w hO', heapAlloc hO1 tag objs' scs = some (w, hO') ∧
      ValRel (allocMap ρ hR.nextAddr hO1.nextAddr) (.ptr hR.nextAddr) w ∧
      HeapRel 0 (allocMap ρ hR.nextAddr hO1.nextAddr)
        { hR.writeCell hR.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }
          with nextAddr := hR.nextAddr + 1 } hO' ∧
      AExt (eraseA ρ a) (eraseA (allocMap ρ hR.nextAddr hO1.nextAddr) hR.nextAddr) := by
    obtain ⟨w, hO', ha', -, hv, H'⟩ := heapAlloc_rel HD hobjs' hA
    refine ⟨w, hO', ha', hv, H', fun c d hc => ?_⟩
    simp only [eraseA, allocMap] at hc ⊢
    by_cases e1 : c = a
    · simp [e1] at hc
    · simp only [e1, ↓reduceIte] at hc
      have e2 : c ≠ hR.nextAddr := fun e => by rw [e, hnR] at hc; cases hc
      simp [e2, hc]
  have hrange : allocMap ρ hR.nextAddr hO1.nextAddr a = some b := by simp [allocMap, hane, hab]
  obtain ⟨wa, hOa, ha1, ha2, ha3, ha4⟩ := halloc
  obtain ⟨o, hl⟩ := heapRcDec_lookup hD
  obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hl
  simp only [heapReuse, ho', Option.bind_eq_bind, Option.bind_some]
  by_cases h1 : o'.rc = 1
  · have hrc : o.rc = 1 := hrel.1 ▸ h1
    rw [heapRcDec_unique_drop ho' h1 hd']
    simp only [h1, beq_self_eq_true, ↓reduceIte, Option.bind_some, all_wf_rel HD hobjs', hwf,
      Bool.not_true, Bool.false_eq_true]
    split
    · refine ⟨fuseMap ρ a hR.nextAddr b, _, _, rfl, ⟨b, by simp [fuseMap], rfl⟩,
        fuse_heapRel HD hab (Nat.zero_le _) (heapRcDec_unique_dead hl hrc hD)
          (cellAvoid_of_objsSub hCA (heapRcDec_objsSub hD)) hobjs'
          (fun c hc e => ptr_not_mem_of_valsRel_eraseA hobjs (e ▸ hc)), ?_, hnR,
        ⟨hR.nextAddr, by simp [fuseMap]⟩⟩
      rw [eraseA_fuseMap hnR]; exact aext_refl _
    · exact ⟨_, wa, hOa, ha1, ha2, ha3, ha4, hnR, a, hrange⟩
  · have h1' : (o'.rc == 1) = false := by simpa using h1
    simp only [h1', Bool.false_eq_true, ↓reduceIte, hd', Option.bind_some]
    exact ⟨_, wa, hOa, ha1, ha2, ha3, ha4, hnR, a, hrange⟩

theorem heapRcDec_imm {h h' : Heap} {m : Nat} (hD : heapRcDec h (.imm m) 1 = some h') : h' = h := by
  simp [heapRcDec, heapRcDecAux] at hD; exact hD.symm

theorem valRel_eraseA {ρ : AMap} {a : Addr} {v w : Val} (hne : v ≠ .ptr a) (hv : ValRel ρ v w) :
    ValRel (eraseA ρ a) v w := by
  cases v with
  | ptr a' =>
    obtain ⟨b, hb, rfl⟩ := hv
    have : a' ≠ a := fun e => hne (e ▸ rfl)
    exact ⟨b, by simp [eraseA, this, hb], rfl⟩
  | word _ _ => exact hv
  | imm _ => exact hv
  | unit => exact hv

theorem osim_fused {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h h' : Heap}
    {dst : VarId} {tag : Nat} {objs : List VarId} {scalars : List (VarId × ScalarTy)} {objVals : List Val}
    {scPairs : List (ScalarTy × BitVec 64)} {v : Val} {k : Code} {Q : Val → Heap → Prop}
    (hm : objs.mapM env.lookup? = some objVals)
    (hs : scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs)
    (ha : heapAlloc h tag objVals scPairs = some (v, h'))
    (ih : OMotive progO sig rt (env.bind dst v) jps h' k Q) :
    OFused progO sig rt env jps h dst tag objs scalars k Q := by
  intro S0 S R h₀ hR0 ρ₀ ρr ρ hO envO jpsO ov slot vs hF0 hP h0 hr hd H hE hIR hJR hJ hu hT hls hD hso hS
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨hsu, hS⟩ := hS
  split at hS
  · rename_i S1 hT1
    split at hS
    · rename_i S2 hf
      obtain ⟨hF, hPR, e1, e2, hle, hI0⟩ := take_step hF0 hT hls hD
      have hP' := pres_trans hP hPR (fun _ h => h)
      have hd' : ∀ a b, ρ₀ a = some b → Reach R h a := fun a b e =>
        reach_transport hPR (fun _ h => h) (hd a b e)
      obtain ⟨ws, hlw, hvw⟩ := envRel_lookup hE (not_dead_of_usable hu) hls
      obtain ⟨c, hc, -, -, -, -, hsh, -⟩ := take_spec hF0.1 hF0.2.2.2.2.2.2 hT
      rw [Option.some.inj ((lookup_cv hF0 hc).symm.trans hls)] at hsh
      have hobjU : ∀ y ∈ objs, varU S y = true := takeAll_varU hF.1 hT1
      cases vs with
      | word _ _ => exact hsh.elim
      | unit => exact hsh.elim
      | imm m =>
        obtain rfl := heapRcDec_imm hD
        have hw : ws = .imm m := valRel_nonptr hvw (fun _ e => by cases e)
        subst hw
        obtain ⟨hE', hJ'⟩ := take_rel e1 e2 hle (fun _ _ _ _ _ h => h) hF0.2.2.2.1 hE hJ
        obtain ⟨wsO, hm', hvs⟩ := mapM_rel hE' (fun y hy => not_dead_of_usable (hobjU y hy)) hm
        have hs' := scalars_rel hE' (fun p hp => not_dead_of_usable (hsu p hp)) hs
        obtain ⟨w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel H hvs ha
        exact .reuse hlw hm' hs' (by simpa [heapReuse] using ha')
          (alloc_after hm ha ih hF hT1 hf hS (live_lt H) hP' hd' (aext_trans h0 hext)
            (rangeSub_trans hr (rangeSub_of_aext hext)) H' hv (envRel_mono hext (fun _ h => h) hE')
            (inRange_mono (rangeSub_of_aext hext) hIR) (jsInR_mono (rangeSub_of_aext hext) hJR)
            (ojps_transfer (older_refl S) (fun _ _ => rfl) (fun _ _ h => h)
              (fun _ _ _ _ _ _ hv => valRel_mono hext hv) hJ'))
      | ptr a =>
        obtain ⟨b, hab, rfl⟩ := hvw
        obtain ⟨o, hlo⟩ := heapRcDec_lookup hD
        obtain ⟨hO1, hD', HD⟩ := heapRcDec_rel H (v := .ptr a) (w := .ptr b) ⟨b, hab, rfl⟩ hD
        by_cases h1 : o.rc = 1
        · have hI1 : RcInv hR0 (.ptr a :: (R ++ FT S.2.1 env)) := by simpa using hI0
          obtain ⟨hnr, hrefs, -⟩ := fused_unreachable hI1 hlo h1
          have hCA : CellAvoid hR0 a := fun c o hl hm => by
            have := refs_pos_of_cell hF0.2.2.2.2.1.2.1 hl hm; omega
          have hK0 : KindL R hR0 env S.2.1 := kindL_tokLe hle hF0.2.2.2.2.2.2
          have hus : ∀ x v0, varU S x = true → env.lookup? x = some v0 → v0 ≠ .ptr a := by
            intro x v0 hux hlx e
            unfold varU at hux
            split at hux
            · rename_i cx hcx
              have hcv : cv env cx = v0 := Option.some.inj ((lookup_cv hF hcx).symm.trans hlx)
              exact hnr (usable_reach' hK0 hux a (hcv.trans e))
            · cases hux
          obtain ⟨hEa, hJa⟩ := take_rel (ρ' := eraseA ρ a) e1 e2 hle
            (fun x v0 _ hux hlx hv => valRel_eraseA (hus x v0 hux hlx) hv) hF0.2.2.2.1 hE hJ
          obtain ⟨wsO, hm', hvs⟩ := mapM_rel hEa (fun y hy => not_dead_of_usable (hobjU y hy)) hm
          have hs' := scalars_rel hEa (fun p hp => not_dead_of_usable (hsu p hp)) hs
          obtain ⟨ρ', w, hO', hreuse, hv, H', hext, -, cb, hcb⟩ := fused_step' H hab hCA hD hvs ha
          have hext' : AExt (eraseA ρ a) ρ' := aext_trans hext (aext_eraseA ρ' _)
          have hrs : RangeSub ρ ρ' := fun a' b' e => by
            by_cases e' : a' = a
            · subst e'; rw [hab] at e; cases e; exact ⟨cb, hcb⟩
            · exact ⟨a', hext' a' b' (by simp [eraseA, e', e])⟩
          have h0' : AExt ρ₀ ρ' := fun c d e => by
            have hca : c ≠ a := fun ec => hnr (reach_append_left (ec ▸ hd c d e))
            exact hext' c d (by simp [eraseA, hca, h0 c d e])
          exact .reuse hlw hm' hs' hreuse
            (alloc_after hm ha ih hF hT1 hf hS (live_lt HD) hP' hd' h0' (rangeSub_trans hr hrs) H' hv
              (envRel_mono hext' (fun _ h => h) hEa) (inRange_mono hrs hIR) (jsInR_mono hrs hJR)
              (ojps_transfer (older_refl S) (fun _ _ => rfl) (fun _ _ h => h)
                (fun _ _ _ _ _ _ hv => valRel_mono hext' hv) hJa))
        · obtain ⟨hE', hJ'⟩ := take_rel e1 e2 hle (fun _ _ _ _ _ h => h) hF0.2.2.2.1 hE hJ
          obtain ⟨wsO, hm', hvs⟩ := mapM_rel hE' (fun y hy => not_dead_of_usable (hobjU y hy)) hm
          have hs' := scalars_rel hE' (fun p hp => not_dead_of_usable (hsu p hp)) hs
          obtain ⟨w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel HD hvs ha
          obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hlo
          have h1' : (o'.rc == 1) = false := by simpa [hrel.1] using h1
          have hreuse : heapReuse hO (.ptr b) tag wsO scPairs = some (w, hO') := by
            simp only [heapReuse, ho', Option.bind_eq_bind, Option.bind_some, h1', Bool.false_eq_true,
              ↓reduceIte, hD']
            exact ha'
          exact .reuse hlw hm' hs' hreuse
            (alloc_after hm ha ih hF hT1 hf hS (live_lt HD) hP' hd' (aext_trans h0 hext)
              (rangeSub_trans hr (rangeSub_of_aext hext)) H' hv (envRel_mono hext (fun _ h => h) hE')
              (inRange_mono (rangeSub_of_aext hext) hIR) (jsInR_mono (rangeSub_of_aext hext) hJR)
              (ojps_transfer (older_refl S) (fun _ _ => rfl) (fun _ _ h => h)
                (fun _ _ _ _ _ _ hv => valRel_mono hext hv) hJ'))
    · cases hS
  · cases hS

end LeanNative.Proofs.Passes.Own
