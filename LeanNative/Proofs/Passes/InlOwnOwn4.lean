import LeanNative.Proofs.Passes.InlOwnOwn3

/-!
# The ownership invariant for the inlining simulation, part 4 (`InlOwnOwn4`)

`rcInc`, `alloc`, `cases` and `jp`: the reference halves of `osim_rcInc`, `alloc_after`,
`osim_cases` and `osim_jp`. The new join point's optimized copy captures the same environment.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse (perceusCode)
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.Own

variable {sig : Sig} {P : String → Bool}

theorem oI_rcInc {F : OFr} {env : VarEnv} {jps : JPEnv} {h h' : Heap} {src : VarId} {n : Nat} {k : Code}
    {v : Val} (hI : oI sig P F env jps h (.rcInc src n k)) (hl : env.lookup? src = some v)
    (hi : heapRcInc h v n = some h') : oI sig P F env jps h' k := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨hu, hS⟩ := hS
  split at hS
  · rename_i S' hg
    obtain ⟨hF', -, e2, hold, hU', hPR⟩ := give_step hF hg hu hl hi
    refine ⟨S', jpsO, hF', pres_trans hP hPR (fun _ h => h), ?_, hS, hd, hc, hjc,
      hself_rcInc hH (usable_wf hF hu hl) hi⟩
    rw [e2]
    exact ojps_transfer hold (fun _ _ => rfl) (fun x _ hx => hU' x hx) (fun _ _ _ _ _ _ h => h) hJ
  · cases hS

theorem oI_alloc {F : OFr} {env : VarEnv} {jps : JPEnv} {h h' : Heap} {dst : VarId} {tag : Nat}
    {objs : List VarId} {scs : List (VarId × ScalarTy)} {k : Code} {objVals : List Val}
    {scPairs : List (ScalarTy × BitVec 64)} {v : Val} (hI : oI sig P F env jps h (.alloc dst tag objs scs k))
    (hm : objs.mapM env.lookup? = some objVals) (ha : heapAlloc h tag objVals scPairs = some (v, h')) :
    oI sig P F (env.bind dst v) jps h' k := by
  obtain ⟨S, jpsO, hF0, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  obtain ⟨rt, R, h₀⟩ := F
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨-, hS⟩ := hS
  split at hS
  · rename_i S1 hT
    split at hS
    · rename_i S2 hf
      have hwf : ∀ u ∈ objVals, valWellFormed h u = true := fun u hu => by
        obtain ⟨x, hx, hxl⟩ := mapM_mem_of hm hu
        exact usable_wf hF0 (takeAll_varU hF0.1 hT x hx) hxl
      have hH' := hself_alloc hH hwf ha
      obtain ⟨hW, hN, hC, hU, hI, hSh, hK⟩ := hF0
      obtain ⟨e1, e2, hW1, hle, hpc, hob⟩ := takeAll_spec hW hK hC hT hm
      have hI0 : RcInv h (objVals ++ (R ++ FT S1.2.1 env)) :=
        rcInv_sub hI (fun a => by have := hpc a; simp only [pc_append] at this ⊢; omega)
      obtain ⟨hI', hPa, hvp, -⟩ := rcInv_alloc hI0 (fun a ha => hself_live hH ha) ha
      have hsubR : ∀ a, 0 < pc a R → 0 < pc a (objVals ++ (R ++ FT S1.2.1 env)) := fun a h1 => by
        simp only [pc_append]; omega
      have hPR : Pres (R ++ FT S1.2.1 env) h h' := fun c hc =>
        hPa c (reach_mono (fun a h1 => by simp only [pc_append] at h1 ⊢; omega) hc)
      have hK1 : KindL R h' env S1.2.1 :=
        kindL_transport (kindL_tokLe hle hK) hPR (fun _ he => he) (kindL_tokLe hle hK)
      have hF1 : FInv S1 R env h' :=
        ⟨hW1, e1 ▸ hN, fun x c hx => hC x c (e1 ▸ hx), fun x hx => hU x (e1 ▸ hx),
          rcInv_sub hI' (fun a => by
            have := pc_append a [v] (R ++ FT S1.2.1 env); simp only [List.singleton_append] at this; omega),
          heapShaped_alloc hSh hob ha, hK1⟩
      have hI2 : RcInv h' (R ++ ([v] ++ FT S1.2.1 env)) := rcInv_sub hI' (fun a => by
        have := pc_append a [v] (R ++ FT S1.2.1 env); simp only [List.singleton_append] at this
        simp only [pc_append] at this ⊢; omega)
      have hF2 := finv_fresh hF1 hf (fun e => absurd e (by decide))
        ⟨fun e => by rcases e with e | e <;> exact absurd e (by decide),
         fun _ => by rw [cv_bind_self, hvp]; trivial,
         fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
        hI2
      have hJ1 : OJpsRel sig rt idA S1 env S1 S1.2.2 jps jpsO := by
        rw [e2]
        exact ojps_transfer (older_tokLe e1 hle) (fun _ _ => rfl)
          (fun x _ hu => by unfold varU at hu ⊢; rw [e1] at hu; split at hu
                            · exact usableL_mono hle hu
                            · cases hu)
          (fun _ _ _ _ _ _ hv => hv) hJ
      exact ⟨S2, jpsO, hF2, pres_trans hP (fun c hc => hPa c (reach_mono hsubR hc)) (fun _ h1 => h1),
        ojps_fresh hW1 hf hJ1, hS, hd, hc, hjc, hH'⟩
    · cases hS
  · cases hS

theorem oI_cases {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {s : VarId} {alts : List (Alt Code)}
    {df : Option Code} {sv : Val} {env' : VarEnv} {br : Code} (hI : oI sig P F env jps h (.cases s alts df))
    (hs : env.lookup? s = some sv) (hm : matchCases sv h env alts df = some (env', br)) :
    oI sig P F env' jps h br := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  simp only [okCode, decOK, callsIn, Bool.and_eq_true] at hS hd hc
  obtain ⟨⟨-, hA⟩, hD⟩ := hS
  obtain ⟨S2, hS2, hF2, hX⟩ := branch_ref hF hA hD hs hm
  exact ⟨S2, jpsO, hF2, hP, ojps_extE hX hJ, hS2, decOK_branch hd.1 hd.2 hm, callsIn_branch hc.1 hc.2 hm,
    hjc, hH⟩

theorem oI_jp {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {id : JoinPointId} {ps : List Param}
    {body k : Code} (hI : oI sig P F env jps h (.jp id ps body k)) :
    oI sig P F env (JPEntry.mk id ps env jps body :: jps.filter (·.id != id)) h k := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  simp only [okCode, decOK, callsIn, Bool.and_eq_true] at hS hd hc
  obtain ⟨hb, hk⟩ := hS
  split at hb
  · rename_i Sb hsb
    refine ⟨(S.1, S.2.1, (id, needOf S (relevant S body), ps, relevant S body) :: S.2.2.filter (·.1 != id)),
      JPEntry.mk id ps env jpsO (perceusCode [] body) :: jpsO.filter (fun e => e.id != id), hF, hP,
      ⟨?_, ?_⟩, hk, hd.2, hc.2, ⟨⟨hc.1, hjc⟩, jsCalls_filter id hjc⟩, hH⟩
    · exact ⟨rfl, rfl, rfl, rfl, S, _, rfl, rfl, ⟨Sb, hsb, hb⟩, hd.1, rfl, hF.1, older_jp S _,
        fun _ _ _ => rfl, fun x hx => ⟨hF.2.2.2.1 x hx, hF.2.2.2.1 x hx⟩, fun x _ _ _ => optValRel_idA _,
        ojps_jpst _ (older_refl S) hJ⟩
    · exact ojps_jpst _ (older_jp S _) (ojps_filter id hJ)
  · cases hb

end LeanNative.Proofs.Passes.InlOwn
