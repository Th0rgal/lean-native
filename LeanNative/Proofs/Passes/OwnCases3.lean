import LeanNative.Proofs.Passes.OwnCases2

/-!
# The plain `alloc` case of `perceus_osim` (`LeanNative.Proofs.Passes.OwnCases3`)
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## Spending keeps the spent variables usable beforehand -/

theorem usableL_of_lk : ∀ {I : CList} {c : VarId} {t k : Nat} {p : VarId}, lk I c = some (t, k, p) →
    (t ≠ 0 ∨ k = 4) → usableL I c = true
  | [], _, _, _, _, hl, _ => by cases hl
  | (c', t', k', p') :: r, c, t, k, p, hl, ht => by
    rw [lk_cons] at hl
    unfold usableL
    by_cases hc : c' = c
    · rw [ifp hc] at hl; cases hl; subst hc
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases ht with ht | rfl
      · simp [ht]
      · simp
    · rw [ifn hc] at hl
      have : (c' == c) = false := by simpa using hc
      rw [this]; exact usableL_of_lk hl ht

theorem take_varU {S S' : OSt} {x : VarId} {n : Nat} (hn : 0 < n) (hT : take S x n = some S') :
    varU S x = true := by
  obtain ⟨c, t, k, p, hc, hl, -, hcase⟩ := take_eq hT
  unfold varU; rw [hc]
  refine usableL_of_lk hl ?_
  rcases hcase with ⟨rfl, -⟩ | ⟨-, hle, -⟩
  · exact Or.inr rfl
  · exact Or.inl (by omega)

theorem take_static {S S' : OSt} {x : VarId} {n : Nat} (hW : SWF S) (hT : take S x n = some S') :
    S'.1 = S.1 ∧ S'.2.2 = S.2.2 ∧ SWF S' ∧ TokLe S'.2.1 S.2.1 := by
  obtain ⟨c, t, k, p, hc, hl, -, hcase⟩ := take_eq hT
  rcases hcase with ⟨-, rfl⟩ | ⟨-, hle, rfl⟩
  · exact ⟨rfl, rfl, hW, tokLe_refl _⟩
  · exact ⟨rfl, rfl, swf_setTok hW c _, tokLe_setTok_le hW.1 hl (Nat.sub_le t n)⟩

theorem takeAll_varU : ∀ {S S1 : OSt} {xs : List VarId}, SWF S → takeAll S xs = some S1 →
    ∀ x ∈ xs, varU S x = true
  | _, _, [], _, _, _, hx => by cases hx
  | S, S1, y :: xs, hW, hT, x, hx => by
    simp only [takeAll] at hT
    split at hT
    · rename_i S' hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact take_varU Nat.one_pos hy
      · obtain ⟨e1, -, hW', hle⟩ := take_static hW hy
        have := takeAll_varU hW' hT x hx
        unfold varU at this ⊢; rw [e1] at this
        split at this
        · exact usableL_mono hle this
        · cases this
    · cases hT

theorem dead_tokLe {S S1 : OSt} (e1 : S1.1 = S.1) (hle : TokLe S1.2.1 S.2.1) (x : VarId)
    (hx : x ∈ deadOf S) : x ∈ deadOf S1 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨he1, he2⟩ := List.mem_filter.mp he
  refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨e1 ▸ he1, ?_⟩, rfl⟩
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at he2 ⊢
  unfold varU at he2 ⊢; rw [e1]
  split
  · rename_i c hc
    rw [hc] at he2
    cases hu : usableL S1.2.1 c
    · rfl
    · have := usableL_mono hle hu; simp only [this] at he2; exact he2
  · rfl

theorem older_tokLe {S S1 : OSt} (e1 : S1.1 = S.1) (hle : TokLe S1.2.1 S.2.1) : Older S S1 :=
  ⟨⟨[], by rw [e1]; rfl⟩, [], S1.2.1, rfl, shp_symm (shp_of_tokLe hle)⟩

/-! ## The plain `alloc` case -/

theorem live_lt {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) :
    ∀ a, hR.isLive a = true → a < hR.nextAddr := fun a ha =>
  let ⟨b, hb⟩ := H.2.2.2.2.2.1 a ha; (H.2.2.2.2.1 a b hb).1

/-- The rest of an allocation, once the optimized side has allocated (or reused) and the renaming
    has been updated to `ρ'`. -/
theorem alloc_after {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h h' : Heap}
    {dst : VarId} {tag : Nat} {objs : List VarId} {objVals : List Val}
    {scPairs : List (ScalarTy × BitVec 64)} {v : Val} {k : Code} {Q : Val → Heap → Prop}
    {S S1 S2 : OSt} {R : List Val} {h₀ : Heap} {ρ₀ ρr ρ' : AMap} {hO' : Heap} {envO : VarEnv}
    {jpsO : JPEnv} {ov : List VarId} {w : Val}
    (hm : objs.mapM env.lookup? = some objVals) (ha : heapAlloc h tag objVals scPairs = some (v, h'))
    (ih : OMotive progO sig rt (env.bind dst v) jps h' k Q)
    (hF : FInv S R env h) (hT : takeAll S objs = some S1) (hf : fresh S1 dst (1, 0, 0) = some S2)
    (hS : okCode sig rt S2 k = true) (hlive : ∀ a, h.isLive a = true → a < h.nextAddr)
    (hP : Pres R h₀ h) (hd : ∀ a b, ρ₀ a = some b → Reach R h a)
    (h0 : AExt ρ₀ ρ') (hr : RangeSub ρr ρ') (H' : HeapRel 0 ρ' h' hO') (hv : ValRel ρ' v w)
    (hE : EnvRel ρ' (deadOf S) env envO) (hIR : InRange ρ' envO) (hJR : JsInR ρ' jpsO)
    (hJ : OJpsRel sig rt ρ' S env S S.2.2 jps jpsO) :
    OmniEval progO (envO.bind dst w) jpsO hO' (perceusCode ov k)
      (LiftO ρ₀ ρr (fun v h => Q v h ∧ OPost rt R h₀ v h)) := by
  obtain ⟨hW, hN, hC, hU, hI, hSh, hK⟩ := hF
  obtain ⟨e1, e2, hW1, hle, hpc, hob⟩ := takeAll_spec hW hK hC hT hm
  have hI0 : RcInv h (objVals ++ (R ++ FT S1.2.1 env)) :=
    rcInv_sub hI (fun a => by have := hpc a; simp only [pc_append] at this ⊢; omega)
  obtain ⟨hI', hPa, hvp, -⟩ := rcInv_alloc hI0 hlive ha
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
  have hE1 : EnvRel ρ' (deadOf S1) env envO := envRel_mono (aext_refl _) (dead_tokLe e1 hle) hE
  have hJ1 : OJpsRel sig rt ρ' S1 env S1 S1.2.2 jps jpsO := by
    rw [e2]
    exact ojps_transfer (older_tokLe e1 hle) (fun _ _ => rfl)
      (fun x _ hu => by unfold varU at hu ⊢; rw [e1] at hu; split at hu
                        · exact usableL_mono hle hu
                        · cases hu)
      (fun _ _ _ _ _ _ hv => hv) hJ
  exact ih hF2 (pres_trans hP (fun c hc => hPa c (reach_mono hsubR hc)) (fun _ h1 => h1)) h0 hr
    (fun a b e => reach_transport hPa hsubR (hd a b e)) H'
    (envRel_fresh hW1 hE1 hf hv) (inRange_bind hIR dst hv) hJR (ojps_fresh hW1 hf hJ1) hS

theorem osim_alloc {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h h' : Heap}
    {dst : VarId} {tag : Nat} {objs : List VarId} {scalars : List (VarId × ScalarTy)} {objVals : List Val}
    {scPairs : List (ScalarTy × BitVec 64)} {v : Val} {k : Code} {Q : Val → Heap → Prop}
    (hm : objs.mapM env.lookup? = some objVals)
    (hs : scalars.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs)
    (ha : heapAlloc h tag objVals scPairs = some (v, h'))
    (ih : OMotive progO sig rt (env.bind dst v) jps h' k Q) :
    OMotive progO sig rt env jps h (.alloc dst tag objs scalars k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨hsu, hS⟩ := hS
  split at hS
  · rename_i S1 hT
    split at hS
    · rename_i S2 hf
      obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y hy => not_dead_of_usable (takeAll_varU hF.1 hT y hy)) hm
      have hs' := scalars_rel hE (fun p hp => not_dead_of_usable (hsu p hp)) hs
      obtain ⟨w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel H hvs ha
      exact .alloc hm' hs' ha' (alloc_after hm ha ih hF hT hf hS (live_lt H) hP hd (aext_trans h0 hext)
        (rangeSub_trans hr (rangeSub_of_aext hext)) H' hv (envRel_mono hext (fun _ h => h) hE)
        (inRange_mono (rangeSub_of_aext hext) hIR) (jsInR_mono (rangeSub_of_aext hext) hJR)
        (ojps_transfer (older_refl S) (fun _ _ => rfl) (fun _ _ h => h)
          (fun _ _ _ _ _ _ hv => valRel_mono hext hv) hJ))
    · cases hS
  · cases hS

end LeanNative.Proofs.Passes.Own
