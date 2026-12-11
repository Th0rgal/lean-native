import LeanNative.Proofs.Passes.OwnInv

/-!
# Generic steps of `perceus_osim` (`LeanNative.Proofs.Passes.OwnStep`)

Binding a fresh variable keeps the frame invariant (`finv_fresh`) and the environment relation
(`envRel_fresh`); the join-point relation follows the frame along any step that keeps the
captured variables' values and does not make a captured variable usable (`ojps_transfer`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## Fresh bindings -/

theorem usableL_cons_ne {I : CList} {x y : VarId} {i : CInfo} (h : x ≠ y) :
    usableL ((x, i) :: I) y = usableL I y := by
  obtain ⟨t, k, p⟩ := i
  have : (x == y) = false := by simpa using h
  conv => lhs; unfold usableL
  simp [this]

theorem varU_fresh {S S' : OSt} {x : VarId} {i : CInfo} (hW : SWF S) (hf : fresh S x i = some S') {y : VarId}
    (hy : y ≠ x) : varU S' y = varU S y := by
  obtain ⟨hx, rfl⟩ := fresh_eq hf
  unfold varU
  simp only
  rw [lk_cons, ifn (Ne.symm hy)]
  split
  · rename_i c hc
    have : x ≠ c := fun e => by
      subst e; exact not_key_of_fresh hW hx (hW.2.2.1 y x hc)
    exact usableL_cons_ne this
  · rfl

theorem lk_fresh_ne {S S' : OSt} {x : VarId} {i : CInfo} (hf : fresh S x i = some S') {y : VarId}
    (hy : y ≠ x) : lk S'.1 y = lk S.1 y := by
  obtain ⟨-, rfl⟩ := fresh_eq hf
  show lk ((x, x) :: S.1) y = _
  rw [lk_cons, ifn (Ne.symm hy)]

theorem finv_fresh {S S' : OSt} {R : List Val} {env : VarEnv} {h : Heap} {x : VarId} {i : CInfo} {v : Val}
    (hF : FInv S R env h) (hf : fresh S x i = some S') (hp : i.2.1 = 3 → i.2.2 ∈ keys S.2.1)
    (hK : KOne R h (env.bind x v) S.2.1 x i.2.1 i.2.2)
    (hI : RcInv h (R ++ (List.replicate i.1 v ++ FT S.2.1 env))) :
    FInv S' R (env.bind x v) h := by
  obtain ⟨hW, hN, hC, hU, -, hS, hKL⟩ := hF
  have hW' := swf_fresh hW hf hp
  obtain ⟨hx, rfl⟩ := fresh_eq hf
  have hxk := not_key_of_fresh hW hx
  have hcv : ∀ c ∈ keys S.2.1, cv env c = cv (env.bind x v) c := fun c hc =>
    (cv_bind_ne env v (fun e : c = x => hxk (e ▸ hc))).symm
  refine ⟨hW', ?_, fun y c hy => ?_, fun y hy => ?_, ?_, hS, ?_⟩
  · simp only [keys, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hN⟩
    obtain ⟨e, he, hex⟩ := List.mem_map.mp hm
    have := lk_ne_none_of_mem he
    rw [hex, hx] at this; exact this rfl
  · show ∃ w, (env.bind x v).lookup? y = some w ∧ cv (env.bind x v) c = w
    rw [show lk ((x, x) :: S.1) y = _ from rfl, lk_cons] at hy
    split at hy
    · rename_i hxy; cases hy; subst hxy
      exact ⟨v, by simp [lookup_bind], cv_bind_self env _ v⟩
    · rename_i hxy
      obtain ⟨w, hw, hcw⟩ := hC y c hy
      refine ⟨w, by rw [lookup_bind, ifn (Ne.symm hxy)]; exact hw, ?_⟩
      rw [← hcv c (hW.2.2.1 y c hy)]; exact hcw
  · rw [show lk ((x, x) :: S.1) y = _ from rfl, lk_cons] at hy
    split at hy
    · cases hy
    · rename_i hxy
      rw [lookup_bind, ifn (Ne.symm hxy)]; exact hU y hy
  · show RcInv h (R ++ FT ((x, i) :: S.2.1) (env.bind x v))
    rw [FT_cons, cv_bind_self, ← FT_congr hcv]; exact hI
  · obtain ⟨t, k, p⟩ := i
    exact ⟨hK, kindL_congr hcv hW.2.2.2 (fun _ he => he) hKL⟩

theorem envRel_fresh {S S' : OSt} {ρ : AMap} {envR envO : VarEnv} {x : VarId} {i : CInfo} {v w : Val}
    (hW : SWF S) (hE : EnvRel ρ (deadOf S) envR envO) (hf : fresh S x i = some S') (hv : ValRel ρ v w) :
    EnvRel ρ (deadOf S') (envR.bind x v) (envO.bind x w) := by
  intro y hy
  rw [lookup_bind, lookup_bind]
  by_cases hyx : y = x
  · simp only [hyx, ↓reduceIte]; exact hv
  · simp only [hyx, ↓reduceIte]
    refine hE y (fun hd => hy ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    obtain ⟨-, rfl⟩ := fresh_eq hf
    refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ he1, ?_⟩, rfl⟩
    rw [varU_fresh hW hf hyx]; exact he2

theorem inRange_bind {ρ : AMap} {env : VarEnv} (hR : InRange ρ env) (x : VarId) {v w : Val}
    (hv : ValRel ρ v w) : InRange ρ (env.bind x w) := by
  intro y b hy
  rw [lookup_bind] at hy
  split at hy
  · cases hy
    cases v with
    | ptr a => obtain ⟨_, hb, he⟩ := hv; cases he; exact ⟨a, hb⟩
    | word _ _ => cases hv
    | imm _ => cases hv
    | unit => cases hv
  · exact hR y b hy

theorem inRange_mono {ρ ρ' : AMap} (hs : RangeSub ρ ρ') {env : VarEnv} (h : InRange ρ env) : InRange ρ' env :=
  fun x b hx => let ⟨a, ha⟩ := h x b hx; hs a b ha

mutual
theorem jInR_mono {ρ ρ' : AMap} (hs : RangeSub ρ ρ') : ∀ {e : JPEntry}, JInR ρ e → JInR ρ' e
  | .mk _ _ _ _ _, ⟨h1, h2⟩ => ⟨inRange_mono hs h1, jsInR_mono hs h2⟩

theorem jsInR_mono {ρ ρ' : AMap} (hs : RangeSub ρ ρ') : ∀ {l : List JPEntry}, JsInR ρ l → JsInR ρ' l
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨jInR_mono hs h1, jsInR_mono hs h2⟩
end

theorem rangeSub_refl (ρ : AMap) : RangeSub ρ ρ := fun a _ h => ⟨a, h⟩

theorem rangeSub_trans {ρ1 ρ2 ρ3 : AMap} (h12 : RangeSub ρ1 ρ2) (h23 : RangeSub ρ2 ρ3) : RangeSub ρ1 ρ3 :=
  fun a b h => let ⟨a', h'⟩ := h12 a b h; h23 a' b h'

theorem rangeSub_of_aext {ρ ρ' : AMap} (h : AExt ρ ρ') : RangeSub ρ ρ' := fun a b e => ⟨a, h a b e⟩

/-! ## Older states -/

theorem older_refl (S : OSt) : Older S S := ⟨⟨[], rfl⟩, [], S.2.1, rfl, shp_refl _⟩

theorem shp_append_right : ∀ {P I J : CList}, Shp I J → Shp (P ++ I) (P ++ J)
  | [], _, _, h => h
  | _ :: _, _, _, h => ⟨rfl, rfl, shp_append_right h⟩

theorem shp_split : ∀ {P I J : CList}, Shp (P ++ I) J → ∃ P' I', J = P' ++ I' ∧ Shp I I' ∧ Shp P P'
  | [], _, J, h => ⟨[], J, rfl, h, trivial⟩
  | e :: P, I, [], h => h.elim
  | e :: P, I, e' :: J, ⟨h1, h2, h3⟩ => by
    obtain ⟨P', I', rfl, hI, hP⟩ := shp_split h3
    exact ⟨e' :: P', I', rfl, hI, h1, h2, hP⟩

theorem older_trans {S1 S2 S3 : OSt} (h12 : Older S1 S2) (h23 : Older S2 S3) : Older S1 S3 := by
  obtain ⟨⟨P1, e1⟩, Q1, I1, f1, s1⟩ := h12
  obtain ⟨⟨P2, e2⟩, Q2, I2, f2, s2⟩ := h23
  refine ⟨⟨P2 ++ P1, by rw [e2, e1, List.append_assoc]⟩, ?_⟩
  rw [f1] at s2
  obtain ⟨P', I', rfl, hI, -⟩ := shp_split s2
  exact ⟨Q2 ++ P', I', by rw [f2, List.append_assoc], shp_trans s1 hI⟩

theorem lk_ne_none_append {α : Type} {L : List (VarId × α)} {x : VarId} (h : lk L x ≠ none) :
    ∀ (P : List (VarId × α)), lk (P ++ L) x ≠ none
  | [] => h
  | (y, v) :: P => by
    rw [List.cons_append, lk_cons]
    split
    · simp
    · exact lk_ne_none_append h P

theorem lk_older {Sd S : OSt} (h : Older Sd S) {x : VarId} (hx : lk Sd.1 x ≠ none) : lk S.1 x ≠ none := by
  obtain ⟨⟨P, e⟩, -⟩ := h
  rw [e]; exact lk_ne_none_append hx P

/-! ## Transfer of the join-point relation -/

mutual
theorem ojp_transfer {sig : Sig} {rt : Bool} {ρ ρ' : AMap} {S S' : OSt} {env env' : VarEnv} {B B' : OSt}
    (hBB : Older B B')
    (hEnv : ∀ x, lk B.1 x ≠ none → env'.lookup? x = env.lookup? x)
    (hU : ∀ x, lk B.1 x ≠ none → varU S' x = true → varU S x = true)
    (hρ : ∀ x v w, lk B.1 x ≠ none → varU S' x = true → env.lookup? x = some v → ValRel ρ v w →
      ValRel ρ' v w) :
    ∀ {je : JEnt} {eR eO : JPEntry}, OJPRel sig rt ρ S env B je eR eO → OJPRel sig rt ρ' S' env' B' je eR eO
  | je, .mk i ps capR cjR bR, .mk i' ps' capO cjO bO, h => by
    simp only [OJPRel] at h ⊢
    obtain ⟨h1, h2, h3, h4, Sd, ov, hn, hr, hb, hdk, hbO, hW, hO, hcap, hun, hrel, hJ⟩ := h
    have hsub : ∀ x c, lk Sd.1 x = some c → lk B.1 x ≠ none := fun x c hx =>
      lk_older hO (by rw [hx]; simp)
    refine ⟨h1, h2, h3, h4, Sd, ov, hn, hr, hb, hdk, hbO, hW, older_trans hO hBB, fun x c hx => ?_, hun,
      fun x c hx hu => ?_, ?_⟩
    · rw [hEnv x (hsub x c hx)]; exact hcap x c hx
    · have := hrel x c hx (hU x (hsub x c hx) hu)
      revert this
      cases hcR : capR.lookup? x with
      | none =>
        cases capO.lookup? x
        · exact fun _ => trivial
        · exact fun h => h.elim
      | some v =>
        cases capO.lookup? x with
        | none => exact fun h => h.elim
        | some w =>
          intro this
          rw [hcap x c hx] at hcR
          exact hρ x v w (hsub x c hx) hu hcR this
    · exact ojps_transfer (older_refl Sd)
        (fun x hx => hEnv x (lk_older hO hx)) (fun x hx => hU x (lk_older hO hx))
        (fun x v w hx => hρ x v w (lk_older hO hx)) hJ

theorem ojps_transfer {sig : Sig} {rt : Bool} {ρ ρ' : AMap} {S S' : OSt} {env env' : VarEnv} {B B' : OSt}
    (hBB : Older B B')
    (hEnv : ∀ x, lk B.1 x ≠ none → env'.lookup? x = env.lookup? x)
    (hU : ∀ x, lk B.1 x ≠ none → varU S' x = true → varU S x = true)
    (hρ : ∀ x v w, lk B.1 x ≠ none → varU S' x = true → env.lookup? x = some v → ValRel ρ v w →
      ValRel ρ' v w) :
    ∀ {J : List JEnt} {l1 l2 : List JPEntry}, OJpsRel sig rt ρ S env B J l1 l2 →
      OJpsRel sig rt ρ' S' env' B' J l1 l2
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩ =>
    ⟨ojp_transfer hBB hEnv hU hρ h1, ojps_transfer hBB hEnv hU hρ h2⟩
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim
end

end LeanNative.Proofs.Passes.Own
