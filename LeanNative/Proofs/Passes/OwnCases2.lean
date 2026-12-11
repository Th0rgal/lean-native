import LeanNative.Proofs.Passes.OwnCases1

/-!
# The `letOp` case of `perceus_osim` (`LeanNative.Proofs.Passes.OwnCases2`)
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## Primitive results -/

theorem evalPrimOp_nonptr {op : PrimOp} {args : List Val} {h : Heap} {v : Val}
    (he : evalPrimOp op args h = some v) :
    op = .copy ∨ (∃ i, op = .projObj i) ∨ ∀ a, v ≠ .ptr a := by
  unfold evalPrimOp at he
  split at he
  · exact Or.inl rfl
  any_goals exact Or.inr (Or.inl ⟨_, rfl⟩)
  all_goals right; right; intro a hva; subst hva
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at he)
  all_goals (try (split at he <;> simp_all))
  all_goals (try (split at he <;> (try split at he) <;> simp_all))
  all_goals (try simp_all)
  all_goals (rcases Option.bind_eq_some_iff.1 he with ⟨o, -, ho⟩
             split at ho; · cases ho
             rcases Option.bind_eq_some_iff.1 ho with ⟨bv, -, hb⟩; cases hb)

theorem evalPrimOp_copy {args : List Val} {h : Heap} {v : Val} (he : evalPrimOp .copy args h = some v) :
    args = [v] := by
  rcases args with _ | ⟨u, _ | ⟨_, _⟩⟩ <;> simp [evalPrimOp] at he ⊢
  exact he.2

theorem evalPrimOp_proj {i : Nat} {args : List Val} {h : Heap} {v : Val}
    (he : evalPrimOp (.projObj i) args h = some v) :
    ∃ a o, args = [.ptr a] ∧ h.lookup? a = some o ∧ v ∈ o.objs := by
  rcases args with _ | ⟨u, _ | ⟨_, _⟩⟩
  · simp [evalPrimOp] at he
  · cases u <;> simp only [evalPrimOp] at he <;> try cases he
    obtain ⟨o, ho, hv⟩ := Option.bind_eq_some_iff.1 he
    exact ⟨_, o, rfl, ho, List.mem_of_getElem? hv⟩
  · simp [evalPrimOp] at he

theorem evalPrimOp_imm {op : PrimOp} (hop : (∃ s, op = .box s) ∨ ∃ s, op = .fnAddr s) {args : List Val}
    {h : Heap} {v : Val} (he : evalPrimOp op args h = some v) : ∃ n, v = .imm n := by
  rcases hop with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rcases args with _ | ⟨u, _ | ⟨_, _⟩⟩
    · simp [evalPrimOp] at he
    · cases u <;> simp [evalPrimOp] at he
      exact ⟨_, he.2.symm⟩
    · simp [evalPrimOp] at he
  · rcases args with _ | ⟨_, _⟩ <;> simp [evalPrimOp] at he
    exact ⟨_, he.symm⟩

theorem mapM_single {f : VarId → Option Val} {x : VarId} {vs : List Val} (hm : [x].mapM f = some vs) :
    ∃ u, vs = [u] ∧ f x = some u := by
  obtain ⟨u, r, hu, hr, rfl⟩ := mapM_cons_some hm
  simp at hr; subst hr; exact ⟨u, rfl, hu⟩

theorem mapM_to_single {f : VarId → Option Val} {args : List VarId} {u : Val}
    (hm : args.mapM f = some [u]) : ∃ x, args = [x] ∧ f x = some u := by
  rcases args with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at hm
  · obtain ⟨u', r, hu, hr, he⟩ := mapM_cons_some hm
    simp at hr; subst hr; cases he; exact ⟨x, rfl, hu⟩
  · obtain ⟨u', r', -, hr, he⟩ := mapM_cons_some hm
    cases he
    obtain ⟨_, _, -, -, he'⟩ := mapM_cons_some hr
    cases he'

/-! ## Aliases -/

theorem older_alias {S S' : OSt} {x y : VarId} (ha : alias S x y = some S') : Older S S' := by
  obtain ⟨-, c, -, rfl⟩ := alias_eq ha
  exact ⟨⟨[(x, c)], rfl⟩, [], S.2.1, rfl, shp_refl _⟩

theorem varU_alias {S S' : OSt} {x y : VarId} (ha : alias S x y = some S') (z : VarId) :
    varU S' z = if z = x then varU S y else varU S z := by
  obtain ⟨-, c, hc, rfl⟩ := alias_eq ha
  unfold varU
  show (match lk ((x, c) :: S.1) z with | some c => usableL S.2.1 c | none => false) = _
  rw [lk_cons]
  by_cases hz : z = x
  · subst hz; simp [hc]
  · rw [ifn (Ne.symm hz), ifn hz]; rfl

theorem envRel_step {ρ : AMap} {D D' : List VarId} {envR envO : VarEnv} {x : VarId} {v w : Val}
    (hE : EnvRel ρ D envR envO) (hD : ∀ y, y ≠ x → y ∈ D → y ∈ D') (hv : ValRel ρ v w) :
    EnvRel ρ D' (envR.bind x v) (envO.bind x w) := by
  intro y hy
  rw [lookup_bind, lookup_bind]
  by_cases hyx : y = x
  · simp only [hyx, ↓reduceIte]; exact hv
  · simp only [hyx, ↓reduceIte]; exact hE y (fun h => hy (hD y hyx h))

theorem dead_alias {S S' : OSt} {x y : VarId} (ha : alias S x y = some S') (z : VarId)
    (hz : z ∈ deadOf S) : z ∈ deadOf S' := by
  have hu := varU_alias ha
  have hx := (alias_eq ha).1
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  obtain ⟨he1, he2⟩ := List.mem_filter.mp he
  have hne : e.1 ≠ x := fun h => by
    have := lk_ne_none_of_mem he1; rw [h, hx] at this; exact this rfl
  obtain ⟨-, c, -, rfl⟩ := alias_eq ha
  refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ he1, ?_⟩, rfl⟩
  rw [hu, ifn hne]; exact he2

theorem finv_alias {S S' : OSt} {R : List Val} {env : VarEnv} {h : Heap} {x y : VarId} {v : Val}
    (hF : FInv S R env h) (ha : alias S x y = some S') (hl : env.lookup? y = some v) :
    FInv S' R (env.bind x v) h := by
  have hW' := swf_alias hF.1 ha
  obtain ⟨hx, c, hc, rfl⟩ := alias_eq ha
  have hcv0 := Option.some.inj ((lookup_cv hF hc).symm.trans hl)
  obtain ⟨hW, hN, hC, hU, hI, hS, hKL⟩ := hF
  have hxk := not_key_of_fresh hW hx
  have hcv : ∀ c ∈ keys S.2.1, cv env c = cv (env.bind x v) c := fun c hc =>
    (cv_bind_ne env v (fun e : c = x => hxk (e ▸ hc))).symm
  refine ⟨hW', ?_, fun z c' hz => ?_, fun z hz => ?_, ?_, hS, ?_⟩
  · simp only [keys, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hN⟩
    obtain ⟨e, he, hex⟩ := List.mem_map.mp hm
    have := lk_ne_none_of_mem he
    rw [hex, hx] at this; exact this rfl
  · show ∃ w, (env.bind x v).lookup? z = some w ∧ cv (env.bind x v) c' = w
    rw [show lk ((x, c) :: S.1) z = _ from rfl, lk_cons] at hz
    split at hz
    · rename_i hxz; cases hz; subst hxz
      refine ⟨v, by simp [lookup_bind], ?_⟩
      rw [← hcv _ (hW.2.2.1 y _ hc)]; exact hcv0
    · rename_i hxz
      obtain ⟨w, hw, hcw⟩ := hC z c' hz
      refine ⟨w, by rw [lookup_bind, ifn (Ne.symm hxz)]; exact hw, ?_⟩
      rw [← hcv c' (hW.2.2.1 z c' hz)]; exact hcw
  · rw [show lk ((x, c) :: S.1) z = _ from rfl, lk_cons] at hz
    split at hz
    · cases hz
    · rename_i hxz
      rw [lookup_bind, ifn (Ne.symm hxz)]; exact hU z hz
  · show RcInv h (R ++ FT S.2.1 (env.bind x v))
    rw [← FT_congr hcv]; exact hI
  · exact kindL_congr hcv hW.2.2.2 (fun _ he => he) hKL

theorem ojps_alias {sig : Sig} {rt : Bool} {ρ : AMap} {S S' : OSt} {env : VarEnv} {x y : VarId}
    {v : Val} {l1 l2 : List JPEntry} (ha : alias S x y = some S')
    (hJ : OJpsRel sig rt ρ S env S S.2.2 l1 l2) : OJpsRel sig rt ρ S' (env.bind x v) S' S'.2.2 l1 l2 := by
  have hx := (alias_eq ha).1
  have h22 : S'.2.2 = S.2.2 := by obtain ⟨-, c, -, rfl⟩ := alias_eq ha; rfl
  rw [h22]
  have hne : ∀ z, lk S.1 z ≠ none → z ≠ x := fun z hz e => by subst e; exact hz hx
  refine ojps_transfer (older_alias ha) (fun z hz => ?_) (fun z hz hu => ?_) (fun _ _ _ _ _ _ h => h) hJ
  · rw [lookup_bind, ifn (hne z hz)]
  · rwa [varU_alias ha, ifn (hne z hz)] at hu

/-! ## The `letOp` case -/

theorem step_fresh0 {sig : Sig} {rt : Bool} {ρ : AMap} {S S' : OSt} {R : List Val} {env envO : VarEnv}
    {h : Heap} {jps jpsO : List JPEntry} {x : VarId} {k : Nat} {p : VarId} {v w : Val}
    (hF : FInv S R env h) (hE : EnvRel ρ (deadOf S) env envO) (hJ : OJpsRel sig rt ρ S env S S.2.2 jps jpsO)
    (hf : fresh S x (0, k, p) = some S') (hp : k = 3 → p ∈ keys S.2.1)
    (hK : KOne R h (env.bind x v) S.2.1 x k p) (hv : ValRel ρ v w) :
    FInv S' R (env.bind x v) h ∧ EnvRel ρ (deadOf S') (env.bind x v) (envO.bind x w) ∧
      OJpsRel sig rt ρ S' (env.bind x v) S' S'.2.2 jps jpsO :=
  ⟨finv_fresh hF hf hp hK (by simpa using hF.2.2.2.2.1), envRel_fresh hF.1 hE hf hv, ojps_fresh hF.1 hf hJ⟩

theorem osim_letOp {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {dst : VarId} {ty : LNIRType} {op : PrimOp} {args : List VarId} {argVals : List Val} {v : Val}
    {k : Code} {Q : Val → Heap → Prop} (hm : args.mapM env.lookup? = some argVals)
    (he : evalPrimOp op argVals h = some v) (ih : OMotive progO sig rt (env.bind dst v) jps h k Q) :
    OMotive progO sig rt env jps h (.letOp dst ty op args k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨hu, hS⟩ := hS
  obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y hy => not_dead_of_usable (hu y hy)) hm
  obtain ⟨w, he', hv⟩ := evalPrimOp_rel H hvs he
  split at hS
  · rename_i S' hM
    have key : FInv S' R (env.bind dst v) h ∧ EnvRel ρ (deadOf S') (env.bind dst v) (envO.bind dst w) ∧
        OJpsRel sig rt ρ S' (env.bind dst v) S' S'.2.2 jps jpsO := by
      split at hM
      · rename_i x
        obtain ⟨u, rfl, hx⟩ := mapM_single hm
        have := evalPrimOp_copy he
        simp only [List.cons.injEq, and_true] at this; subst this
        exact ⟨finv_alias hF hM hx, envRel_step hE (fun z _ => dead_alias hM z) hv, ojps_alias hM hJ⟩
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
    exact .letOp hm' he' (ih key.1 hP h0 hr hd H key.2.1 (inRange_bind hIR dst hv) hJR key.2.2 hS)
  · cases hS

end LeanNative.Proofs.Passes.Own
