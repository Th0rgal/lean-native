import LeanNative.Analysis.AiPccJoin
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.Passes.AiPccProofs

/-!
# Soundness of `AiPcc` at `LNIR0` join points (`LeanNative.Proofs.Passes.AiPccJoinProofs`)

Kernel-checked (`0 sorryAx`, `0 native_decide`, ordinary kernel axioms only) theorems for
`LeanNative.Analysis.AiPccJoin`, stated against the clean-room `OmniEval` big-step semantics:

* `ana_sound`: if the single-pass checker accepts `c` (returning the guard-elided `c'`) under a
  certificate whose join-point closures are in good standing, then every `OmniEval` derivation of
  `c` yields one of `c'` with the same postcondition: the `jp` case (the declared closure satisfies
  its certified invariant) and the `jmp` case (the bound parameters land inside the invariant)
  are discharged here.
* `certify_refines`: the checker's verdict is an `RefinesOn` refinement `c ⊑ c'` (the same form as
  `RefinesOn.guard_intro`, with every proved guard's `hSafe` / `hFast` obligation discharged by
  `gdA_sound`).
* `Abst.widen_sound` / `Abst.widen_rank`: widening over-approximates both arguments and
  either stabilizes or strictly lowers the finite rank (termination of widening chains).
-/

namespace LeanNative.Proofs.Passes.AiPccJoinProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Analysis
open LeanNative.Analysis.AiPccJoin
open LeanNative.Proofs.Passes

/-! ## Variable environments -/

theorem find_filter_ne (env : VarEnv) {x y : VarId} (hne : y ≠ x) :
    (env.filter (·.1 != x)).find? (·.1 == y) = env.find? (·.1 == y) := by
  induction env with
  | nil => rfl
  | cons a r ih =>
    rw [List.filter_cons]
    by_cases ha : a.1 = x
    · have h1 : (x == y) = false := by simpa using Ne.symm hne
      simp [ha, h1, ih]
    · simp [ha, List.find?_cons, ih]

theorem lookup_bind (env : VarEnv) (x y : VarId) (v : Val) :
    (env.bind x v).lookup? y = if y = x then some v else env.lookup? y := by
  unfold VarEnv.bind VarEnv.lookup?
  by_cases h : y = x
  · subst h; simp
  · have : (x == y) = false := by simpa using Ne.symm h
    simp [this, find_filter_ne env h, h]

theorem mapM_cons_some {f : VarId → Option Val} {a : VarId} {as : List VarId} {vs : List Val}
    (h : (a :: as).mapM f = some vs) :
    ∃ v vs', f a = some v ∧ as.mapM f = some vs' ∧ vs = v :: vs' := by
  simp only [List.mapM_cons] at h
  cases ha : f a with
  | none => simp [ha] at h
  | some v =>
    cases hr : as.mapM f with
    | none => simp [ha, hr] at h
    | some vs' => simp [ha, hr] at h; exact ⟨v, vs', rfl, rfl, h.symm⟩

/-! ## Words -/

theorem i64_clamp (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  simp only [ScalarTy.clamp, ScalarTy.mask64]
  have : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [this, BitVec.and_allOnes]

theorem toNat_lt (x : BitVec 64) : x.toNat < 2 ^ wordBits := x.isLt

theorem wand_toNat (a b : BitVec 64) : wand a.toNat b.toNat = (a &&& b).toNat := by
  unfold wand
  rw [BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (toNat_lt b))

theorem wadd_toNat (a b : BitVec 64) : wadd a.toNat b.toNat = (a + b).toNat := by
  unfold wadd wordBits
  rw [BitVec.toNat_add]

theorem wsub_toNat (a b : BitVec 64) : wsub a.toNat b.toNat = (a - b).toNat := by
  unfold wsub wadd wneg wordBits
  rw [BitVec.toNat_sub, Nat.mod_eq_of_lt b.isLt, Nat.add_mod_mod, Nat.add_comm]

/-- Every concretization of a `Tnum` is at least its known-1 bits. -/
theorem tnumMin_le {t : Tnum} {v : Nat} (h : t.mem v) : tnumMin t ≤ v := by
  refine Nat.le_of_testBit fun i hi => ?_
  unfold tnumMin at hi
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  have hlt : i < wordBits := by
    refine Nat.lt_of_not_le fun hge => ?_
    have h0 : (wnot t.mask).testBit i = false := by
      unfold wnot
      rw [Nat.testBit_mod_two_pow]
      simp [Nat.not_lt.mpr hge]
    rw [h0] at hi
    exact Bool.false_ne_true hi.2
  have hm : t.mask.testBit i = false := by
    have h2 := hi.2
    rw [wnot_testBit _ hlt] at h2
    simpa using h2
  rw [h i hlt hm]
  exact hi.1

/-! ## Concretization -/

theorem AVal_top (o : Option Val) : AVal Abst.top o := by
  intro h
  simp [Abst.top] at h

theorem AVal_mono {a b : Abst} {o : Option Val} (ha : AVal a o) (h : a.leB b = true) :
    AVal b o := by
  intro hb
  have hai : a.init = .init := by
    simp only [Abst.leB, Bool.and_eq_true] at h
    have h4 := h.2
    rw [hb] at h4
    cases hc : a.init <;> simp_all [Init.leB]
  obtain ⟨bv, ho, hm⟩ := ha hai
  exact ⟨bv, ho, Abst.leB_sound h _ _ hm⟩

theorem AVal_init {a : Abst} {o : Option Val} (ha : AVal a o) (hi : isInit a = true) :
    ∃ bv : BitVec 64, o = some (.word .i64 bv) ∧ a.mem bv.toNat true := by
  apply ha
  simpa [isInit] using hi

theorem rd_AVal {n : Nat} {ρ : AEnv} {env : VarEnv} (hg : Gam n ρ env) (x : VarId) :
    AVal (rd n ρ x) (env.lookup? x) := by
  unfold rd
  split
  · exact hg x ‹_›
  · exact AVal_top _

theorem Gam_set {n : Nat} {ρ : AEnv} {env : VarEnv} {a : Abst} {v : Val} (hg : Gam n ρ env)
    (ha : AVal a (some v)) (dst : VarId) : Gam n (ρ.set dst a) (env.bind dst v) := by
  intro x hx
  rw [lookup_bind]
  unfold AEnv.set
  by_cases h : x = dst
  · subst h
    simp only [↓reduceIte]
    exact ha
  · simp only [h, ↓reduceIte]
    exact hg x hx

theorem Gam_top (n : Nat) (env : VarEnv) : Gam n AEnv.top env := fun _ _ => AVal_top _

/-! ## Transfers -/

theorem litA_sound (lit : Lit) : AVal (litA lit) (some (evalLit lit)) := by
  unfold litA
  split
  · rename_i bits
    intro _
    refine ⟨bits, by simp [evalLit, i64_clamp], ?_⟩
    exact Abst.mem_ofConst (toNat_lt bits)
  · exact AVal_top _

theorem bin_sound {f : Abst → Abst → Abst} {a b : Abst} {va vb v : Option Val}
    (ha : AVal a va) (hb : AVal b vb)
    (hf : ∀ x y : BitVec 64, va = some (.word .i64 x) → vb = some (.word .i64 y) →
      a.mem x.toNat true → b.mem y.toNat true → AVal (f a b) v) :
    AVal (bin f a b) v := by
  unfold bin
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    obtain ⟨x, hx, hmx⟩ := AVal_init ha h.1
    obtain ⟨y, hy, hmy⟩ := AVal_init hb h.2
    exact hf x y hx hy hmx hmy
  · exact AVal_top _

theorem opA_sound {n : Nat} {ρ : AEnv} {env : VarEnv} {h : Heap} (hg : Gam n ρ env)
    {op : PrimOp} {args : List VarId} {vs : List Val} {v : Val}
    (hargs : args.mapM env.lookup? = some vs) (hop : evalPrimOp op vs h = some v) :
    AVal (opA n ρ op args) (some v) := by
  unfold opA
  split
  · rename_i a
    split
    · obtain ⟨va, vs', hva, hvs, rfl⟩ := mapM_cons_some hargs
      simp at hvs
      subst hvs
      have h1 := rd_AVal hg a
      rw [hva] at h1
      simp only [evalPrimOp] at hop
      split at hop
      · simp at hop; subst hop; exact h1
      · simp at hop
    · exact AVal_top _
  · rename_i a b
    obtain ⟨va, vs', hva, hvs, rfl⟩ := mapM_cons_some hargs
    obtain ⟨vb, vs'', hvb, hvs', rfl⟩ := mapM_cons_some hvs
    simp at hvs'
    subst hvs'
    refine bin_sound (rd_AVal hg a) (rd_AVal hg b) fun x y hx hy hmx hmy => ?_
    rw [hva] at hx; rw [hvb] at hy
    simp only [Option.some.injEq] at hx hy
    subst hx hy
    simp [evalPrimOp, i64_clamp] at hop
    obtain ⟨_, rfl⟩ := hop
    intro _
    refine ⟨x &&& y, rfl, ?_⟩
    rw [← wand_toNat]
    exact Abst.band_sound hmx hmy
  · rename_i a b
    obtain ⟨va, vs', hva, hvs, rfl⟩ := mapM_cons_some hargs
    obtain ⟨vb, vs'', hvb, hvs', rfl⟩ := mapM_cons_some hvs
    simp at hvs'
    subst hvs'
    refine bin_sound (rd_AVal hg a) (rd_AVal hg b) fun x y hx hy hmx hmy => ?_
    rw [hva] at hx; rw [hvb] at hy
    simp only [Option.some.injEq] at hx hy
    subst hx hy
    simp [evalPrimOp, i64_clamp] at hop
    obtain ⟨_, rfl⟩ := hop
    intro _
    refine ⟨x + y, rfl, ?_⟩
    rw [← wadd_toNat]
    exact Abst.add_sound hmx hmy
  · rename_i a b
    obtain ⟨va, vs', hva, hvs, rfl⟩ := mapM_cons_some hargs
    obtain ⟨vb, vs'', hvb, hvs', rfl⟩ := mapM_cons_some hvs
    simp at hvs'
    subst hvs'
    refine bin_sound (rd_AVal hg a) (rd_AVal hg b) fun x y hx hy hmx hmy => ?_
    rw [hva] at hx; rw [hvb] at hy
    simp only [Option.some.injEq] at hx hy
    subst hx hy
    simp [evalPrimOp, i64_clamp] at hop
    obtain ⟨_, rfl⟩ := hop
    intro _
    refine ⟨x - y, rfl, ?_⟩
    rw [← wsub_toNat]
    exact Abst.sub_sound hmx hmy
  · exact AVal_top _

/-- Guard discharge is sound: a proved guard evaluates to `some true` (the `hSafe` and `hFast`
    premises of `RefinesOn.guard_intro`). -/
theorem gdA_sound {n : Nat} {ρ : AEnv} {env : VarEnv} (h : Heap) (hg : Gam n ρ env) :
    ∀ cond, gdA n ρ cond = true → evalGuard cond env h = some true
  | .constBool b, hd => by simp only [gdA] at hd; simp [evalGuard, hd]
  | .wordUlt ty a b, hd => by
    cases ty <;> simp only [gdA, Bool.false_eq_true] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨ha, hb⟩, hlt⟩ := hd
    obtain ⟨x, hx, hmx⟩ := AVal_init (rd_AVal hg a) ha
    obtain ⟨y, hy, hmy⟩ := AVal_init (rd_AVal hg b) hb
    simp only [evalGuard, hx, hy, i64_clamp]
    have h1 := tnumMax_mem_le hmx.2.1 hmx.1
    have h2 := tnumMin_le hmy.2.1
    have h3 : x.toNat < y.toNat := by omega
    simp [BitVec.ult, h3]
    rfl
  | .nonZero ty a, hd => by
    cases ty <;> simp only [gdA, Bool.false_eq_true] at hd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
    obtain ⟨ha, hnz⟩ := hd
    obtain ⟨x, hx, hmx⟩ := AVal_init (rd_AVal hg a) ha
    simp only [evalGuard, hx, i64_clamp]
    have h2 := tnumMin_le hmx.2.1
    have hx0 : x ≠ 0#64 := by
      intro h0
      subst h0
      simp at h2
      exact hnz h2
    simp [hx0]
    rfl
  | .conj g1 g2, hd => by
    simp only [gdA, Bool.and_eq_true] at hd
    simp [evalGuard, gdA_sound h hg g1 hd.1, gdA_sound h hg g2 hd.2]
  | .varTrue _, hd => by simp [gdA] at hd
  | .wordEq _ _ _, hd => by simp [gdA] at hd
  | .hasTag _ _, hd => by simp [gdA] at hd
  | .isUniqueObj _, hd => by simp [gdA] at hd
  | .ptrDisjoint _ _, hd => by simp [gdA] at hd

theorem declOk_sound {C : JpCert} {ρ : AEnv} {env : VarEnv} {id : JoinPointId}
    {params : List Param} (hd : declOk C ρ id params = true) (hg : Gam C.n ρ env) :
    params.map (·.id) = C.params id ∧
      ∀ x, x < C.n → x ∉ params.map (·.id) → AVal (C.inv id x) (env.lookup? x) := by
  simp only [declOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.contains_iff_mem] at hd
  refine ⟨hd.1, fun x hx hnx => ?_⟩
  rcases hd.2 x hx with hm | hle
  · exact absurd hm hnx
  · exact AVal_mono (hg x hx) hle

/-- `jmp` parameter binding lands inside the target invariant. -/
theorem bind_sound {n : Nat} {ρ J : AEnv} {env : VarEnv} (hg : Gam n ρ env) :
    ∀ (ps : List Param) (as : List VarId) (vs : List Val) (env0 env' : VarEnv),
      argsLe n ρ J (ps.map (·.id)) as = true → as.mapM env.lookup? = some vs →
      (∀ x, x < n → x ∉ ps.map (·.id) → AVal (J x) (env0.lookup? x)) →
      bindParamList ps vs env0 = some env' → Gam n J env'
  | [], as, vs, env0, env', hle, hm, hc, hb => by
    cases as with
    | nil =>
      simp only [List.mapM_nil] at hm
      cases hm
      simp only [bindParamList, Option.some.injEq] at hb
      subst hb
      exact fun x hx => hc x hx (by simp)
    | cons a as => simp [argsLe] at hle
  | p :: ps, as, vs, env0, env', hle, hm, hc, hb => by
    cases as with
    | nil => simp [argsLe] at hle
    | cons a as =>
      simp only [List.map_cons, argsLe, Bool.and_eq_true] at hle
      obtain ⟨v, vs', hv, hvs, rfl⟩ := mapM_cons_some hm
      simp only [bindParamList] at hb
      refine bind_sound hg ps as vs' (env0.bind p.id v) env' hle.2 hvs ?_ hb
      intro x hx hnx
      rw [lookup_bind]
      by_cases hxp : x = p.id
      · subst hxp
        simp only [↓reduceIte]
        have h1 := rd_AVal hg a
        rw [hv] at h1
        exact AVal_mono h1 hle.1
      · simp only [hxp, ↓reduceIte]
        exact hc x hx (by simp [hxp, hnx])

/-! ## Join-point environments -/

theorem eE_id (C : JpCert) (e : JPEntry) : (eE C e).id = e.id := by
  cases e; rfl

theorem eE_mk (C : JpCert) (id : JoinPointId) (ps : List Param) (cap : VarEnv)
    (cj : List JPEntry) (body : Code) :
    eE C (.mk id ps cap cj body) = .mk id ps cap (eL C cj) ((ana C (C.inv id) body).getD body) := by
  simp [eE]

theorem eL_cons (C : JpCert) (e : JPEntry) (r : List JPEntry) :
    eL C (e :: r) = eE C e :: eL C r := by
  simp [eL]

theorem eL_filter (C : JpCert) (id : JoinPointId) : ∀ l : List JPEntry,
    eL C (l.filter fun e => e.id != id) = (eL C l).filter fun e => e.id != id
  | [] => by simp [eL]
  | e :: r => by
    rw [List.filter_cons, eL_cons, List.filter_cons, eE_id]
    split
    · rw [eL_cons, eL_filter C id r]
    · exact eL_filter C id r

theorem eL_find (C : JpCert) (id : JoinPointId) : ∀ (l : List JPEntry) (e : JPEntry),
    l.find? (fun e => e.id == id) = some e → (eL C l).find? (fun e => e.id == id) = some (eE C e)
  | [], _, h => by simp at h
  | x :: r, e, h => by
    rw [eL_cons, List.find?_cons, eE_id]
    rw [List.find?_cons] at h
    cases hx : x.id == id
    · rw [hx] at h
      simp only at h ⊢
      exact eL_find C id r e h
    · rw [hx] at h
      simp only [Option.some.injEq] at h ⊢
      rw [h]

theorem GoodL_cons {C : JpCert} {e : JPEntry} {r : List JPEntry} :
    GoodL C (e :: r) ↔ GoodE C e ∧ GoodL C r := by
  simp [GoodL]

theorem GoodE_mk {C : JpCert} {id : JoinPointId} {ps : List Param} {cap : VarEnv}
    {cj : List JPEntry} {body : Code} :
    GoodE C (.mk id ps cap cj body) ↔
      (ps.map (·.id) = C.params id ∧
        (∀ x, x < C.n → x ∉ ps.map (·.id) → AVal (C.inv id x) (cap.lookup? x)) ∧
        (ana C (C.inv id) body).isSome = true ∧ GoodL C cj) := by
  simp [GoodE]

theorem GoodL_mem {C : JpCert} : ∀ {l : List JPEntry} {e : JPEntry}, GoodL C l → e ∈ l → GoodE C e
  | [], _, _, h => by simp at h
  | x :: r, e, hg, h => by
    rw [GoodL_cons] at hg
    rcases List.mem_cons.mp h with rfl | h
    · exact hg.1
    · exact GoodL_mem hg.2 h

theorem GoodL_filter {C : JpCert} (p : JPEntry → Bool) :
    ∀ {l : List JPEntry}, GoodL C l → GoodL C (l.filter p)
  | [], _ => by simp [GoodL]
  | x :: r, hg => by
    rw [GoodL_cons] at hg
    rw [List.filter_cons]
    split
    · exact GoodL_cons.mpr ⟨hg.1, GoodL_filter p hg.2⟩
    · exact GoodL_filter p hg.2

/-! ## The checker refines `OmniEval` -/

/-- **Soundness of the join-point checker.**  If `ana` accepts `c` under `ρ` (returning `c'`),
    `ρ` covers the variable environment, and every live join-point closure agrees with the
    certificate, then each `OmniEval` derivation of `c` gives one of `c'` (against the elided
    join-point environment) with the same postcondition. -/
theorem ana_sound {prog : ProgEnv} (C : JpCert) {env : VarEnv} {jps : JPEnv} {h : Heap}
    {c : Code} {Q : Val → Heap → Prop} (hEval : OmniEval prog env jps h c Q) :
    ∀ ρ c', ana C ρ c = some c' → Gam C.n ρ env → GoodL C jps →
      OmniEval prog env (eL C jps) h c' Q := by
  induction hEval with
  | ret hx hwf hQ =>
    intro ρ c' ha _ _
    simp only [ana, Option.some.injEq] at ha
    subst ha
    exact .ret hx hwf hQ
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .letLit (ih _ _ hk (Gam_set hg (litA_sound lit) dst) hj)
  | @letOp env jps h dst ty op args argVals v k Q hArgs hOp _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .letOp hArgs hOp (ih _ _ hk (Gam_set hg (opA_sound hg hArgs hOp) dst) hj)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hOb hSc hAl _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .alloc hOb hSc hAl (ih _ _ hk (Gam_set hg (AVal_top _) dst) hj)
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q
      hSl hOb hSc hRe _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .reuse hSl hOb hSc hRe (ih _ _ hk (Gam_set hg (AVal_top _) dst) hj)
  | rcInc hSrc hInc _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .rcInc hSrc hInc (ih _ _ hk hg hj)
  | rcDec hSrc hDec _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .rcDec hSrc hDec (ih _ _ hk hg hj)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid
      hArgs hFn hBind hBody _ _ ihK =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .callInternal hArgs hFn hBind hBody
      (fun v hMid hq => ihK v hMid hq _ _ hk (Gam_set hg (AVal_top _) dst) hj)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hArgs hFn hExt _ ihK =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .callExtern hArgs hFn hExt
      (fun v hMid hq => ihK v hMid hq _ _ hk (Gam_set hg (AVal_top _) dst) hj)
  | cases _ _ _ _ =>
    intro ρ c' ha _ _
    simp [ana] at ha
  | @jp env jps h id params body k Q _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    by_cases hd : declOk C ρ id params = true
    · simp only [hd, ↓reduceIte] at ha
      cases hb : ana C (C.inv id) body with
      | none => simp [hb] at ha
      | some b =>
        cases hk : ana C ρ k with
        | none => simp [hb, hk] at ha
        | some k' =>
          simp only [hb, hk, Option.some.injEq] at ha
          subst ha
          obtain ⟨hp, hcap⟩ := declOk_sound hd hg
          have hgood : GoodL C (JPEntry.mk id params env jps body :: jps.filter fun e => e.id != id) :=
            GoodL_cons.mpr ⟨GoodE_mk.mpr ⟨hp, hcap, by simp [hb], hj⟩, GoodL_filter _ hj⟩
          have hk' := ih ρ k' hk hg hgood
          rw [eL_cons, eE_mk, hb, Option.getD_some, eL_filter] at hk'
          exact .jp hk'
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at ha
      exact absurd ha (by simp)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hArgs hFind hBind _ ihBody =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    split at ha
    · rename_i hal
      simp only [Option.some.injEq] at ha
      subst ha
      have hgE := GoodL_mem hj (List.mem_of_find?_eq_some hFind)
      obtain ⟨hp, hcap, hsome, hcj⟩ := GoodE_mk.mp hgE
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
      rw [← hp] at hal
      have hgam := bind_sound hg params args argVals capEnv env' hal hArgs hcap hBind
      have hgood : GoodL C (JPEntry.mk id params capEnv capJps body ::
          capJps.filter fun e => e.id != id) :=
        GoodL_cons.mpr ⟨hgE, GoodL_filter _ hcj⟩
      have hB := ihBody (C.inv id) b' hb' hgam hgood
      rw [eL_cons, eE_mk, hb', Option.getD_some, eL_filter] at hB
      have hF := eL_find C id jps _ hFind
      rw [eE_mk, hb', Option.getD_some] at hF
      exact .jmp hArgs hF hBind hB
    · simp at ha
  | @guardTrue env jps h cond fast refFallback Q hgt _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    split at ha
    · exact ih ρ c' ha hg hj
    · cases hf : ana C ρ fast with
      | none => simp [hf] at ha
      | some f =>
        cases hr : ana C ρ refFallback with
        | none => simp [hf, hr] at ha
        | some r =>
          simp only [hf, hr, Option.some.injEq] at ha
          subst ha
          exact .guardTrue hgt (ih ρ f hf hg hj)
  | @guardFalse env jps h cond fast refFallback Q hgf _ ih =>
    intro ρ c' ha hg hj
    simp only [ana] at ha
    split at ha
    · rename_i hd
      rw [gdA_sound h hg cond hd] at hgf
      simp at hgf
    · cases hf : ana C ρ fast with
      | none => simp [hf] at ha
      | some f =>
        cases hr : ana C ρ refFallback with
        | none => simp [hf, hr] at ha
        | some r =>
          simp only [hf, hr, Option.some.injEq] at ha
          subst ha
          exact .guardFalse hgf (ih ρ r hr hg hj)

/-- **PCC verdict ⇒ refinement.**  A certified `c` refines its guard-elided `c'` on every input
    covered by the entry environment (`RefinesOn`, as in `RefinesOn.guard_intro`). -/
theorem certify_refines {prog : ProgEnv} {C : JpCert} {ρ0 : AEnv} {c c' : Code}
    (h : certify C ρ0 c = some c') :
    RefinesOn prog prog (fun _ env _ => Gam C.n ρ0 env) c c' := by
  intro _ env hp _ hAdm _ hEval
  have := ana_sound C hEval ρ0 c' h hAdm (by simp [GoodL])
  simpa [eL] using this

/-- With the top entry environment the refinement holds on every input. -/
theorem certify_refines_top {prog : ProgEnv} {C : JpCert} {c c' : Code}
    (h : certify C AEnv.top c = some c') :
    RefinesOn prog prog (fun _ _ _ => True) c c' := by
  intro roots env hp Q _ hObs hEval
  exact certify_refines h roots env hp Q (Gam_top _ _) hObs hEval

/-! ## Widening -/

theorem Tnum.mem_top {v : Nat} : Tnum.top.mem v := by
  intro i hi hm
  simp [Tnum.top, wordMask, Nat.testBit_two_pow_sub_one, hi] at hm

theorem StridedCong.mem_top {v : Nat} : StridedCong.top.mem v := by
  simp [StridedCong.top, StridedCong.mem, Nat.mod_one]

/-- Widening over-approximates both of its arguments. -/
theorem Abst.widen_sound {a b : Abst} {v : Nat} {f : Bool} (h : a.mem v f ∨ b.mem v f) :
    (Abst.widen a b).mem v f := by
  have hv : v < 2 ^ wordBits := by rcases h with h | h <;> exact h.1
  refine ⟨hv, ?_, ?_, ?_, ?_⟩
  · simp only [Abst.widen]
    split
    · rename_i hle
      rcases h with h | h
      · exact h.2.1
      · exact Tnum.leB_sound hle _ h.2.1
    · exact Tnum.mem_top
  · simp only [Abst.widen]
    split
    · rename_i hle
      rcases h with h | h
      · exact h.2.2.1
      · exact WInt.leB_sound hle _ h.2.2.1
    · exact WInt.mem_top hv
  · simp only [Abst.widen]
    split
    · rename_i hle
      rcases h with h | h
      · exact h.2.2.2.1
      · exact StridedCong.leB_sound hle _ h.2.2.2.1
    · exact StridedCong.mem_top
  · simp only [Abst.widen]
    rcases h with h | h
    · exact Init.join_sound (Or.inl h.2.2.2.2)
    · exact Init.join_sound (Or.inr h.2.2.2.2)

theorem AEnv.widen_sound {ρ ρ' : AEnv} {σ : CEnv} (h : ∀ x, (ρ x).mem (σ.val x) (σ.init x) ∨
    (ρ' x).mem (σ.val x) (σ.init x)) : (AEnv.widen ρ ρ').mem σ :=
  fun x => Abst.widen_sound (h x)

/-- Widening chains terminate: each step either stabilizes or strictly lowers the rank (at most
    four strict steps per variable). -/
theorem Abst.widen_rank (a b : Abst) :
    Abst.widen a b = a ∨ Abst.rank (Abst.widen a b) < Abst.rank a := by
  rcases a with ⟨t, w, s, i⟩
  simp only [Abst.widen, Abst.rank, Abst.mk.injEq]
  by_cases ht : b.tnum.leB t = true <;> by_cases hw : b.wint.leB w = true <;>
    by_cases hs : b.stride.leB s = true <;>
    by_cases ht' : t = Tnum.top <;> by_cases hw' : w = WInt.top <;>
    by_cases hs' : s = StridedCong.top <;>
    cases i <;> cases hi : b.init <;> simp_all [Init.join] <;> omega

/-! ## Witness and mutants (kernel-checked) -/

/-- The solver certifies the `jp` / `jmp` shift-mask loop and elides its guard. -/
theorem witnessLoop_certified :
    (certify witnessCert AEnv.top witnessLoop).map hasGuard = some false := by
  decide +kernel

/-- End-to-end: the guard-free loop refines the original on every input. -/
theorem witnessLoop_refines :
    ∃ c', certify witnessCert AEnv.top witnessLoop = some c' ∧ hasGuard c' = false ∧
      ∀ prog, RefinesOn prog prog (fun _ _ _ => True) witnessLoop c' := by
  have hw := witnessLoop_certified
  cases h : certify witnessCert AEnv.top witnessLoop with
  | none => rw [h] at hw; exact absurd hw (by simp)
  | some c' =>
    rw [h] at hw
    exact ⟨c', rfl, by simpa using hw, fun _ => certify_refines_top h⟩

/-- Widening at the cutpoint: the solver certifies the doubling loop (guard elided) in 4 rounds. -/
theorem doublingLoop_certified :
    (certify (solve 8 AEnv.top doublingLoop 4) AEnv.top doublingLoop).map hasGuard =
      some false := by
  decide +kernel

/-- Mutant: with mask `127` the guard `x <u 64` is not provable, so it is kept. -/
theorem mutant_mask127_guard_kept :
    (certify (solve 8 AEnv.top (maskLoop 127) 8) AEnv.top (maskLoop 127)).map hasGuard =
      some true := by
  decide +kernel

/-- Mutant: a forged invariant (loop variable pinned to `0`) fails the `jmp` back-edge check. -/
theorem mutant_forged_invariant_rejected : certify forgedCert AEnv.top witnessLoop = none := by
  decide +kernel

/-! ## Terminating witness (non-vacuous, kernel-checked)

`witnessLoop` has no exit, so it has no `OmniEval` derivation and `witnessLoop_refines` alone is
vacuous.  `termWitnessLoop` terminates with `3`; the theorems below show that the certified code
is reached by a real derivation and still returns `3`, and that the same semantic setting rejects
a wrong-value mutant (`¬ RefinesOn`). -/

/-- One deterministic `OmniEval` step on closed concrete code. -/
macro "omni_step" : tactic =>
  `(tactic| first
    | refine OmniEval.letLit ?_
    | refine OmniEval.letOp rfl rfl ?_
    | refine OmniEval.jp ?_
    | refine OmniEval.jmp rfl rfl rfl ?_
    | refine OmniEval.guardTrue rfl ?_
    | refine OmniEval.guardFalse rfl ?_
    | exact OmniEval.ret rfl rfl rfl)

/-- A value-equality postcondition on a word is observationally closed. -/
theorem obsClosed_word (w : BitVec 64) : ObsClosed [] (fun v _ => v = .word .i64 w) := by
  intro v1 h1 v2 h2 hE hQ
  subst hQ
  simp only [ObsEquiv, observe, List.map_nil, Prod.mk.injEq, and_true] at hE
  cases v2 with
  | word ty b =>
    simp only [denote, denoteAux, Option.some.injEq, ValTree.word.injEq] at hE
    obtain ⟨rfl, hb⟩ := hE
    rw [i64_clamp, i64_clamp] at hb
    rw [hb]
  | imm t => simp [denote, denoteAux] at hE
  | unit => simp [denote, denoteAux] at hE
  | ptr a =>
    simp only [denote, denoteAux] at hE
    cases hl : h2.lookup? a with
    | none => simp [hl] at hE
    | some o =>
      cases hc : denoteListAux h2.cells.length h2 o.objs with
      | none => simp [hl, hc] at hE
      | some cs => simp [hl, hc] at hE

/-- The terminating witness evaluates to `3` (a concrete four-iteration `OmniEval` derivation). -/
theorem termWitnessLoop_evaluates (prog : ProgEnv) (h : Heap) :
    OmniEval prog [] [] h termWitnessLoop (fun v _ => v = .word .i64 3#64) := by
  unfold termWitnessLoop countLoop
  repeat omni_step

/-- The wrong-bound mutant evaluates to `4`. -/
theorem termMutantLoop_evaluates (prog : ProgEnv) (h : Heap) :
    OmniEval prog [] [] h termMutantLoop (fun v _ => v = .word .i64 4#64) := by
  unfold termMutantLoop countLoop
  repeat omni_step

/-- The solver certifies the terminating witness: two guards become one (the inner shift-mask
    guard `(i &&& 63) <u 64` is elided, the loop exit guard `i <u 3` is kept). -/
theorem termWitnessLoop_certified :
    guardCount termWitnessLoop = 2 ∧
      (certify termWitnessCert AEnv.top termWitnessLoop).map guardCount = some 1 ∧
      (certify termWitnessCert AEnv.top termWitnessLoop).map (· == termWitnessOpt) = some true := by
  decide +kernel

/-- **Non-vacuous positive witness.**  The certified, guard-elided code `c'` is reached by a real
    `OmniEval` derivation (through `certify_refines_top`) and still returns `3`. -/
theorem termWitnessLoop_refines_evaluates :
    ∃ c', certify termWitnessCert AEnv.top termWitnessLoop = some c' ∧ guardCount c' = 1 ∧
      (c' == termWitnessOpt) = true ∧
      ∀ prog h, OmniEval prog [] [] h termWitnessLoop (fun v _ => v = .word .i64 3#64) ∧
        OmniEval prog [] [] h c' (fun v _ => v = .word .i64 3#64) := by
  obtain ⟨_, hg, he⟩ := termWitnessLoop_certified
  cases hc : certify termWitnessCert AEnv.top termWitnessLoop with
  | none => rw [hc] at hg; exact absurd hg (by simp)
  | some c' =>
    rw [hc] at hg he
    refine ⟨c', rfl, by simpa using hg, by simpa using he, fun prog h => ?_⟩
    have hE := termWitnessLoop_evaluates prog h
    exact ⟨hE, certify_refines_top hc [] [] h _ trivial (obsClosed_word _) hE⟩

/-- **Non-vacuity mutant.**  On the same terminating program, changing the exit bound to `4`
    is not a refinement: the reference returns `3` and the mutant returns `4`. -/
theorem termMutantLoop_not_refines :
    ¬ RefinesOn {} {} (fun _ _ _ => True) termWitnessLoop termMutantLoop := by
  intro hR
  have hM := hR [] [] {} _ trivial (obsClosed_word 3#64) (termWitnessLoop_evaluates {} {})
  have hBoth := OmniEval.conj (ExternDet.empty []) hM (termMutantLoop_evaluates {} {})
  obtain ⟨v, _, h3, h4⟩ := OmniEval.nonempty (ExternSerial.empty []) hBoth
  rw [h3] at h4
  exact absurd h4 (by decide)

/-- **Non-vacuity mutant.**  Replacing the terminating witness by `unreachable` is not a
    refinement (the witness has a derivation, `unreachable` has none). -/
theorem termWitnessLoop_unreachable_not_refines :
    ¬ RefinesOn {} {} (fun _ _ _ => True) termWitnessLoop .unreachable := by
  intro hR
  have hM := hR [] [] {} _ trivial (obsClosed_word 3#64) (termWitnessLoop_evaluates {} {})
  cases hM

end LeanNative.Proofs.Passes.AiPccJoinProofs
