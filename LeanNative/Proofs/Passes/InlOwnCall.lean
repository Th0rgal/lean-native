import LeanNative.Proofs.Passes.InlOwnCases

/-!
# Inlining simulation: calls (`LeanNative.Proofs.Passes.InlOwnCall`)

* `sim_callExt`: an external call stays a call (same oracle, `ProgInl`).
* `sim_callInt`: an internal call is either kept (the callee's optimized body is its inlined copy,
  simulated at depth 3 from fresh counters), or inlined: the arguments are copied into the
  renamed parameters (`copies_eval2`, using the invariant's well-formed arguments) and the callee
  body is simulated as a nested frame, closed by splicing its single return into the
  continuation, or by redirecting its returns to the fresh join point `retJp`.
-/

namespace LeanNative.Proofs.Passes.InlOwn
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.InlineShift (argCopies EnvSub envSub_bind mapM_sub)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem ic_call_inl {n : Nat} {decls : List Decl} {nv nj vo jo : Nat} {dst : VarId} {ty : LNIRType} {fn : String}
    {as : List VarId} {k : Code} {callee : Decl}
    (hfind : decls.find? (fun d => d.name == fn && !d.recursive && d.params.length == as.length &&
      d.retTy == ty) = some callee) :
    ic (n + 1) decls nv nj vo jo (.call dst ty fn as k) =
      let K := ic (n + 1) decls nv nj vo jo k
      let B := ic n (decls.filter (·.name != fn)) (K.2.1 + 1 + callee.maxVar + 1)
        (K.2.2 + 1 + callee.body.maxJp + 1) (K.2.1 + 1) (K.2.2 + 1) callee.body
      let cs := argCopies (K.2.1 + 1) callee.params (as.map (· + vo))
      match spliceSingleRet? (dst + vo) ty K.1 B.1 with
      | some direct => (bindCopies cs direct, B.2)
      | none => (.jp (B.2.2 + 1) [{ id := dst + vo, name := "inl_ret", ty := ty }] K.1
          (bindCopies cs (replaceRetWithJmp (B.2.2 + 1) B.1)), B.2.1, B.2.2 + 2) := by
  simp only [ic, shiftCode]
  rw [il_call]
  simp only [List.length_map, hfind, argCopies]
  rfl

theorem ic_call_noinl {n : Nat} {decls : List Decl} {nv nj vo jo : Nat} {dst : VarId} {ty : LNIRType} {fn : String}
    {as : List VarId} {k : Code}
    (h : n = 0 ∨ decls.find? (fun d => d.name == fn && !d.recursive && d.params.length == as.length &&
      d.retTy == ty) = none) :
    ic n decls nv nj vo jo (.call dst ty fn as k) =
      (.call (dst + vo) ty fn (as.map (· + vo)) (ic n decls nv nj vo jo k).1, (ic n decls nv nj vo jo k).2) := by
  rcases h with rfl | h
  · rfl
  · cases n with
    | zero => rfl
    | succ n =>
      simp only [ic, shiftCode]
      rw [il_call]
      simp only [List.length_map, h]

/-- `copies_eval`, also keeping the caller's variables below `vOff`. -/
theorem copies_eval2 {vOff : Nat} {prog : ProgEnv} {env : VarEnv} {J : JPEnv} {h : Heap} {body : Code}
    {Q : Val → Heap → Prop} :
    ∀ {ps : List Param} {args : List VarId} {vs : List Val} {envP envP' envA : VarEnv},
      bindParamList ps vs envP = some envP' → args.mapM env.lookup? = some vs →
      (∀ v ∈ vs, valWellFormed h v = true) → (∀ a ∈ args, a < vOff) → EnvSub vOff envP envA →
      (∀ x, x < vOff → envA.lookup? x = env.lookup? x) →
      (∀ envA', EnvSub vOff envP' envA' → (∀ x, x < vOff → envA'.lookup? x = env.lookup? x) →
        OmniEval prog envA' J h body Q) →
      OmniEval prog envA J h (bindCopies (argCopies vOff ps args) body) Q
  | [], [], [], envP, envP', envA, hb, _, _, _, hE, hAg, hK => by
    simp only [bindParamList, Option.some.injEq] at hb
    subst hb
    exact hK envA hE hAg
  | p :: ps, a :: args, v :: vs, envP, envP', envA, hb, hm, hw, ha, hE, hAg, hK => by
    simp only [bindParamList] at hb
    obtain ⟨v', vs', hv', hr, hvs⟩ := mapM_cons_some hm
    cases hvs
    simp only [argCopies, List.zip_cons_cons, List.map_cons, bindCopies]
    have hav : envA.lookup? a = some v := by
      rw [hAg a (ha a List.mem_cons_self)]; exact hv'
    refine .letOp (argVals := [v]) (v := v) (by simp [List.mapM_cons, hav]) ?_ ?_
    · simp [evalPrimOp, hw v List.mem_cons_self]
    · refine copies_eval2 hb hr (fun w hw' => hw w (List.mem_cons_of_mem _ hw'))
        (fun b hb' => ha b (List.mem_cons_of_mem _ hb')) (envSub_bind hE p.id v) (fun x hx => ?_) hK
      rw [lookup_bind]
      have : x ≠ p.id + vOff := by omega
      simp only [this, ↓reduceIte]
      exact hAg x hx
  | [], _ :: _, _, _, _, _, hb, hm, _, _, _, _, _ => by
    obtain ⟨_, _, _, _, rfl⟩ := mapM_cons_some hm
    simp [bindParamList] at hb
  | _ :: _, [], _, _, _, _, hb, hm, _, _, _, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp [bindParamList] at hb
  | [], [], _ :: _, _, _, _, _, hm, _, _, _, _, _ => by simp at hm

/-- How the optimized program relates to the reference one: same oracle, and every declaration
    is the inlined copy (`inlineDecl`). -/
def ProgInl (progR progO : ProgEnv) : Prop :=
  progO.extCall = progR.extCall ∧
  (∀ fn, progR.decls.find? (·.name == fn) = none → progO.decls.find? (·.name == fn) = none) ∧
  (∀ fn d, progR.decls.find? (·.name == fn) = some d → ∃ d', progO.decls.find? (·.name == fn) = some d' ∧
    d'.params = d.params ∧ d'.body = (inlineCode 3 (progR.decls.filter (fun c => c.name != d.name && !c.recursive))
      (d.maxVar + 1) (d.body.maxJp + 1) d.body).1) ∧
  Canon progR progR.decls

theorem canon_filter {progR : ProgEnv} {l : List Decl} (h : Canon progR l) (p : Decl → Bool) :
    Canon progR (l.filter p) := fun d hd => h d (List.mem_filter.mp hd).1

theorem params_le (d : Decl) : ∀ p ∈ d.params, p.id ≤ d.maxVar := fun _ hp =>
  Nat.le_trans (foldl_param_le 0 hp) (Nat.le_max_left _ _)

theorem domLt_nil (vo nv : Nat) : DomLt vo nv [] := fun x v h => by simp [VarEnv.lookup?] at h

theorem call_maxVar {dst : VarId} {ty : LNIRType} {fn : String} {as : List VarId} {k : Code} :
    dst ≤ (Code.call dst ty fn as k).maxVar ∧ k.maxVar ≤ (Code.call dst ty fn as k).maxVar ∧
      ∀ a ∈ as, a ≤ (Code.call dst ty fn as k).maxVar := by
  simp only [Code.maxVar]
  exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
    fun a ha => Nat.le_trans (le_foldl_max' 0 ha) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))⟩

section
variable {Fr : Type} {progR progO : ProgEnv} {I : Fr → VarEnv → JPEnv → Heap → Code → Prop}
  {Po : Fr → Val → Heap → Prop}

theorem sim_callExt (hI : InvOK progR I Po) (hP : ProgInl progR progO) {envR : VarEnv} {jpsR : JPEnv}
    {h : Heap} {dst : VarId} {ty : LNIRType} {fn : String} {as : List VarId} {vs : List Val} {k : Code}
    {Q Qmid : Val → Heap → Prop} (hm : as.mapM envR.lookup? = some vs)
    (hf : progR.decls.find? (·.name == fn) = none) (hx : progR.extCall fn vs h Qmid)
    (ihk : ∀ v h', Qmid v h' → IMotive progR progO I Po (envR.bind dst v) jpsR h' k Q) :
    IMotive progR progO I Po envR jpsR h (.call dst ty fn as k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have hno : n = 0 ∨ decls.find? (fun d => d.name == fn && !d.recursive && d.params.length == as.length &&
      d.retTy == ty) = none := by
    refine Or.inr (Option.eq_none_iff_forall_ne_some.mpr fun callee hcl => ?_)
    have hn : callee.name = fn := by
      have := List.find?_some hcl; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1
    have := hC callee (List.mem_of_find?_eq_some hcl)
    rw [hn, hf] at this; cases this
  rw [ic_call_noinl hno] at hF5 hJF hc
  rw [modeCode_pre (.call (dst + vo) ty fn (as.map (· + vo))) (fun _ _ _ _ => rfl) (fun _ _ => rfl)] at hc
  obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨hdv, hkv, -⟩ := call_maxVar (dst := dst) (ty := ty) (fn := fn) (as := as) (k := k)
  simp only [Code.maxJp] at hmj
  obtain ⟨Qy, hy, himp⟩ := (hI.2.2.2.2.2.2.2.2.2.1) _ _ _ _ _ _ _ _ _ _ _ hInv hm hf hx
  refine .callExtern (mapM_sub hE hm) (hP.2.1 fn hf) (hP.1 ▸ hy) fun v h' hqy => ?_
  obtain ⟨hq, hIk⟩ := himp v h' hqy
  exact ihk v h' hq F n decls nv nj vo jo JB L M _ jpsO envS jpsS Qo c'' hIk hC (envSub_bind hE dst v)
    (domLt_bind hD (by jomega) _) (by jomega) hmj hJB hL1 hL2 hF5 hJs (modeAt_change hMA (agree_bind _ (by jomega) _) (fun _ _ => rfl) (fun _ _ => rfl)) hJF hRes hc''

theorem sim_callInt (hI : InvOK progR I Po) (hP : ProgInl progR progO) {envR : VarEnv} {jpsR : JPEnv}
    {h : Heap} {dst : VarId} {ty : LNIRType} {fn : String} {as : List VarId} {vs : List Val} {d : Decl}
    {ce : VarEnv} {k : Code} {Q Qmid : Val → Heap → Prop} (hm : as.mapM envR.lookup? = some vs)
    (hf : progR.decls.find? (·.name == fn) = some d) (hb : bindParamList d.params vs [] = some ce)
    (ihb : IMotive progR progO I Po ce [] h d.body Qmid)
    (ihk : ∀ v h', Qmid v h' → IMotive progR progO I Po (envR.bind dst v) jpsR h' k Q) :
    IMotive progR progO I Po envR jpsR h (.call dst ty fn as k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  obtain ⟨F', hIb, hIk⟩ := (hI.2.2.2.2.2.2.2.2.1) _ _ _ _ _ _ _ _ _ _ _ _ hInv hm hf hb
  have hwf := (hI.2.2.2.2.2.2.2.1) _ _ _ _ _ _ _ _ _ _ hInv hm
  obtain ⟨hdv, hkv, hav⟩ := call_maxVar (dst := dst) (ty := ty) (fn := fn) (as := as) (k := k)
  simp only [Code.maxJp] at hmj
  have hmO := mapM_sub hE hm
  by_cases hinl : ∃ n' callee, n = n' + 1 ∧ decls.find? (fun d => d.name == fn && !d.recursive &&
      d.params.length == as.length && d.retTy == ty) = some callee
  · obtain ⟨n', callee, rfl, hfind⟩ := hinl
    have hcn : callee.name = fn := by
      have := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1
    have hd : d = callee := by
      have := hC callee (List.mem_of_find?_eq_some hfind); rw [hcn, hf] at this; exact Option.some.inj this
    subst hd
    rw [ic_call_inl hfind] at hF5 hJF hc
    have gK := grows (n' + 1) decls nv nj (shiftCode vo jo k)
    have gB := grows n' (decls.filter (·.name != fn))
      ((ic (n' + 1) decls nv nj vo jo k).2.1 + 1 + d.maxVar + 1)
      ((ic (n' + 1) decls nv nj vo jo k).2.2 + 1 + d.body.maxJp + 1)
      (shiftCode ((ic (n' + 1) decls nv nj vo jo k).2.1 + 1) ((ic (n' + 1) decls nv nj vo jo k).2.2 + 1) d.body)
    simp only [ic] at gK gB hF5 hJF hc ⊢
    generalize hKe : inlineCode (n' + 1) decls nv nj (shiftCode vo jo k) = K at gK gB hF5 hJF hc
    generalize hBe : inlineCode n' (decls.filter (·.name != fn)) (K.2.1 + 1 + d.maxVar + 1)
      (K.2.2 + 1 + d.body.maxJp + 1) (shiftCode (K.2.1 + 1) (K.2.2 + 1) d.body) = B at gB hF5 hJF hc
    have hdm : d.body.maxVar ≤ d.maxVar := Nat.le_max_right _ _
    have hargs : ∀ a ∈ as.map (· + vo), a < K.2.1 + 1 := fun a ha => by
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha; have := hav b hb'; jomega
    have hDc : DomLt (K.2.1 + 1) (K.2.1 + 1 + d.maxVar + 1) ce :=
      bindParamList_domLt (fun p hp => by have := params_le d p hp; jomega) (domLt_nil _ _) hb
    have hEk : ∀ (env' : VarEnv), (∀ x < K.2.1 + 1, env'.lookup? x = envO.lookup? x) → EnvSub vo envR env' :=
      fun env' hag x w hx => by rw [hag _ (by have := hD x w hx; jomega)]; exact hE x w hx
    cases hs : spliceSingleRet? (dst + vo) ty K.1 B.1 with
    | some direct =>
      simp only [hs] at hF5 hJF hc
      rw [modeCode_splice M _ hs] at hc
      obtain ⟨k'', hk'', hc2⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨Y, hY, rfl⟩ := Option.map_eq_some_iff.mp hc2
      refine copies_eval2 hb hmO hwf hargs (LeanNative.Proofs.Passes.InlineShift.envSub_nil _ _)
        (fun _ _ => rfl) fun envA hEA hAg => ?_
      refine ihb F' n' (decls.filter (·.name != fn)) (K.2.1 + 1 + d.maxVar + 1) (K.2.2 + 1 + d.body.maxJp + 1)
        (K.2.1 + 1) (K.2.2 + 1) (K.2.2 + 1 + d.body.maxJp + 1) (K.2.1 + 1) (some (.inr (dst + vo, ty, k''))) envA
        jpsO envA jpsO Qo Y hIb (canon_filter hC _) hEA hDc (by jomega) (by jomega) (Nat.le_refl _)
        (Nat.le_refl _) (by jomega) (fun e he => (hF5 e he).imp (fun h1 => by jomega)
          (fun h1 => by simp only [ic, hBe]; exact h1))
        (jsR_nil fun e he => (hF5 e he).imp (fun h1 => by jomega) (fun h1 => by jomega)) ⟨fun _ _ => rfl, rfl⟩
        (fun j hj => by cases hj) ?_ (by simp only [ic, hBe]; exact hY)
      intro env' v h' hag ⟨hq, hpo⟩
      have hag' : ∀ x < K.2.1 + 1, env'.lookup? x = envO.lookup? x := fun x hx => (hag x hx).trans (hAg x hx)
      refine ihk v h' hq F (n' + 1) decls nv nj vo jo JB L M _ jpsO envS jpsS Qo k'' (hIk v h' hpo) hC
        (envSub_bind (hEk env' hag') dst v) (domLt_bind hD (by jomega) _) (by jomega) hmj hJB hL1 hL2
        (fun e he => (hF5 e he).imp id (fun h1 => by simp only [ic, hKe]; jomega))
        hJs (modeAt_change hMA (fun x hx => ?_) (fun _ _ => rfl) (fun _ _ => rfl)) (fun j hj => by have := hJF j hj; simp only [ic, hKe]; jomega) hRes
        (by simp only [ic, hKe]; exact hk'')
      have hne : ¬ x = dst + vo := by jomega
      rw [lookup_bind]; simp only [hne, ↓reduceIte]; exact hag' x (by jomega)
    | none =>
      simp only [hs] at hF5 hJF hc
      obtain ⟨hM, k'', hk'', rfl⟩ := modeCode_jp hc
      refine .jp (copies_eval2 hb hmO hwf hargs (LeanNative.Proofs.Passes.InlineShift.envSub_nil _ _)
        (fun _ _ => rfl) fun envA hEA hAg => ?_)
      have hfilt : jpsO.filter (·.id != B.2.2 + 1) = jpsO := List.filter_eq_self.mpr fun e he => by
        have := hF5 e he; simp only [bne_iff_ne, ne_eq]; jomega
      refine ihb F' n' (decls.filter (·.name != fn)) (K.2.1 + 1 + d.maxVar + 1) (K.2.2 + 1 + d.body.maxJp + 1)
        (K.2.1 + 1) (K.2.2 + 1) (K.2.2 + 1 + d.body.maxJp + 1) (K.2.1 + 1) (some (.inl (B.2.2 + 1))) envA _ envA _ Qo
        _ hIb (canon_filter hC _) hEA hDc (by jomega) (by jomega) (Nat.le_refl _) (Nat.le_refl _) (by jomega)
        ?_ ?_ rfl (fun j hj => by cases hj; simp only [ic, hBe]; jomega) ?_ (by simp only [ic, hBe, modeCode])
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr (by simp only [ic, hBe, JPEntry.id]; jomega)
        · exact (hF5 e (List.mem_filter.mp he).1).imp (fun h1 => by jomega) (fun h1 => by simp only [ic, hBe]; jomega)
      · refine jsR_nil fun e he => ?_
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr (by simp only [JPEntry.id]; jomega)
        · exact (hF5 e (List.mem_filter.mp he).1).imp (fun h1 => by jomega) (fun h1 => by jomega)
      · refine ⟨.mk (B.2.2 + 1) [{ id := dst + vo, name := "inl_ret", ty := ty }] envO jpsO k'',
          by simp [JPEntry.id], fun v h' ⟨hq, hpo⟩ => ⟨_, rfl, ?_⟩⟩
        refine ihk v h' hq F (n' + 1) decls nv nj vo jo JB L M _ _ envS jpsS Qo k'' (hIk v h' hpo) hC
          (envSub_bind hE dst v) (domLt_bind hD (by jomega) _) (by jomega) hmj hJB hL1 hL2 ?_ ?_
          (modeAt_push hMA hM fun j hj => by have := hJF j hj; simp only [JPEntry.id]; jomega)
          (fun j hj => by have := hJF j hj; simp only [ic, hKe]; jomega) hRes (by simp only [ic, hKe]; exact hk'')
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact Or.inr (by simp only [ic, hKe, JPEntry.id]; jomega)
          · exact (hF5 e (List.mem_filter.mp he).1).imp id (fun h1 => by simp only [ic, hKe]; jomega)
        · refine jsR_skip (Or.inr (by simp only [JPEntry.id]; jomega)) ?_
          show JsR _ _ _ _ _ _ _ _ _ (jpsO.filter (·.id != B.2.2 + 1))
          rw [hfilt]; exact hJs
  · have hno : n = 0 ∨ decls.find? (fun d => d.name == fn && !d.recursive && d.params.length == as.length &&
        d.retTy == ty) = none := by
      cases n with
      | zero => exact Or.inl rfl
      | succ n' =>
        refine Or.inr (Option.eq_none_iff_forall_ne_some.mpr fun callee hcl => hinl ⟨n', callee, rfl, hcl⟩)
    rw [ic_call_noinl hno] at hF5 hJF hc
    rw [modeCode_pre (.call (dst + vo) ty fn (as.map (· + vo))) (fun _ _ _ _ => rfl) (fun _ _ => rfl)] at hc
    obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨d', hfd', hpar, hbody⟩ := hP.2.2.1 fn d hf
    have hdm : d.body.maxVar ≤ d.maxVar := Nat.le_max_right _ _
    refine .callInternal (Qmid := fun v h' => Qmid v h' ∧ Po F' v h') hmO hfd' (by rw [hpar]; exact hb) ?_
      fun v h' ⟨hq, hpo⟩ => ihk v h' hq F n decls nv nj vo jo JB L M _ jpsO envS jpsS Qo c'' (hIk v h' hpo) hC
        (envSub_bind hE dst v) (domLt_bind hD (by jomega) _) (by jomega) hmj hJB hL1 hL2 hF5 hJs
        (modeAt_change hMA (agree_bind _ (by jomega) _) (fun _ _ => rfl) (fun _ _ => rfl)) hJF hRes hc''
    exact ihb F' 3 (progR.decls.filter (fun c => c.name != d.name && !c.recursive)) (d.maxVar + 1)
      (d.body.maxJp + 1) 0 0 (d.body.maxJp + 1) 0 none ce [] [] [] _ d'.body hIb (canon_filter hP.2.2.2 _)
      (fun x v h => by simpa using h)
      (bindParamList_domLt (fun p hp => by have := params_le d p hp; jomega) (domLt_nil _ _) hb)
      (by jomega) (by jomega) (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _) (by simp) trivial trivial
      (fun j hj => by cases hj) (fun v h hq => hq) (by simp [modeCode, ic, shift_zero, hbody])

end

end LeanNative.Proofs.Passes.InlOwn
