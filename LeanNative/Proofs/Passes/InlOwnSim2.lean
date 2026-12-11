import LeanNative.Proofs.Passes.InlOwnSim1

/-!
# Inlining simulation: guards, join points, jumps and returns (`LeanNative.Proofs.Passes.InlOwnSim2`)
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.InlineShift (EnvSub shiftPs envSub_bind mapM_sub bindParamList_sub evalGuard_sub)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## Closing modes on control constructors -/

theorem modeCode_two (C : Code → Code → Code) (hs : ∀ d t k X Y, spliceSingleRet? d t k (C X Y) = none)
    (hr : ∀ j X Y, replaceRetWithJmp j (C X Y) = C (replaceRetWithJmp j X) (replaceRetWithJmp j Y))
    {M : Mode} {X Y c' : Code} (h : modeCode M (C X Y) = some c') :
    (∀ x, M ≠ some (.inr x)) ∧ ∃ X' Y', modeCode M X = some X' ∧ modeCode M Y = some Y' ∧ c' = C X' Y' := by
  match M with
  | none => simp only [modeCode, Option.some.injEq] at h; exact ⟨by simp, X, Y, rfl, rfl, h.symm⟩
  | some (.inl j) =>
    simp only [modeCode, Option.some.injEq, hr] at h; exact ⟨by simp, _, _, rfl, rfl, h.symm⟩
  | some (.inr (d, t, k)) => simp [modeCode, hs] at h

theorem modeCode_jmp {M : Mode} {i : JoinPointId} {as : List VarId} {c' : Code}
    (h : modeCode M (.jmp i as) = some c') : (∀ x, M ≠ some (.inr x)) ∧ c' = .jmp i as := by
  match M with
  | none => simp only [modeCode, Option.some.injEq] at h; exact ⟨by simp, h.symm⟩
  | some (.inl j) => simp only [modeCode, replaceRetWithJmp, Option.some.injEq] at h; exact ⟨by simp, h.symm⟩
  | some (.inr _) => simp [modeCode, spliceSingleRet?] at h

theorem domLt_mono {vo nv nv' : Nat} {env : VarEnv} (h : DomLt vo nv env) (hn : nv ≤ nv') : DomLt vo nv' env :=
  fun x v hx => Nat.lt_of_lt_of_le (h x v hx) hn

theorem find_filter_ne {a j : JoinPointId} (hne : a ≠ j) :
    ∀ l : List JPEntry, (l.filter (·.id != a)).find? (·.id == j) = l.find? (·.id == j)
  | [] => rfl
  | e :: l => by
    by_cases he : e.id = a
    · have : (a == j) = false := by simpa using hne
      simp only [List.filter_cons, he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        find_filter_ne hne l, List.find?_cons, this]
    · simp only [List.filter_cons, show (e.id != a) = true by simpa using he, ↓reduceIte, List.find?_cons,
        find_filter_ne hne l]

/-- Pushing a join point `a` keeps a redirection target `j ≠ a` visible. -/
theorem modeAt_push {M : Mode} {L : Nat} {envS : VarEnv} {jpsS : JPEnv} {envO envO' : VarEnv} {jpsO : JPEnv}
    {e : JPEntry} (h : ModeAt M L envS jpsS envO jpsO) (hM : ∀ x, M ≠ some (.inr x))
    (hj : ∀ j, M = some (.inl j) → e.id ≠ j) :
    ModeAt M L envS jpsS envO' (e :: jpsO.filter (·.id != e.id)) := by
  match M, h with
  | none, _ => trivial
  | some (.inl j), h =>
    have hne := hj j rfl
    show (e :: jpsO.filter (·.id != e.id)).find? (·.id == j) = _
    rw [List.find?_cons, show (e.id == j) = false by simpa using hne]
    simp only [find_filter_ne hne]; exact h
  | some (.inr x), _ => exact absurd rfl (hM x)

theorem resume_mono {progO : ProgEnv} {M : Mode} {L : Nat} {envS : VarEnv} {jpsS : JPEnv}
    {Q Q' Qo : Val → Heap → Prop} (hQ : ∀ v h, Q' v h → Q v h) (h : Resume progO M L envS jpsS Q Qo) :
    Resume progO M L envS jpsS Q' Qo := by
  match M, h with
  | none, h => exact fun v hp hq => h v hp (hQ v hp hq)
  | some (.inl _), ⟨e, he, h⟩ => exact ⟨e, he, fun v hp hq => h v hp (hQ v hp hq)⟩
  | some (.inr _), h => exact fun env' v hp hag hq => h env' v hp hag (hQ v hp hq)

theorem bindParamList_domLt {vo nv : Nat} :
    ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv}, (∀ p ∈ ps, p.id + vo < nv) →
      DomLt vo nv env → bindParamList ps vs env = some env' → DomLt vo nv env'
  | [], [], _, _, _, hD, hb => by simp only [bindParamList, Option.some.injEq] at hb; subst hb; exact hD
  | p :: ps, v :: vs, _, _, hp, hD, hb => by
    simp only [bindParamList] at hb
    exact bindParamList_domLt (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      (domLt_bind hD (hp p (List.mem_cons_self ..)) v) hb
  | [], _ :: _, _, _, _, _, hb | _ :: _, [], _, _, _, _, hb => by simp [bindParamList] at hb

theorem foldl_param_le : ∀ {ps : List Param} {p : Param} (a : Nat), p ∈ ps →
    p.id ≤ ps.foldl (fun acc q => max acc q.id) a
  | q :: r, p, a, hp => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_trans (Nat.le_max_right a p.id) (foldl_ge _ _)
    · exact foldl_param_le _ hp
where foldl_ge : ∀ (l : List Param) (a : Nat), a ≤ l.foldl (fun acc q => max acc q.id) a
  | [], _ => Nat.le_refl _
  | _ :: r, _ => Nat.le_trans (Nat.le_max_left _ _) (foldl_ge r _)

theorem jp_params_le {i : JoinPointId} {ps : List Param} {b k : Code} :
    ∀ p ∈ ps, p.id ≤ (Code.jp i ps b k).maxVar := fun p hp => by
  simp only [Code.maxVar]
  exact Nat.le_trans (foldl_param_le 0 hp) (Nat.le_max_left _ _)

section
variable {Fr : Type} {progR progO : ProgEnv} {I : Fr → VarEnv → JPEnv → Heap → Code → Prop}
  {Po : Fr → Val → Heap → Prop}

theorem ic_guard (n : Nat) (decls : List Decl) (nv nj vo jo : Nat) (g : GuardCond) (f r : Code) :
    ic n decls nv nj vo jo (.guard g f r) =
      (.guard (g.renameVars (· + vo)) (ic n decls nv nj vo jo f).1
        (ic n decls (ic n decls nv nj vo jo f).2.1 (ic n decls nv nj vo jo f).2.2 vo jo r).1,
        (ic n decls (ic n decls nv nj vo jo f).2.1 (ic n decls nv nj vo jo f).2.2 vo jo r).2) := by
  simp only [ic, shiftCode, il_guard]

theorem sim_guard (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {g : GuardCond}
    {f r : Code} {Q : Val → Heap → Prop} (b : Bool) (hg : evalGuard g envR h = some b)
    (ih : IMotive progR progO I Po envR jpsR h (if b then f else r) Q) :
    IMotive progR progO I Po envR jpsR h (.guard g f r) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  rw [ic_guard] at hF5 hJF hc
  obtain ⟨hM, f', r', hf, hr, rfl⟩ := modeCode_two (.guard (g.renameVars (· + vo))) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => rfl) hc
  have hgf := grows n decls nv nj (shiftCode vo jo f)
  have hgr := grows n decls (ic n decls nv nj vo jo f).2.1 (ic n decls nv nj vo jo f).2.2 (shiftCode vo jo r)
  simp only [ic] at hgf hgr hF5 hJF hf hr
  simp only [Code.maxVar, Code.maxJp] at hmv hmj
  have hgO := evalGuard_sub hE g hg
  cases b with
  | true =>
    simp only [↓reduceIte] at ih
    refine .guardTrue hgO (ih F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo f' ((hI.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ hInv).1 hg)
      hC hE hD (by jomega) (by jomega) hJB hL1 hL2 (fun e he => ?_) hJs hMA (fun j hj => ?_) hRes hf)
    · rcases hF5 e he with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp only [ic]; jomega)
    · have := hJF j hj; simp only [ic]; jomega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ih
    refine .guardFalse hgO (ih F n decls _ _ vo jo JB L M envO jpsO envS jpsS Qo r'
      ((hI.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ hInv).2 hg)
      hC hE (domLt_mono hD hgf.1) (by jomega) (by jomega) (by jomega) hL1 (by jomega) (fun e he => ?_) hJs hMA
      hJF hRes hr)
    rcases hF5 e he with h1 | h1
    · exact Or.inl (by jomega)
    · exact Or.inr h1

theorem ic_jp (n : Nat) (decls : List Decl) (nv nj vo jo : Nat) (i : JoinPointId) (ps : List Param) (b k : Code) :
    ic n decls nv nj vo jo (.jp i ps b k) =
      (.jp (i + jo) (shiftPs vo ps) (ic n decls nv nj vo jo b).1
        (ic n decls (ic n decls nv nj vo jo b).2.1 (ic n decls nv nj vo jo b).2.2 vo jo k).1,
        (ic n decls (ic n decls nv nj vo jo b).2.1 (ic n decls nv nj vo jo b).2.2 vo jo k).2) := by
  simp only [ic, shiftCode, il_jp, shiftPs]

theorem sim_jp (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {i : JoinPointId}
    {ps : List Param} {b k : Code} {Q : Val → Heap → Prop}
    (ih : IMotive progR progO I Po envR (.mk i ps envR jpsR b :: jpsR.filter (·.id != i)) h k Q) :
    IMotive progR progO I Po envR jpsR h (.jp i ps b k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  rw [ic_jp] at hF5 hJF hc
  obtain ⟨hM, b', k', hb, hk, rfl⟩ := modeCode_two (.jp (i + jo) (shiftPs vo ps)) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => rfl) hc
  have hgb := grows n decls nv nj (shiftCode vo jo b)
  have hgk := grows n decls (ic n decls nv nj vo jo b).2.1 (ic n decls nv nj vo jo b).2.2 (shiftCode vo jo k)
  have hpl := jp_params_le (i := i) (ps := ps) (b := b) (k := k)
  simp only [ic] at hgb hgk hF5 hJF hb hk
  simp only [Code.maxVar, Code.maxJp] at hmv hmj hpl
  have hrel : JRel progR vo jo JB M L envS jpsS (.mk i ps envR jpsR b)
      (.mk (i + jo) (shiftPs vo ps) envO jpsO b') :=
    ⟨rfl, rfl, by jomega, hE, n, decls, nv, nj, hC, hb, by jomega, fun p hp => by have := hpl p hp; jomega, hD,
      by jomega, hJB, hL2, fun e he => (hF5 e he).imp id (fun h1 => by simp only [ic]; jomega),
      fun j hj => by have := hJF j hj; simp only [ic]; jomega, hMA, hJs⟩
  refine .jp (ih F n decls _ _ vo jo JB L M envO _ envS jpsS Qo k' ((hI.2.2.2.2.2.2.2.2.2.2.2.1) _ _ _ _ _ _ _ _ hInv)
    hC hE (domLt_mono hD hgb.1) (by jomega) (by jomega) (by jomega) hL1 (by jomega) ?_
    (Or.inr ⟨hrel, jsR_filter hJs⟩) (modeAt_push hMA hM fun j hj => ?_) hJF hRes hk)
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl (show i + jo < _ by jomega)
    · exact (hF5 e (List.mem_filter.mp he).1).imp (fun h1 => by jomega) id
  · have := hJF j hj; show i + jo ≠ j; jomega

theorem sim_jmp (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {i : JoinPointId}
    {as : List VarId} {vs : List Val} {ps : List Param} {ce : VarEnv} {cj : JPEnv} {b : Code} {env' : VarEnv}
    {Q : Val → Heap → Prop} (hm : as.mapM envR.lookup? = some vs)
    (hf : jpsR.find? (·.id == i) = some (.mk i ps ce cj b)) (hb : bindParamList ps vs ce = some env')
    (ih : IMotive progR progO I Po env' (.mk i ps ce cj b :: cj.filter (·.id != i)) h b Q) :
    IMotive progR progO I Po envR jpsR h (.jmp i as) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.jmp i as) = (.jmp (i + jo) (as.map (· + vo)), nv, nj) := by
    simp only [ic, shiftCode, il_jmp]
  rw [heq] at hc
  obtain ⟨hM, rfl⟩ := modeCode_jmp hc
  obtain ⟨eO, hfO, hrel⟩ := jsR_find hJs hf
  have hrel0 := hrel
  obtain ⟨i', ps', ceO, cjO, bO⟩ := eO
  obtain ⟨hi', hps', hiJB, hEc, n', decls', nv', nj', hC', hbO, hmv', hpv', hDc, hmj', hJB', hL', hF5', hJF',
    hMA', hJs'⟩ := hrel
  subst hi' hps'
  obtain ⟨env'O, hbO', hE'⟩ := bindParamList_sub hEc hb
  obtain ⟨F', hInv', hPo⟩ := (hI.2.2.2.2.2.2.2.2.2.2.2.2.1) _ _ _ _ _ _ _ _ _ _ _ _ hInv hm hf hb
  have hg' := grows n' decls' nv' nj' (shiftCode vo jo b)
  simp only [ic] at hg' hF5' hJF'
  refine .jmp (mapM_sub hE hm) hfO hbO' (ih F' n' decls' nv' nj' vo jo JB L M env'O _ envS jpsS Qo bO hInv' hC'
    hE' (bindParamList_domLt hpv' hDc hb) hmv' hmj' hJB' hL1 hL' ?_ (Or.inr ⟨hrel0, jsR_filter hJs'⟩)
    (modeAt_push hMA' hM fun j hj => ?_) hJF' (resume_mono (fun v h hq => ⟨hq.1, hPo v h hq.2⟩) hRes) hbO)
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl (show i + jo < _ by jomega)
    · exact hF5' e (List.mem_filter.mp he).1
  · have := hJF' j hj; show i + jo ≠ j; jomega

theorem sim_ret (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {x : VarId} {v : Val}
    {Q : Val → Heap → Prop} (hl : envR.lookup? x = some v) (hw : valWellFormed h v = true) (hq : Q v h) :
    IMotive progR progO I Po envR jpsR h (.ret x) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.ret x) = (.ret (x + vo), nv, nj) := by simp only [ic, shiftCode, il_ret]
  rw [heq] at hc
  have hPo := hI.1 _ _ _ _ _ _ hInv hl
  have hxO := hE x v hl
  have hm : [x + vo].mapM envO.lookup? = some [v] := by simp [hxO]
  rcases M with _ | j | ⟨d, t, k⟩
  · simp only [modeCode, Option.some.injEq] at hc; subst hc; exact .ret hxO hw (hRes v h ⟨hq, hPo⟩)
  · simp only [modeCode, replaceRetWithJmp, Option.some.injEq] at hc; subst hc
    obtain ⟨e, hfe, hok⟩ := hRes
    have hfO : jpsO.find? (·.id == j) = some e := hMA.trans hfe
    obtain ⟨i, ps, ce, cj, b⟩ := e
    have hi : i = j := by
      have h1 := List.find?_some hfO
      exact beq_iff_eq.mp h1
    subst hi
    obtain ⟨env', hb, hev⟩ := hok v h ⟨hq, hPo⟩
    exact .jmp hm hfO hb hev
  · simp only [modeCode, spliceSingleRet?, Option.some.injEq] at hc; subst hc
    obtain ⟨hag, rfl⟩ := hMA
    exact .letOp hm (by simp [evalPrimOp, hw]) (hRes envO v h hag ⟨hq, hPo⟩)

end

end LeanNative.Proofs.Passes.InlOwn
