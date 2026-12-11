import LeanNative.Proofs.Passes.InlOwnInv

/-!
# Inlining simulation: straight-line steps (`LeanNative.Proofs.Passes.InlOwnSim1`)
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.InlineShift (EnvSub shiftPs envSub_bind mapM_sub scalars_sub)
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

theorem domLt_bind {vo nv : Nat} {env : VarEnv} (h : DomLt vo nv env) {x : VarId} (hx : x + vo < nv)
    (v : Val) : DomLt vo nv (env.bind x v) := by
  intro y w hy
  rw [lookup_bind] at hy
  split at hy
  · next he => subst he; exact hx
  · exact h y w hy

theorem agree_bind (envO : VarEnv) {L x : Nat} (hx : L ≤ x) (v : Val) :
    ∀ y < L, (envO.bind x v).lookup? y = envO.lookup? y := fun y hy => by
  have hne : ¬ y = x := by jomega
  rw [lookup_bind]; simp only [hne, ↓reduceIte]

/-- `ModeAt` survives any change of state that keeps what the mode looks at. -/
theorem modeAt_change {M : Mode} {L : Nat} {envS : VarEnv} {jpsS : JPEnv} {envO env' : VarEnv}
    {jpsO jps' : JPEnv} (h : ModeAt M L envS jpsS envO jpsO) (hag : ∀ y < L, env'.lookup? y = envO.lookup? y)
    (hj : ∀ j, M = some (.inl j) → jps'.find? (·.id == j) = jpsO.find? (·.id == j))
    (hs : ∀ t, M = some (.inr t) → jps' = jpsO) : ModeAt M L envS jpsS env' jps' := by
  match M, h with
  | none, _ => trivial
  | some (.inl j), h => exact (hj j rfl).trans h
  | some (.inr t), ⟨h1, h2⟩ => exact ⟨fun x hx => (hag x hx).trans (h1 x hx), (hs t rfl).trans h2⟩

/-- A constructor that only prefixes its continuation commutes with every closing mode. -/
theorem modeCode_pre (P : Code → Code)
    (hs : ∀ d t k X, spliceSingleRet? d t k (P X) = (spliceSingleRet? d t k X).map P)
    (hr : ∀ j X, replaceRetWithJmp j (P X) = P (replaceRetWithJmp j X)) (M : Mode) (X : Code) :
    modeCode M (P X) = (modeCode M X).map P := by
  match M with
  | none => rfl
  | some (.inl j) => simp [modeCode, hr]
  | some (.inr (d, t, k)) => exact hs d t k X

theorem foldl_pair_ge : ∀ (l : List (VarId × ScalarTy)) (a : Nat),
    a ≤ l.foldl (fun acc (v, _) => max acc v) a
  | [], _ => Nat.le_refl _
  | _ :: r, _ => Nat.le_trans (Nat.le_max_left _ _) (foldl_pair_ge r _)

theorem alloc_maxVar (d : VarId) (tag : Nat) (os : List VarId) (ss : List (VarId × ScalarTy)) (k : Code) :
    d ≤ (Code.alloc d tag os ss k).maxVar ∧ k.maxVar ≤ (Code.alloc d tag os ss k).maxVar := by
  simp only [Code.maxVar]
  exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (foldl_pair_ge ss _)) (Nat.le_max_left _ _),
    Nat.le_max_right _ _⟩

theorem reuse_maxVar (d sl : VarId) (tag : Nat) (os : List VarId) (ss : List (VarId × ScalarTy)) (k : Code) :
    d ≤ (Code.reuse d sl tag os ss k).maxVar ∧ k.maxVar ≤ (Code.reuse d sl tag os ss k).maxVar := by
  simp only [Code.maxVar]
  exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (foldl_pair_ge ss _)) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

section
variable {Fr : Type} {progR progO : ProgEnv} {I : Fr → VarEnv → JPEnv → Heap → Code → Prop} {Po : Fr → Val → Heap → Prop}

theorem sim_letLit (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {d : VarId}
    {t : LNIRType} {l : Lit} {k : Code} {Q : Val → Heap → Prop}
    (ih : IMotive progR progO I Po (envR.bind d (evalLit l)) jpsR h k Q) :
    IMotive progR progO I Po envR jpsR h (.letLit d t l k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.letLit d t l k) =
      (.letLit (d + vo) t l (ic n decls nv nj vo jo k).1, (ic n decls nv nj vo jo k).2) := by
    simp only [ic, shiftCode, il_letLit]
  rw [heq] at hF5 hJF hc
  rw [modeCode_pre (.letLit (d + vo) t l) (fun _ _ _ _ => rfl) (fun _ _ => rfl)] at hc
  obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hc
  simp only [Code.maxVar, Code.maxJp] at hmv hmj
  exact .letLit (ih F n decls nv nj vo jo JB L M _ jpsO envS jpsS Qo c'' (hI.2.1 _ _ _ _ _ _ _ _ hInv) hC
    (envSub_bind hE d _) (domLt_bind hD (by jomega) _) (by jomega) hmj hJB hL1 hL2 hF5 hJs
    (modeAt_change hMA (agree_bind _ (by jomega) _) (fun _ _ => rfl) (fun _ _ => rfl)) hJF hRes hc'')

theorem sim_letOp (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h : Heap} {d : VarId}
    {t : LNIRType} {op : PrimOp} {as : List VarId} {k : Code} {Q : Val → Heap → Prop} {vs : List Val}
    {v : Val} (hm : as.mapM envR.lookup? = some vs) (hp : evalPrimOp op vs h = some v)
    (ih : IMotive progR progO I Po (envR.bind d v) jpsR h k Q) :
    IMotive progR progO I Po envR jpsR h (.letOp d t op as k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.letOp d t op as k) =
      (.letOp (d + vo) t op (as.map (· + vo)) (ic n decls nv nj vo jo k).1, (ic n decls nv nj vo jo k).2) := by
    simp only [ic, shiftCode, il_letOp]
  rw [heq] at hF5 hJF hc
  rw [modeCode_pre (.letOp (d + vo) t op (as.map (· + vo))) (fun _ _ _ _ => rfl) (fun _ _ => rfl)] at hc
  obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hc
  have h1 : d ≤ (Code.letOp d t op as k).maxVar := by simp only [Code.maxVar]; exact Nat.le_max_left _ _
  have h2 : k.maxVar ≤ (Code.letOp d t op as k).maxVar := by
    simp only [Code.maxVar]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  simp only [Code.maxJp] at hmj
  exact .letOp (mapM_sub hE hm) hp (ih F n decls nv nj vo jo JB L M _ jpsO envS jpsS Qo c''
    (hI.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hInv hm hp) hC (envSub_bind hE d _) (domLt_bind hD (by jomega) _)
    (by jomega) hmj hJB hL1 hL2 hF5 hJs (modeAt_change hMA (agree_bind _ (by jomega) _) (fun _ _ => rfl) (fun _ _ => rfl)) hJF hRes hc'')

theorem sim_alloc (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h h' : Heap} {d : VarId}
    {tag : Nat} {os : List VarId} {ss : List (VarId × ScalarTy)} {k : Code} {Q : Val → Heap → Prop}
    {ovs : List Val} {sps : List (ScalarTy × BitVec 64)} {v : Val} (hm : os.mapM envR.lookup? = some ovs)
    (hs : scalarVals envR ss = some sps) (ha : heapAlloc h tag ovs sps = some (v, h'))
    (ih : IMotive progR progO I Po (envR.bind d v) jpsR h' k Q) :
    IMotive progR progO I Po envR jpsR h (.alloc d tag os ss k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.alloc d tag os ss k) =
      (.alloc (d + vo) tag (os.map (· + vo)) (ss.map fun (v, s) => (v + vo, s)) (ic n decls nv nj vo jo k).1,
        (ic n decls nv nj vo jo k).2) := by
    simp only [ic, shiftCode, il_alloc]
  rw [heq] at hF5 hJF hc
  rw [modeCode_pre (.alloc (d + vo) tag (os.map (· + vo)) (ss.map fun (v, s) => (v + vo, s)))
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)] at hc
  obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hc
  have hb := alloc_maxVar d tag os ss k
  simp only [Code.maxJp] at hmj
  exact .alloc (mapM_sub hE hm) (scalars_sub hE hs) ha (ih F n decls nv nj vo jo JB L M _ jpsO envS jpsS Qo
    c'' (hI.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ hInv hm hs ha) hC (envSub_bind hE d _)
    (domLt_bind hD (by jomega) _) (by jomega) hmj hJB hL1 hL2 hF5 hJs (modeAt_change hMA (agree_bind _ (by jomega) _) (fun _ _ => rfl) (fun _ _ => rfl)) hJF
    hRes hc'')

theorem sim_reuse (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h h' : Heap} {d sl : VarId}
    {slv : Val} {tag : Nat} {os : List VarId} {ss : List (VarId × ScalarTy)} {k : Code}
    {Q : Val → Heap → Prop} {ovs : List Val} {sps : List (ScalarTy × BitVec 64)} {v : Val}
    (hl : envR.lookup? sl = some slv) (hm : os.mapM envR.lookup? = some ovs)
    (hs : scalarVals envR ss = some sps) (ha : heapReuse h slv tag ovs sps = some (v, h'))
    (ih : IMotive progR progO I Po (envR.bind d v) jpsR h' k Q) :
    IMotive progR progO I Po envR jpsR h (.reuse d sl tag os ss k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.reuse d sl tag os ss k) =
      (.reuse (d + vo) (sl + vo) tag (os.map (· + vo)) (ss.map fun (v, s) => (v + vo, s))
        (ic n decls nv nj vo jo k).1, (ic n decls nv nj vo jo k).2) := by
    simp only [ic, shiftCode, il_reuse]
  rw [heq] at hF5 hJF hc
  rw [modeCode_pre (.reuse (d + vo) (sl + vo) tag (os.map (· + vo)) (ss.map fun (v, s) => (v + vo, s)))
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)] at hc
  obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hc
  have hb := reuse_maxVar d sl tag os ss k
  simp only [Code.maxJp] at hmj
  exact .reuse (hE _ _ hl) (mapM_sub hE hm) (scalars_sub hE hs) ha (ih F n decls nv nj vo jo JB L M _ jpsO
    envS jpsS Qo c'' (hI.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInv hl hm hs ha) hC (envSub_bind hE d _)
    (domLt_bind hD (by jomega) _) (by jomega) hmj hJB hL1 hL2 hF5 hJs (modeAt_change hMA (agree_bind _ (by jomega) _) (fun _ _ => rfl) (fun _ _ => rfl)) hJF
    hRes hc'')

theorem sim_rcInc (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h h' : Heap} {s : VarId}
    {m : Nat} {k : Code} {Q : Val → Heap → Prop} {v : Val} (hl : envR.lookup? s = some v)
    (ha : heapRcInc h v m = some h') (ih : IMotive progR progO I Po envR jpsR h' k Q) :
    IMotive progR progO I Po envR jpsR h (.rcInc s m k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.rcInc s m k) =
      (.rcInc (s + vo) m (ic n decls nv nj vo jo k).1, (ic n decls nv nj vo jo k).2) := by
    simp only [ic, shiftCode, il_rcInc]
  rw [heq] at hF5 hJF hc
  rw [modeCode_pre (.rcInc (s + vo) m) (fun _ _ _ _ => rfl) (fun _ _ => rfl)] at hc
  obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hc
  simp only [Code.maxVar, Code.maxJp] at hmv hmj
  exact .rcInc (hE _ _ hl) ha (ih F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c''
    (hI.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ hInv hl ha) hC hE hD (by jomega) hmj hJB hL1 hL2 hF5 hJs hMA hJF hRes hc'')

theorem sim_rcDec (hI : InvOK progR I Po) {envR : VarEnv} {jpsR : JPEnv} {h h' : Heap} {s : VarId}
    {m : Nat} {k : Code} {Q : Val → Heap → Prop} {v : Val} (hl : envR.lookup? s = some v)
    (ha : heapRcDec h v m = some h') (ih : IMotive progR progO I Po envR jpsR h' k Q) :
    IMotive progR progO I Po envR jpsR h (.rcDec s m k) Q := by
  intro F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c' hInv hC hE hD hmv hmj hJB hL1 hL2 hF5 hJs
    hMA hJF hRes hc
  have heq : ic n decls nv nj vo jo (.rcDec s m k) =
      (.rcDec (s + vo) m (ic n decls nv nj vo jo k).1, (ic n decls nv nj vo jo k).2) := by
    simp only [ic, shiftCode, il_rcDec]
  rw [heq] at hF5 hJF hc
  rw [modeCode_pre (.rcDec (s + vo) m) (fun _ _ _ _ => rfl) (fun _ _ => rfl)] at hc
  obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hc
  simp only [Code.maxVar, Code.maxJp] at hmv hmj
  exact .rcDec (hE _ _ hl) ha (ih F n decls nv nj vo jo JB L M envO jpsO envS jpsS Qo c''
    (hI.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ hInv hl ha) hC hE hD (by jomega) hmj hJB hL1 hL2 hF5 hJs hMA hJF hRes
    hc'')

end

end LeanNative.Proofs.Passes.InlOwn
