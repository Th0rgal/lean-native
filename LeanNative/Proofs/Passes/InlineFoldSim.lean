import LeanNative.Proofs.Passes.InlineFoldJP
import LeanNative.Proofs.Passes.InlineRcFree
import LeanNative.Proofs.Passes.ModRefines

/-!
# `cases` folding refines its input (`LeanNative.Proofs.Passes.InlineFoldSim`)

`InlineCases.runDecl` is `foldCasesCode []` after call-cone inlining. This file proves the folding
half:

* **`fold_sim`**: by induction on the reference derivation, `foldCasesCode kenv c` evaluates to the
  same outcomes as `c` in the same environment and heap, provided the facts `kenv` hold. The
  invariants carried along are normalization (`EnvNorm`, `JpsNorm`, `HeapNorm`, as in
  `OmniEval.norm_post`) and the join-point relation `FJpsRel`. The code must be `RcFree`: a recorded
  constructor cell must not be overwritten in place.
* **`fold_modRefines`**: for every `RcFree` module and a normalizing oracle (`ExtNorm`),
  `foldModule m` refines `m` under `foldAdm` (normalized entry environment and heap).
* **`runModule_eq_fold`**: `InlineCases.runModule m = foldModule (inlineModule m)`.
* **`rcFree_runModule`**: `RcFree m → RcFree (InlineCases.runModule m)` (via `InlineRcFree`).
* **`inline_modRefines_of_rcFree`**: on `RcFree` modules, InlineCases soundness reduces to the
  inlining half `ModRefines ext AdmI m (inlineModule m)`. That half is still open.

Normalization is necessary: `foldNormModule` (`x0 : i8`; `y := ctor0 [x0]`;
`cases y [ctor0 [z] => ret z]`) is `RcFree`, and from an unnormalized `x0 = 0x100 : i8` the reference
returns the clamped word while the folded code returns `x0` itself (`fold_unnormalized_body`).
-/

namespace LeanNative.Proofs.Passes.InlineFold

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem kvalid_kOp {kenv : KnownEnv} {env : VarEnv} {h : Heap} (hK : KValid kenv env h)
    {dst : VarId} {op : PrimOp} {args : List VarId} {argVals : List Val} {v : Val}
    (hm : args.mapM env.lookup? = some argVals) (he : evalPrimOp op argVals h = some v) :
    KValid (kOp kenv dst op args) (env.bind dst v) h := by
  unfold kOp
  split
  · rename_i src
    obtain ⟨w, ws, hw, hr, rfl⟩ := mapM_cons_some hm
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hr
    subst hr
    simp only [evalPrimOp] at he
    split at he
    · cases he; exact kvalid_copy hK hw
    · cases he
  · exact kvalid_erase_bind hK dst v

/-- **The folding simulation.** -/
theorem fold_sim {progR progO : ProgEnv} (hX : progO.extCall = progR.extCall)
    (hPR : ∀ d ∈ progR.decls, rcFreeCode d.body = true)
    (hFind : ∀ fn d, progR.decls.find? (·.name == fn) = some d →
      ∃ d', progO.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        d'.body = foldCasesCode [] d.body)
    (hNone : ∀ fn, progR.decls.find? (·.name == fn) = none → progO.decls.find? (·.name == fn) = none)
    (hExtN : ExtNorm progO) {env : VarEnv} {J : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval progR env J h c Q) :
    ∀ (kenv : KnownEnv) (J' : JPEnv), rcFreeCode c = true → EnvNorm env → JpsNorm J → HeapNorm h →
      KValid kenv env h → FJpsRel J J' → OmniEval progO env J' h (foldCasesCode kenv c) Q := by
  induction hE with
  | ret hx hwf hQ => intro _ _ _ _ _ _ _ _; exact .ret hx hwf hQ
  | letLit _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    exact .letLit (ih _ J' hrc (bind_norm hN (evalLit_norm _)) hJ hH (kvalid_lit hK _ _) hR)
  | letOp hArgs hOp _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    rw [foldCasesCode_letOp]
    exact .letOp hArgs hOp (ih _ J' hrc (bind_norm hN (evalPrimOp_norm (mapM_norm hN hArgs) hH hOp))
      hJ hH (kvalid_kOp hK hArgs hOp) hR)
  | alloc hOb hSc hAl _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    obtain ⟨hv, hH'⟩ := heapAlloc_norm hH (mapM_norm hN hOb) hAl
    exact .alloc hOb hSc hAl (ih _ J' hrc (bind_norm hN hv) hJ hH' (kvalid_alloc hK hN hOb hSc hAl) hR)
  | reuse => intro _ _ hrc; simp [rcFreeCode] at hrc
  | rcInc hSrc hInc _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    exact .rcInc hSrc hInc (ih kenv J' hrc hN hJ (heapRcInc_norm hH hInc)
      (kvalid_heapPres hK (heapPres_rcInc hInc)) hR)
  | rcDec => intro _ _ hrc; simp [rcFreeCode] at hrc
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hArgs hFn hBind _ _ ihBody ihK =>
    intro kenv J' hrc hN hJ hH hK hR
    obtain ⟨d', hd', hp, hb⟩ := hFind fn d hFn
    have hcN := bindParamList_norm (mapM_norm hN hArgs) (fun _ h => by simp at h) hBind
    have hB := ihBody [] [] (hPR d (List.mem_of_find?_eq_some hFn)) hcN trivial hH (kvalid_nil _ _) trivial
    have hB' := OmniEval.norm_post hExtN hB hcN trivial hH
    refine .callInternal (d := d') hArgs hd' (by rw [hp]; exact hBind) (by rw [hb]; exact hB') ?_
    intro v hMid hq
    have hK1 : KValid ((dst :: args).foldl eraseKnown kenv) (env.bind dst v) h :=
      kvalid_foldl_erase hK (fun y hy => by
        rw [lookup_bind]; simp [show y ≠ dst from fun e => hy (e ▸ List.mem_cons_self)])
    exact ihK v hMid hq.1 _ J' hrc (bind_norm hN hq.2.1) hJ hq.2.2 (kvalid_clear hK1 hMid) hR
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hArgs hNoFn hExtC _ ihK =>
    intro kenv J' hrc hN hJ hH hK hR
    have hC : progO.extCall fn argVals h Qmid := by rw [hX]; exact hExtC
    refine .callExtern hArgs (hNone fn hNoFn) (hExtN _ _ _ _ hC (mapM_norm hN hArgs) hH) ?_
    intro v hMid hq
    have hK1 : KValid ((dst :: args).foldl eraseKnown kenv) (env.bind dst v) h :=
      kvalid_foldl_erase hK (fun y hy => by
        rw [lookup_bind]; simp [show y ≠ dst from fun e => hy (e ▸ List.mem_cons_self)])
    exact ihK v hMid hq.1 _ J' hrc (bind_norm hN hq.2.1) hJ hq.2.2 (kvalid_clear hK1 hMid) hR
  | @cases env jps h scrut scrutVal alts default? env' branch Q hScrut hMatch _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    simp only [rcFreeCode, Bool.and_eq_true] at hrc
    have hN' := matchCases_norm hN hH hMatch
    have hKept : OmniEval progO env J' h
        (.cases scrut (foldCasesAltList kenv alts) (foldCasesOpt kenv default?)) Q := by
      obtain ⟨K', hK', hrb, hM'⟩ := matchCases_fold hK hMatch hrc.1 hrc.2
      exact .cases hScrut hM' (ih K' J' hrb hN' hJ hH hK' hR)
    simp only [foldCasesCode]
    split
    · rename_i l hl
      split
      · rename_i f hf
        have hv := hK _ (lookupKnown_mem hl)
        simp only [FactOK] at hv
        rw [hScrut] at hv; cases hv
        obtain ⟨K', hK', hrb, rfl, rfl⟩ := resolveLit_sim hK hMatch hrc.1 hrc.2 hf
        exact ih K' J' hrb hN' hJ hH hK' hR
      · exact hKept
    · rename_i tag objs scs hl
      split
      · rename_i f hf
        have hv := hK _ (lookupKnown_mem hl)
        obtain ⟨a, o, h1, -, h3, h4, h5, h6, h7, h8⟩ := hv
        rw [hScrut] at h1; cases h1
        obtain ⟨K', hK', hrb, hT⟩ := resolveCtor_sim (prog := progO) (J := J') hK h3 h4 h5 h6 h7 h8
          hMatch hrc.1 hrc.2 hf
        exact hT Q (ih K' J' hrb hN' hJ hH hK' hR)
      · exact hKept
    · exact hKept
  | @jp env jps h id params body k Q _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    simp only [rcFreeCode, Bool.and_eq_true] at hrc
    simp only [foldCasesCode]
    refine .jp (ih kenv _ hrc.2 hN ⟨⟨hN, hJ⟩, jpsNorm_filter _ hJ⟩ hH hK ⟨?_, fjpsRel_filter id hR⟩)
    exact ⟨rfl, rfl, rfl, hR, hrc.1, _, rfl, litK_jp hK params⟩
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hArgs hJp hBind _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    obtain ⟨e2, he2, hrel⟩ := fjpsRel_find id hR hJp
    obtain ⟨i', ps', cap', cj', b'⟩ := e2
    obtain ⟨rfl, rfl, rfl, hcj, hrb, K, rfl, hLK⟩ := hrel
    have he := jpsNorm_find hJ hJp
    simp only [JPEntryNorm] at he
    refine .jmp hArgs he2 hBind (ih K _ hrb (bindParamList_norm (mapM_norm hN hArgs) he.1 hBind)
      ⟨⟨he.1, he.2⟩, jpsNorm_filter _ he.2⟩ hH (kvalid_jmp h hLK hBind)
      ⟨⟨rfl, rfl, rfl, hcj, hrb, K, rfl, hLK⟩, fjpsRel_filter _ hcj⟩)
  | guardTrue hG _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    simp only [rcFreeCode, Bool.and_eq_true] at hrc
    exact .guardTrue hG (ih kenv J' hrc.1 hN hJ hH hK hR)
  | guardFalse hG _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    simp only [rcFreeCode, Bool.and_eq_true] at hrc
    exact .guardFalse hG (ih kenv J' hrc.2 hN hJ hH hK hR)

/-! ## Module level -/

def foldDecl (d : Decl) : Decl := { d with body := foldCasesCode [] d.body }

def foldModule (m : Module) : Module := { m with decls := m.decls.map foldDecl }

/-- Normalized entry environment and heap. -/
def foldAdm : DeclAdmitted := fun _ _ _ env h => EnvNorm env ∧ HeapNorm h

theorem find_foldModule {m : Module} {fn : String} :
    (foldModule m).decls.find? (·.name == fn) = (m.decls.find? (·.name == fn)).map foldDecl := by
  simp only [foldModule, List.find?_map]
  rfl

/-- **`cases` folding refines every `RcFree` module** (normalizing oracle). -/
theorem fold_modRefines {ext : ExtOracle} (hN : ∀ m, ExtNorm (progOf ext m)) (m : Module)
    (hm : RcFree m) : ModRefines ext foldAdm m (foldModule m) := by
  intro fn d hd
  refine ⟨foldDecl d, by rw [find_foldModule, hd]; rfl, rfl, ?_⟩
  rintro roots env h Q ⟨hEN, hHN⟩ _ hE
  refine fold_sim (progR := progOf ext m) (progO := progOf ext (foldModule m)) rfl hm
    (fun fn' d' hd' => ⟨foldDecl d', by simp only [progOf] at hd' ⊢; rw [find_foldModule, hd']; rfl, rfl, rfl⟩)
    (fun fn' h' => by simp only [progOf] at h' ⊢; rw [find_foldModule, h']; rfl)
    (hN _) hE [] [] (hm d (List.mem_of_find?_eq_some hd)) hEN trivial hHN (kvalid_nil _ _) trivial

/-- The inlining half of `InlineCases.runDecl`. -/
def inlineDecl (allDecls : List Decl) (d : Decl) : Decl :=
  { d with body := (inlineCode 3 (allDecls.filter (fun c => c.name != d.name && !c.recursive))
      (d.maxVar + 1) (d.body.maxJp + 1) d.body).1 }

def inlineModule (m : Module) : Module := { m with decls := m.decls.map (inlineDecl m.decls) }

theorem runModule_eq_fold (m : Module) : runModule m = foldModule (inlineModule m) := by
  simp only [runModule, foldModule, inlineModule, List.map_map]
  rfl

/-- **InlineCases reduces to its inlining half.** If inlining refines `m` and leaves an `RcFree`
    module, then `InlineCases.runModule m` refines `m` (normalized entry, normalizing oracle). -/
theorem inline_modRefines_of_inlineModule {ext : ExtOracle} {AdmI : DeclAdmitted}
    (hN : ∀ m, ExtNorm (progOf ext m)) {m : Module}
    (hI : ModRefines ext AdmI m (inlineModule m)) (hR : RcFree (inlineModule m)) :
    ModRefines ext (fun fn ps roots env h => AdmI fn ps roots env h ∧ foldAdm fn ps roots env h)
      m (runModule m) := by
  rw [runModule_eq_fold]
  have h1 : ModRefines ext (fun fn ps roots env h => AdmI fn ps roots env h ∧ foldAdm fn ps roots env h)
      m (inlineModule m) := by
    intro fn d hd
    obtain ⟨d', hd', hp, hr⟩ := hI fn d hd
    exact ⟨d', hd', hp, fun roots env h Q hA hQ hE => hr roots env h Q hA.1 hQ hE⟩
  have h2 : ModRefines ext (fun fn ps roots env h => AdmI fn ps roots env h ∧ foldAdm fn ps roots env h)
      (inlineModule m) (foldModule (inlineModule m)) := by
    intro fn d hd
    obtain ⟨d', hd', hp, hr⟩ := fold_modRefines hN _ hR fn d hd
    exact ⟨d', hd', hp, fun roots env h Q hA hQ hE => hr roots env h Q hA.2 hQ hE⟩
  exact h1.trans h2

theorem rcFree_inlineModule {m : Module} (hm : RcFree m) : RcFree (inlineModule m) := by
  intro d hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
  exact rcFree_inlineCode 3 _ _ _ _ (fun c hc => hm c (List.mem_filter.mp hc).1) (hm d0 hd0)

theorem rcFree_foldModule {m : Module} (hm : RcFree m) : RcFree (foldModule m) := by
  intro d hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
  exact rcFree_fold [] _ (hm d0 hd0)

/-- **`InlineCases` preserves the RC-free fragment.** -/
theorem rcFree_runModule {m : Module} (hm : RcFree m) : RcFree (runModule m) := by
  rw [runModule_eq_fold]; exact rcFree_foldModule (rcFree_inlineModule hm)

/-- InlineCases soundness on `RcFree` modules, given only the inlining half `hI`. -/
theorem inline_modRefines_of_rcFree {ext : ExtOracle} {AdmI : DeclAdmitted}
    (hN : ∀ m, ExtNorm (progOf ext m)) {m : Module} (hm : RcFree m)
    (hI : ModRefines ext AdmI m (inlineModule m)) :
    ModRefines ext (fun fn ps roots env h => AdmI fn ps roots env h ∧ foldAdm fn ps roots env h)
      m (runModule m) :=
  inline_modRefines_of_inlineModule hN hI (rcFree_inlineModule hm)

/-! ## Normalization cannot be dropped -/

/-- `f (x0 : i8) := y1 := ctor0 [] [x0]; cases y1 [ctor0 [] [z2] => cases z2 [0:i8 => ret imm 1]
    default ret imm 2]`. -/
def foldNormCode : Code :=
  .alloc 1 0 [] [(0, .i8)] (.cases 1 [.ctorAlt 0 [] [(2, .i8)]
    (.cases 2 [.litAlt (.word .i8 0) (.letLit 3 .obj (.imm 1) (.ret 3))]
      (some (.letLit 3 .obj (.imm 2) (.ret 3))))] none)

def foldNormModule : Module :=
  { moduleName := "foldNorm",
    decls := [{ name := "f", params := [{ id := 0, ty := .scalar .i8 }], retTy := .obj, body := foldNormCode }] }

theorem foldNormModule_rcFree : RcFree foldNormModule := by decide

/-- The folded body copies `x0` itself instead of the clamped field. -/
theorem fold_unnormalized_body : foldCasesCode [] foldNormCode =
    .alloc 1 0 [] [(0, .i8)] (.letOp 2 (.scalar .i8) .copy [0]
      (.cases 2 [.litAlt (.word .i8 0) (.letLit 3 .obj (.imm 1) (.ret 3))]
        (some (.letLit 3 .obj (.imm 2) (.ret 3))))) := rfl

def retOne : Val → Heap → Prop := fun v h => denote h v = some (.imm 1)

theorem retOne_obsClosed : ObsClosed [] retOne := by
  intro v1 h1 v2 h2 he hq
  have := congrArg Prod.fst he
  simp only [observe] at this
  unfold retOne at hq ⊢
  rw [← this]; exact hq

/-- **Proven rejection.** Without a normalized entry environment, folding does not refine the
    `RcFree` module `foldNormModule`, for any oracle. -/
theorem fold_not_modRefines_unnormalized (ext : ExtOracle) :
    ¬ ModRefines ext (fun _ _ _ _ _ => True) foldNormModule (foldModule foldNormModule) := by
  intro hR
  obtain ⟨d', hd', -, hRef⟩ := hR "f" _ rfl
  simp only [find_foldModule, foldNormModule, List.find?, beq_self_eq_true, Option.map_some,
    Option.some.injEq] at hd'
  subst hd'
  have hE : OmniEval (progOf ext foldNormModule) [(0, .word .i8 0x100#64)] [] {} foldNormCode retOne := by
    refine .alloc (objVals := []) (scPairs := [(.i8, 0#64)]) rfl rfl rfl ?_
    refine .cases rfl rfl ?_
    refine .cases rfl rfl ?_
    exact .letLit (.ret rfl rfl (by simp [retOne, denote, denoteAux, evalLit]))
  have hOpt := hRef [] _ {} retOne trivial retOne_obsClosed hE
  simp only [foldDecl, fold_unnormalized_body] at hOpt
  cases hOpt with
  | alloc hob hsc hal hk =>
    cases hob; cases hsc; cases hal
    cases hk with
    | letOp hargs hop hk2 =>
      cases hargs; cases hop
      cases hk2 with
      | cases hs hm hk3 =>
        cases hs; cases hm
        cases hk3 with
        | letLit hk4 =>
          cases hk4 with
          | ret hl _ hq => cases hl; simp [retOne, denote, denoteAux, evalLit] at hq

end LeanNative.Proofs.Passes.InlineFold
