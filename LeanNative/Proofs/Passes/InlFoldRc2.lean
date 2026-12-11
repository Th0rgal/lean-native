import LeanNative.Proofs.Passes.InlFoldRc1

/-!
# `cases` folding refines every reuse-free module (`InlFoldRc2`)

`InlineFoldSim.fold_modRefines` needs `RcFree` (no `rcDec`, no `reuse`). `foldCasesCode` drops every
constructor fact at `rcDec src n` (`n ≠ 0`), so `rcDec` is harmless: the remaining literal facts do
not mention the heap, and `rcDec src 0` leaves the heap unchanged. Only in-place `reuse` stays
excluded. So:

* **`fold_simR`**: the folding simulation for reuse-free code.
* **`fold_modRefinesR`**: `foldModule m` refines every `ReuseFree` module (normalizing oracle,
  normalized entry).
-/

namespace LeanNative.Proofs.Passes.InlFoldRc

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.InlineFold
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-- **The folding simulation.** -/
theorem fold_simR {progR progO : ProgEnv} (hX : progO.extCall = progR.extCall)
    (hPR : ∀ d ∈ progR.decls, reuseFreeCode d.body = true)
    (hFind : ∀ fn d, progR.decls.find? (·.name == fn) = some d →
      ∃ d', progO.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
        d'.body = foldCasesCode [] d.body)
    (hNone : ∀ fn, progR.decls.find? (·.name == fn) = none → progO.decls.find? (·.name == fn) = none)
    (hExtN : ExtNorm progO) {env : VarEnv} {J : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval progR env J h c Q) :
    ∀ (kenv : KnownEnv) (J' : JPEnv), reuseFreeCode c = true → EnvNorm env → JpsNorm J → HeapNorm h →
      KValid kenv env h → FJpsRelR J J' → OmniEval progO env J' h (foldCasesCode kenv c) Q := by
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
  | reuse => intro _ _ hrc; simp [reuseFreeCode] at hrc
  | rcInc hSrc hInc _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    exact .rcInc hSrc hInc (ih kenv J' hrc hN hJ (heapRcInc_norm hH hInc)
      (kvalid_heapPres hK (heapPres_rcInc hInc)) hR)
  | @rcDec env jps h h' src v n k Q hSrc hDec _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    simp only [reuseFreeCode] at hrc
    simp only [foldCasesCode]
    refine .rcDec hSrc hDec (ih _ J' hrc hN hJ (heapRcDec_norm hH hDec) ?_ hR)
    split
    · rename_i hn
      have hn' : n = 0 := beq_iff_eq.mp hn
      subst hn'
      have hh : h' = h := by
        unfold heapRcDec at hDec
        cases v <;> simp only [heapRcDecAux] at hDec <;> split at hDec <;> simp_all
      subst hh; exact hK
    · exact kvalid_clear (fun p hp => hK p (mem_eraseKnown hp).1) h'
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
    simp only [reuseFreeCode, Bool.and_eq_true] at hrc
    have hN' := matchCases_norm hN hH hMatch
    have hKept : OmniEval progO env J' h
        (.cases scrut (foldCasesAltList kenv alts) (foldCasesOpt kenv default?)) Q := by
      obtain ⟨K', hK', hrb, hM'⟩ := matchCases_foldR hK hMatch hrc.1 hrc.2
      exact .cases hScrut hM' (ih K' J' hrb hN' hJ hH hK' hR)
    simp only [foldCasesCode]
    split
    · rename_i l hl
      split
      · rename_i f hf
        have hv := hK _ (lookupKnown_mem hl)
        simp only [FactOK] at hv
        rw [hScrut] at hv; cases hv
        obtain ⟨K', hK', hrb, rfl, rfl⟩ := resolveLit_simR hK hMatch hrc.1 hrc.2 hf
        exact ih K' J' hrb hN' hJ hH hK' hR
      · exact hKept
    · rename_i tag objs scs hl
      split
      · rename_i f hf
        have hv := hK _ (lookupKnown_mem hl)
        obtain ⟨a, o, h1, -, h3, h4, h5, h6, h7, h8⟩ := hv
        rw [hScrut] at h1; cases h1
        obtain ⟨K', hK', hrb, hT⟩ := resolveCtor_simR (prog := progO) (J := J') hK h3 h4 h5 h6 h7 h8
          hMatch hrc.1 hrc.2 hf
        exact hT Q (ih K' J' hrb hN' hJ hH hK' hR)
      · exact hKept
    · exact hKept
  | @jp env jps h id params body k Q _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    simp only [reuseFreeCode, Bool.and_eq_true] at hrc
    simp only [foldCasesCode]
    refine .jp (ih kenv _ hrc.2 hN ⟨⟨hN, hJ⟩, jpsNorm_filter _ hJ⟩ hH hK ⟨?_, fjpsRelR_filter id hR⟩)
    exact ⟨rfl, rfl, rfl, hR, hrc.1, _, rfl, litK_jp hK params⟩
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hArgs hJp hBind _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    obtain ⟨e2, he2, hrel⟩ := fjpsRelR_find id hR hJp
    obtain ⟨i', ps', cap', cj', b'⟩ := e2
    obtain ⟨rfl, rfl, rfl, hcj, hrb, K, rfl, hLK⟩ := hrel
    have he := jpsNorm_find hJ hJp
    simp only [JPEntryNorm] at he
    refine .jmp hArgs he2 hBind (ih K _ hrb (bindParamList_norm (mapM_norm hN hArgs) he.1 hBind)
      ⟨⟨he.1, he.2⟩, jpsNorm_filter _ he.2⟩ hH (kvalid_jmp h hLK hBind)
      ⟨⟨rfl, rfl, rfl, hcj, hrb, K, rfl, hLK⟩, fjpsRelR_filter _ hcj⟩)
  | guardTrue hG _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    simp only [reuseFreeCode, Bool.and_eq_true] at hrc
    exact .guardTrue hG (ih kenv J' hrc.1 hN hJ hH hK hR)
  | guardFalse hG _ ih =>
    intro kenv J' hrc hN hJ hH hK hR
    simp only [reuseFreeCode, Bool.and_eq_true] at hrc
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

/-- **`cases` folding refines every reuse-free module** (normalizing oracle). -/
theorem fold_modRefinesR {ext : ExtOracle} (hN : ∀ m, ExtNorm (progOf ext m)) (m : Module)
    (hm : ReuseFree m) : ModRefines ext foldAdm m (foldModule m) := by
  intro fn d hd
  refine ⟨foldDecl d, by rw [find_foldModule, hd]; rfl, rfl, ?_⟩
  rintro roots env h Q ⟨hEN, hHN⟩ _ hE
  refine fold_simR (progR := progOf ext m) (progO := progOf ext (foldModule m)) rfl hm
    (fun fn' d' hd' => ⟨foldDecl d', by simp only [progOf] at hd' ⊢; rw [find_foldModule, hd']; rfl, rfl, rfl⟩)
    (fun fn' h' => by simp only [progOf] at h' ⊢; rw [find_foldModule, h']; rfl)
    (hN _) hE [] [] (hm d (List.mem_of_find?_eq_some hd)) hEN trivial hHN (kvalid_nil _ _) trivial

end LeanNative.Proofs.Passes.InlFoldRc
