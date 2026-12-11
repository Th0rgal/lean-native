import LeanNative.Proofs.Passes.InlOwnSim

/-!
# The inlining half on the RC-free fragment (`LeanNative.Proofs.Passes.InlRcFree`)

First instance of `inline_modRefinesOn_of_inv`: the well-formedness invariant of `InlineFragInv`
(well-formed environment and join points, closed heap, RC-free code, growing heap) is closed under
evaluation (`invOK_rcFree`). Hence **`inline_modRefines_rcFree`**: with distinct declaration
names, `inlineModule` refines every `RcFree` module, so the inlining hypothesis `hI` of
`InlineFold.inline_modRefines_of_rcFree` is now proven (`inlineCases_modRefines_rcFree`).
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.InlineFold (inlineModule inline_modRefines_of_inlineModule foldAdm
  rcFree_inlineModule)
open LeanNative.Proofs.Passes.ValNorm (ExtNorm)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup)
open LeanNative.Proofs.Passes.Own (ModRefinesOn)

/-- The RC-free invariant, framed by the heap at frame entry. -/
def rfI (h₀ : Heap) (env : VarEnv) (jps : JPEnv) (h : Heap) (c : Code) : Prop :=
  rcFreeCode c = true ∧ EnvWF env h ∧ HeapClosed h ∧ JpsWF h jps ∧ InlineFrag.Grows h₀ h

/-- What an RC-free frame returns. -/
def rfPo (h₀ : Heap) (v : Val) (h : Heap) : Prop := InlineFrag.Grows h₀ h ∧ HeapClosed h ∧ valWellFormed h v = true

theorem invOK_rcFree {prog : ProgEnv} (hP : ∀ d ∈ prog.decls, rcFreeCode d.body = true) (hX : ExtGrow prog) :
    InvOK prog rfI rfPo := by
  refine ⟨?ret, ?lit, ?op, ?alloc, ?reuse, ?inc, ?dec, ?args, ?int, ?ext, ?cases, ?jp, ?jmp, ?guard⟩
  case ret => exact fun F env jps h x v ⟨_, hE, hC, _, hg⟩ hl => ⟨hg, hC, hE x v hl⟩
  case lit =>
    exact fun F env jps h d t l k ⟨hc, hE, hC, hJ, hg⟩ =>
      ⟨by simpa [rcFreeCode] using hc, envWF_bind hE d (evalLit_wf h l), hC, hJ, hg⟩
  case op =>
    exact fun F env jps h d t op as k vs v ⟨hc, hE, hC, hJ, hg⟩ hm hp =>
      ⟨by simpa [rcFreeCode] using hc, envWF_bind hE d (evalPrimOp_wf hC (rcFree_args_wf hE hm) hp), hC, hJ, hg⟩
  case alloc =>
    intro F env jps h h' d tag os ss k ovs sps v ⟨hc, hE, hC, hJ, hg⟩ _ _ ha
    obtain ⟨hg', hC', hv⟩ := heapAlloc_inv ha hC
    exact ⟨by simpa [rcFreeCode] using hc, envWF_bind (envWF_grow hg' hE) d hv, hC', jpsWF_grow hg' hJ,
      grows_trans hg hg'⟩
  case reuse => intro F env jps h h' d sl slv tag os ss k ovs sps v ⟨hc, _⟩; simp [rcFreeCode] at hc
  case inc =>
    intro F env jps h h' s m k v ⟨hc, hE, hC, hJ, hg⟩ _ hi
    obtain ⟨hg', hC'⟩ := heapRcInc_inv hi hC
    exact ⟨by simpa [rcFreeCode] using hc, envWF_grow hg' hE, hC', jpsWF_grow hg' hJ, grows_trans hg hg'⟩
  case dec => intro F env jps h h' s m k v ⟨hc, _⟩; simp [rcFreeCode] at hc
  case args => exact fun F env jps h d t fn as k vs ⟨_, hE, _⟩ hm => rcFree_args_wf hE hm
  case int =>
    intro F env jps h d t fn as k vs dd ce ⟨hc, hE, hC, hJ, hg⟩ hm hf hb
    refine ⟨h, ⟨hP dd (List.mem_of_find?_eq_some hf), bindParamList_wf (rcFree_args_wf hE hm) (envWF_nil h) hb,
      hC, trivial, grows_refl h⟩, fun v h' ⟨hg', hC', hv⟩ => ?_⟩
    exact ⟨by simpa [rcFreeCode] using hc, envWF_bind (envWF_grow hg' hE) d hv, hC', jpsWF_grow hg' hJ,
      grows_trans hg hg'⟩
  case ext =>
    intro F env jps h d t fn as k vs Qx ⟨hc, hE, hC, hJ, hg⟩ hm _ hx
    refine ⟨GInv h Qx, hX fn vs h Qx hx (rcFree_args_wf hE hm) hC, fun v h' ⟨hq, hg', hC', hv⟩ => ⟨hq, ?_⟩⟩
    exact ⟨by simpa [rcFreeCode] using hc, envWF_bind (envWF_grow hg' hE) d hv, hC', jpsWF_grow hg' hJ,
      grows_trans hg hg'⟩
  case cases =>
    intro F env jps h s alts df sv env' br ⟨hc, hE, hC, hJ, hg⟩ _ hmc
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    obtain ⟨hE', hbr⟩ := matchCases_inv hC hE hmc
    refine ⟨?_, hE', hC, hJ, hg⟩
    rcases hbr with ⟨a, ha, rfl⟩ | hd
    · exact rcFreeAltList_mem hc.1 ha
    · cases df with
      | none => cases hd
      | some c => cases hd; simpa [rcFreeOpt] using hc.2
  case jp =>
    intro F env jps h i ps b k ⟨hc, hE, hC, hJ, hg⟩
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    exact ⟨hc.2, hE, hC, ⟨⟨hE, hJ, hc.1⟩, jpsWF_filter _ hJ⟩, hg⟩
  case jmp =>
    intro F env jps h i as vs ps ce cj b env' ⟨_, hE, hC, hJ, hg⟩ hm hf hb
    obtain ⟨hcE, hcJ, hcb⟩ := jpsWF_find hJ hf
    exact ⟨F, ⟨hcb, bindParamList_wf (rcFree_args_wf hE hm) hcE hb, hC, ⟨⟨hcE, hcJ, hcb⟩, jpsWF_filter _ hcJ⟩, hg⟩,
      fun _ _ hp => hp⟩
  case guard =>
    intro F env jps h g f r ⟨hc, hE, hC, hJ, hg⟩
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    exact ⟨fun _ => ⟨hc.1, hE, hC, hJ, hg⟩, fun _ => ⟨hc.2, hE, hC, hJ, hg⟩⟩

/-- Entry admission of the RC-free instance: well-formed parameters only, closed heap. -/
def rfAdm : DeclAdmitted := fun _ ps _ env h =>
  EnvWF env h ∧ HeapClosed h ∧ ∀ x v, env.lookup? x = some v → x ∈ ps.map (·.id)

/-- **The inlining half of InlineCases refines every RC-free module with distinct names.** -/
theorem inline_modRefines_rcFree {ext : ExtOracle} {m : Module} (hN : NamesNodup m) (hm : RcFree m)
    (hX : ExtGrow (progOf ext m)) : ModRefines ext rfAdm m (inlineModule m) := by
  have h := inline_modRefinesOn_of_inv (ext := ext) hN (fun _ => True) rfAdm rfI rfPo
    (invOK_rcFree (fun d hd => hm d hd) hX)
    (fun fn d roots env h hd _ ⟨hE, hC, hdom⟩ =>
      ⟨⟨h, hm d (List.mem_of_find?_eq_some hd), hE, hC, trivial, grows_refl h⟩, hdom⟩)
  exact fun fn d hd => h fn d hd trivial

/-- **InlineCases soundness on the RC-free fragment, with no inlining hypothesis left.** -/
theorem inlineCases_modRefines_rcFree {ext : ExtOracle} (hN0 : ∀ m, ExtNorm (progOf ext m)) {m : Module}
    (hN : NamesNodup m) (hm : RcFree m) (hX : ExtGrow (progOf ext m)) :
    ModRefines ext (fun fn ps roots env h => rfAdm fn ps roots env h ∧ foldAdm fn ps roots env h) m (runModule m) :=
  inline_modRefines_of_inlineModule hN0 (inline_modRefines_rcFree hN hm hX) (rcFree_inlineModule hm)

end LeanNative.Proofs.Passes.InlOwn
