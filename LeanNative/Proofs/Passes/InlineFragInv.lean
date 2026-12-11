import LeanNative.Proofs.Passes.InlineFrag

/-!
# RC-free evaluations keep the state well-formed (`LeanNative.Proofs.Passes.InlineFragInv`)

`rcFree_inv`: in an RC-free program with a heap-growing oracle (`ExtGrow`), every evaluation of
RC-free code from a well-formed state satisfies the strengthened postcondition `GInv`: the heap
only grows, stays closed, and the result is well-formed. Together with `rcFree_args_wf` this
discharges the well-formed-arguments hypothesis of `inline_call_eval` at every call of the run
(`inline_call_eval_of_envWF`). `rcFreeModule` is a non-vacuity witness: it is `RcFree` and the
pass inlines its call (`rcFreeModule_inlines`).
-/

namespace LeanNative.Proofs.Passes.InlineFrag

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

theorem gInv_trans {h h' : Heap} {Q : Val → Heap → Prop} (hg : Grows h h') {v : Val} {h'' : Heap}
    (hq : GInv h' Q v h'') : GInv h Q v h'' :=
  ⟨hq.1, grows_trans hg hq.2.1, hq.2.2⟩

/-- **The RC-free fragment preserves well-formed states.** -/
theorem rcFree_inv {prog : ProgEnv} (hP : ∀ d ∈ prog.decls, rcFreeCode d.body = true)
    (hX : ExtGrow prog) {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval prog env jps h c Q) :
    rcFreeCode c = true → EnvWF env h → HeapClosed h → JpsWF h jps →
      OmniEval prog env jps h c (GInv h Q) := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro _ _ hC _
    exact .ret hl hw ⟨hq, grows_refl h, hC, hw⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro hc hE hC hJ
    exact .letLit (ih hc (envWF_bind hE dst (evalLit_wf h lit)) hC hJ)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro hc hE hC hJ
    exact .letOp hm he (ih hc (envWF_bind hE dst (evalPrimOp_wf hC (rcFree_args_wf hE hm) he)) hC hJ)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro hc hE hC hJ
    obtain ⟨hg, hC', hv⟩ := heapAlloc_inv ha hC
    exact .alloc hm hs ha (OmniEval.mono (ih hc (envWF_bind (envWF_grow hg hE) dst hv) hC'
      (jpsWF_grow hg hJ)) (fun _ _ hq => gInv_trans hg hq))
  | reuse => intro hc; simp [rcFreeCode] at hc
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro hc hE hC hJ
    obtain ⟨hg, hC'⟩ := heapRcInc_inv hi hC
    exact .rcInc hl hi (OmniEval.mono (ih hc (envWF_grow hg hE) hC' (jpsWF_grow hg hJ))
      (fun _ _ hq => gInv_trans hg hq))
  | rcDec => intro hc; simp [rcFreeCode] at hc
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro hc hE hC hJ
    have hd := hP d (List.mem_of_find?_eq_some hf)
    refine .callInternal hm hf hb (ihb hd (bindParamList_wf (rcFree_args_wf hE hm) (envWF_nil h) hb)
      hC trivial) ?_
    intro v hMid ⟨hq, hg, hC', hv⟩
    exact OmniEval.mono (ihk v hMid hq hc (envWF_bind (envWF_grow hg hE) dst hv) hC'
      (jpsWF_grow hg hJ)) (fun _ _ hq => gInv_trans hg hq)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro hc hE hC hJ
    refine .callExtern hm hf (hX fn argVals h Qmid hx (rcFree_args_wf hE hm) hC) ?_
    intro v hMid ⟨hq, hg, hC', hv⟩
    exact OmniEval.mono (ihk v hMid hq hc (envWF_bind (envWF_grow hg hE) dst hv) hC'
      (jpsWF_grow hg hJ)) (fun _ _ hq => gInv_trans hg hq)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro hc hE hC hJ
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    obtain ⟨hE', hbr⟩ := matchCases_inv hC hE hmc
    refine .cases hl hmc (ih ?_ hE' hC hJ)
    rcases hbr with ⟨a, ha, rfl⟩ | hd
    · exact rcFreeAltList_mem hc.1 ha
    · subst hd; exact hc.2
  | @jp env jps h id params body k Q _ ih =>
    intro hc hE hC hJ
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    exact .jp (ih hc.2 hE hC ⟨⟨hE, hJ, hc.1⟩, jpsWF_filter _ hJ⟩)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro _ hE hC hJ
    obtain ⟨hcE, hcJ, hcb⟩ := jpsWF_find hJ hf
    exact .jmp hm hf hb (ih hcb (bindParamList_wf (rcFree_args_wf hE hm) hcE hb) hC
      ⟨⟨hcE, hcJ, hcb⟩, jpsWF_filter _ hcJ⟩)
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    intro hc hE hC hJ
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    exact .guardTrue hg (ih hc.1 hE hC hJ)
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    intro hc hE hC hJ
    simp only [rcFreeCode, Bool.and_eq_true] at hc
    exact .guardFalse hg (ih hc.2 hE hC hJ)

open LeanNative.Proofs.Passes.InlineShift in
open LeanNative.Transform.InlineCases in
/-- `inline_call_eval` with the well-formed-arguments hypothesis discharged by a well-formed
    environment. -/
theorem inline_call_eval_of_envWF {vOff jpOff retJp : Nat} {prog : ProgEnv} {env : VarEnv}
    {jps : JPEnv} {h : Heap} {rp : Param} {args : List VarId} {k : Code} {Q : Val → Heap → Prop}
    {d : Decl} {argVals : List Val} {calleeEnv : VarEnv} {Qmid : Val → Heap → Prop}
    (hm : args.mapM env.lookup? = some argVals)
    (hb : bindParamList d.params argVals [] = some calleeEnv)
    (hbody : OmniEval prog calleeEnv [] h d.body Qmid)
    (hk : ∀ v hMid, Qmid v hMid → OmniEval prog (env.bind rp.id v)
      (.mk retJp [rp] env jps k :: jps.filter (fun e => e.id != retJp)) hMid k Q)
    (hE : EnvWF env h) (hargs : ∀ a ∈ args, a < vOff)
    (hjps : ∀ e ∈ jps, e.id < jpOff) (hB : d.body.maxJp + jpOff < retJp) :
    OmniEval prog env jps h
      (.jp retJp [rp] k (bindCopies (argCopies vOff d.params args) (tr vOff jpOff retJp d.body))) Q :=
  inline_call_eval hm hb hbody hk (rcFree_args_wf hE hm) hargs hjps hB

/-! ## Non-vacuity -/

/-- `f (x0) := x1 := g(x0); ret x1`, `g (y0) := y1 := imm 0; ret y1`. -/
def rcFreeModule : Module :=
  { moduleName := "rcfree", decls :=
    [ { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj,
        body := .call 1 .obj "g" [0] (.ret 1) },
      { name := "g", params := [{ id := 0, ty := .obj }], retTy := .obj,
        body := .letLit 1 .obj (.imm 0) (.ret 1) } ] }

theorem rcFreeModule_rcFree : RcFree rcFreeModule := by decide

open LeanNative.Transform.InlineCases in
/-- The pass does inline `g` into `f`. -/
theorem rcFreeModule_inlines :
    ((runModule rcFreeModule).decls.head?.map (·.body)) =
      some (.letOp 3 .obj .copy [0] (.letLit 4 .obj (.imm 0) (.letOp 1 .obj .copy [4] (.ret 1)))) := by
  rfl

end LeanNative.Proofs.Passes.InlineFrag
