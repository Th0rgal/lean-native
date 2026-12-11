import LeanNative.Proofs.Ingest.IngestSimHeapReset

/-!
# Track C (stream C3): faithful `reset` / `reuse` (`IngestSimReset`)

Ingest lowers `let t := reset n x` the way `EmitC.emitReset` does: an `isUniqueObj x` guard; the
exclusive arm releases each field (`projObj`, `rcDec`, `lean_ctor_set x i box(0)`) and passes `x` as the
token, the shared arm runs `rcDec x` and passes `box(0)`; both jump to a fresh `jp` holding the
continuation. `let r := reuse t c u args` is an `isUniqueObj t` guard: in place (`lean_ctor_set` per
field, `lean_ctor_set_tag` iff `u`, scalar area kept) or a fresh `alloc`, again merged by a `jp`.

The heaps of `LCNFEval` and `OmniEval` are *equal* after every step (no window relation):
* `simR_resetExcl`, `simR_resetShared`: both `reset` rules, no side condition.
* `simR_reuseAlloc`: `reuseAlloc` (scalar token), no side condition.
* `simR_reuseInPlace`: `reuseInPlace` under two runtime facts `LCNFEval.reuseInPlace` does not check:
  the token cell is still unique (`o.rc = 1`) and no new field is the token cell itself
  (counterexamples in `STREAMS-CHANGES.md`).

The continuation hypothesis is quantified over the `jp` environment (the merge `jp` extends it), with
the caller's invariant `PJ jpsN` closed under that extension (`hPJ`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs
open LeanNative.Proofs.Passes.HeapRename (lookup_writeCell_self)

/-! ## One `lean_ctor_release` step -/

theorem releaseFields_prefix {h : Heap} {a : Addr} {i : Nat} {h1 : Heap}
    (e : releaseFields h a (i + 1) = some h1) : ∃ h0, releaseFields h a i = some h0 := by
  simp only [releaseFields, Option.bind_eq_bind] at e
  cases e1 : releaseFields h a i with
  | none => rw [e1] at e; cases e
  | some h0 => exact ⟨h0, rfl⟩

theorem releaseFields_of_le {h : Heap} {a : Addr} :
    ∀ (m j : Nat) {hE : Heap}, releaseFields h a (j + m) = some hE → ∃ h0, releaseFields h a j = some h0
  | 0, _, hE, e => ⟨hE, e⟩
  | m + 1, j, _, e =>
    let ⟨_, e0⟩ := releaseFields_prefix (i := j + m) e
    releaseFields_of_le m j e0

theorem releaseFields_step {h : Heap} {a : Addr} {o : HeapObj} (hlook : h.lookup? a = some o) (hrc : o.rc = 1)
    {j : Nat} {hj hj1 : Heap} (ej : releaseFields h a j = some hj) (ej1 : releaseFields h a (j + 1) = some hj1) :
    ∃ v h2, evalPrimOp (.projObj j) [.ptr a] hj = some v ∧ heapRcDec hj v 1 = some h2 ∧
      heapObjSet h2 a j (.imm 0) = some hj1 := by
  have hjl : j + 1 ≤ o.objs.length := releaseFields_le hlook hrc (j + 1) ej1
  obtain ⟨hl1, -⟩ := releaseFields_erase hlook hrc j hj (by omega) ej
  have hv : o.objs[j]? = some o.objs[j] := List.getElem?_eq_getElem (by omega)
  simp only [releaseFields, Option.bind_eq_bind, ej, Option.bind_some, hl1,
    releasedObj_get (by omega : j < o.objs.length), hv] at ej1
  cases e2 : heapRcDec hj o.objs[j] 1 with
  | none => rw [e2] at ej1; cases ej1
  | some h2 =>
    rw [e2] at ej1
    simp only [Option.bind_some] at ej1
    cases e3 : h2.lookup? a with
    | none => rw [e3] at ej1; cases ej1
    | some o2 =>
      rw [e3] at ej1
      simp only [Option.bind_some, Option.some.injEq] at ej1
      have ho2 : o2 = releasedObj o j := by
        obtain ⟨o1, e1', le, eq⟩ := decAux_hle a _ _ _ _ _ e2 o2 e3
        rw [hl1] at e1'; cases e1'
        have := lookup_rc_pos' e3
        have hr1 : (releasedObj o j).rc = 1 := hrc
        exact obj_eq_of_rc eq (by omega)
      subst ho2
      refine ⟨o.objs[j], h2, ?_, e2, ?_⟩
      · simp [evalPrimOp, hl1, releasedObj_get (by omega : j < o.objs.length), hv]
      · have hr1 : (releasedObj o j).rc = 1 := hrc
        have hlen : j < (releasedObj o j).objs.length := by simp [releasedObj]; omega
        rw [hr1] at ej1
        simp [heapObjSet, e3, hr1, hlen, valWellFormed, ej1]

/-! ## The release prefix -/

theorem release_sim {progN : ProgEnv} {jps : JPEnv} {Q : Val → Heap → Prop} (hS : ShimAgree progN)
    {h : Heap} {a : Addr} {o : HeapObj} (hlook : h.lookup? a = some o) (hrc : o.rc = 1) (x : VarId)
    (K : LNIR0.Code) :
    ∀ (m j : Nat) (ctx : IngestCtx) (env : VarEnv) (hj hE : Heap), releaseFields h a j = some hj →
      releaseFields h a (j + m) = some hE → env.lookup? x = some (.ptr a) → x < ctx.nextVar →
      (∀ env', env'.lookup? x = some (.ptr a) → OmniEval progN env' jps hE K Q) →
      OmniEval progN env jps hj ((releaseFieldsCode x (List.range' j m) ctx).1 K) Q
  | 0, j, ctx, env, hj, hE, ej, eE, hx, _, hK => by
    simp only [Nat.add_zero] at eE
    rw [ej] at eE; cases eE
    exact hK env hx
  | m + 1, j, ctx, env, hj, hE, ej, eE, hx, hlt, hK => by
    have eE' : releaseFields h a (j + 1 + m) = some hE := by
      rw [show j + 1 + m = j + (m + 1) by omega]; exact eE
    obtain ⟨hj1, ej1⟩ := releaseFields_of_le m (j + 1) eE'
    obtain ⟨v, h2, hp, hd, hs⟩ := releaseFields_step hlook hrc ej ej1
    simp only [List.range'_succ, releaseFieldsCode]
    have l1 := Nat.lt_succ_of_lt hlt
    have l2 := Nat.lt_succ_of_lt l1
    have l3 := Nat.lt_succ_of_lt l2
    have n0 : x ≠ ctx.nextVar := Nat.ne_of_lt hlt
    have n1 : x ≠ ctx.nextVar + 1 := Nat.ne_of_lt l1
    have n2 : x ≠ ctx.nextVar + 1 + 1 := Nat.ne_of_lt l2
    have n3 : x ≠ ctx.nextVar + 1 + 1 + 1 := Nat.ne_of_lt l3
    have m12 : ctx.nextVar + 1 ≠ ctx.nextVar + 1 + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    refine .letOp (by simp [hx]) hp (.rcDec (venv_lookup_bind_self _ _ _) hd
      (.letLit (.letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = hj1) ?_
        (hS.ext _ (by simp)) (hS.oset _ _ _ _ _ _ hs ⟨rfl, rfl⟩) ?_))))
    · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, venv_lookup_bind_ne _ _ n0,
        venv_lookup_bind_ne _ _ n1, venv_lookup_bind_ne _ _ n2, venv_lookup_bind_ne _ _ m12, hx]
    · rintro w hMid ⟨-, rfl⟩
      refine release_sim hS hlook hrc x K m (j + 1) _ _ hMid hE ej1 eE' ?_ ?_ hK
      · simp [IngestCtx.allocTemp, venv_lookup_bind_ne _ _ n0, venv_lookup_bind_ne _ _ n1,
          venv_lookup_bind_ne _ _ n2, venv_lookup_bind_ne _ _ n3, hx]
      · exact Nat.lt_succ_of_lt l3

/-! ## `reset` -/

/-- The merge `jp`'s environment: `e` in front of `jpsN` (shadowing `e.id`). -/
def jpExt (e : JPEntry) (jpsN : JPEnv) : JPEnv := e :: jpsN.filter (fun x => x.id != e.id)

theorem VarAgree.allocJpTemp {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hA : VarAgree ctx ρ env) :
    VarAgree ctx.allocJpTemp.2 ρ env := hA

/-- **Exclusive `reset`** (`LCNFEval.resetExcl`): the guard takes the release arm. -/
theorem simR_resetExcl {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h hL : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {nR : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} (hS : ShimAgree progN)
    (hv : d.value = .reset nR y) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hrc : o.rc = 1) (hrel : releaseFields h a nR = some hL)
    {PJ : JPEnv → IngestCtx → Prop} (hPc : ∀ j, HeapPClosed (PJ j))
    (hPJ : ∀ c e, CtxWF c → PJ jpsN c → e.id = c.nextJp → PJ (jpExt e jpsN) c.allocJpTemp.2)
    (ih : ∀ jpsN', HeapIH (PJ jpsN') progN jpsN' [] (ρ.bind d.fvarId (.ptr a)) hL k Q)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (cd, ctx')) (hw : CtxWF ctx)
    (hP : PJ jpsN ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨srcId, sty, rel, c1, k', hlx, hr, hk, rfl⟩ := lower_let_reset_inv hv hl
  have hb : BumpOf ctx c1 := by
    have := releaseFieldsCode_bump srcId (List.range nR) ctx
    rwa [hr] at this
  have hb1 : BumpOf ctx c1.allocTemp.2 := hb.trans (BumpOf.allocTemp _)
  have hw1 : CtxWF c1.allocTemp.2 := hb1.wf hw
  have hwJ : CtxWF c1.allocTemp.2.allocJpTemp.2 := (allocJpTemp_grows hw1).1
  have hAJ : VarAgree c1.allocTemp.2.allocJpTemp.2 ρ env := VarAgree.allocJpTemp (VarAgree.ofBump hb1 hA)
  have hxe : env.lookup? srcId = some (.ptr a) := hA.lookup hy hlx
  have hxlt : srcId < ctx.nextVar := hw.1 _ (lookupVar_mem hlx)
  have hrel0 : releaseFields h a (0 + nR) = some hL := by rw [Nat.zero_add]; exact hrel
  have hcode : rel = (releaseFieldsCode srcId (List.range' 0 nR) ctx).1 := by
    rw [← List.range_eq_range', hr]
  refine .jp (.guardTrue (by simp [evalGuard, hxe, ha, hrc]) ?_)
  rw [hcode]
  refine release_sim hS ha hrc srcId _ nR 0 ctx env h hL rfl hrel0 hxe hxlt (fun env' hx' => ?_)
  refine OmniEval.jmp (argVals := [.ptr a]) (by simp [hx']) (List.find?_cons_of_pos (by simp [JPEntry.id])) rfl ?_
  exact ih _ n _ _ _ _ hk (allocVar_wf hwJ _ _)
    ((hPc _).2.2.2 _ _ _ (by simp) (hPJ _ _ hw1 ((hPc jpsN).2.1 _ _ hb1 hP) rfl))
    (varAgreeEx_nil.2 (hAJ.bind hwJ _ _ _))

/-- **Shared `reset`** (`LCNFEval.resetShared`): the guard takes the `rcDec` arm, token `box(0)`. -/
theorem simR_resetShared {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h h' : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {nR : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .reset nR y) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hrc : o.rc ≠ 1) (hdec : heapRcDec h (.ptr a) 1 = some h')
    {PJ : JPEnv → IngestCtx → Prop} (hPc : ∀ j, HeapPClosed (PJ j))
    (hPJ : ∀ c e, CtxWF c → PJ jpsN c → e.id = c.nextJp → PJ (jpExt e jpsN) c.allocJpTemp.2)
    (ih : ∀ jpsN', HeapIH (PJ jpsN') progN jpsN' [] (ρ.bind d.fvarId (.imm 0)) h' k Q)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (cd, ctx')) (hw : CtxWF ctx)
    (hP : PJ jpsN ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨srcId, sty, rel, c1, k', hlx, hr, hk, rfl⟩ := lower_let_reset_inv hv hl
  have hb : BumpOf ctx c1 := by
    have := releaseFieldsCode_bump srcId (List.range nR) ctx
    rwa [hr] at this
  have hb1 : BumpOf ctx c1.allocTemp.2 := hb.trans (BumpOf.allocTemp _)
  have hw1 : CtxWF c1.allocTemp.2 := hb1.wf hw
  have hwJ : CtxWF c1.allocTemp.2.allocJpTemp.2 := (allocJpTemp_grows hw1).1
  have hAJ : VarAgree c1.allocTemp.2.allocJpTemp.2 ρ env := VarAgree.allocJpTemp (VarAgree.ofBump hb1 hA)
  have hxe : env.lookup? srcId = some (.ptr a) := hA.lookup hy hlx
  refine .jp (.guardFalse (by simp [evalGuard, hxe, ha, hrc]) (.rcDec hxe hdec (.letLit ?_)))
  refine OmniEval.jmp (argVals := [.imm 0]) (by simp [venv_lookup_bind_self, evalLit]) (List.find?_cons_of_pos (by simp [JPEntry.id])) rfl ?_
  exact ih _ n _ _ _ _ hk (allocVar_wf hwJ _ _)
    ((hPc _).2.2.2 _ _ _ (by simp) (hPJ _ _ hw1 ((hPc jpsN).2.1 _ _ hb1 hP) rfl))
    (varAgreeEx_nil.2 (hAJ.bind hwJ _ _ _))

/-! ## In-place `reuse`: the field writes -/

theorem take_set_succ {α : Type} (os : List α) (j : Nat) (w : α) (hj : j < os.length) :
    (os.set j w).take (j + 1) = os.take j ++ [w] := by
  simp only [List.set_eq_take_append_cons_drop, hj, ↓reduceIte, List.take_append]
  simp [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)]

theorem writeCell_twice (h : Heap) (a : Addr) (o1 o2 : HeapObj) :
    (h.writeCell a o1).writeCell a o2 = h.writeCell a o2 := by
  simp only [Heap.writeCell, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
    List.filter_filter, Bool.and_self]

/-- The `lean_ctor_set` writes of `ov` at indices `j, j+1, …` into the cell `a` (`rc = 1`). The current
    heap is `h` itself (no write yet) or `h` with the cell's fields `os`. -/
theorem ctorSet_sim {progN : ProgEnv} {jps : JPEnv} {Q : Val → Heap → Prop} (hS : ShimAgree progN)
    {h : Heap} {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o) (hrc : o.rc = 1) (x : VarId)
    (K : LNIR0.Code) :
    ∀ (ov : List VarId) (j : Nat) (ctx : IngestCtx) (env : VarEnv) (hc : Heap) (os ws : List Val),
      (hc = h.writeCell a { o with objs := os } ∨ (hc = h ∧ os = o.objs ∧ ov ≠ [])) →
      os.length = j + ov.length → ov.mapM env.lookup? = some ws →
      (∀ w ∈ ws, valWellFormed (h.eraseCell a) w = true) →
      env.lookup? x = some (.ptr a) → x < ctx.nextVar → (∀ y ∈ ov, y < ctx.nextVar) →
      (∀ env', env'.lookup? x = some (.ptr a) → FrameBelow ctx.nextVar env env' →
        OmniEval progN env' jps (h.writeCell a { o with objs := os.take j ++ ws }) K Q) →
      OmniEval progN env jps hc ((ctorSetCode x (ov.zip (List.range' j ov.length)) ctx).1 K) Q
  | [], j, ctx, env, hc, os, ws, hform, hlen, hm, _, hx, _, _, hK => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    rcases hform with rfl | ⟨-, -, hne⟩
    · simp only [List.length_nil, Nat.add_zero] at hlen
      have : os.take j ++ [] = os := by rw [List.append_nil, List.take_of_length_le (by omega)]
      simp only [List.zip_nil_left, ctorSetCode]
      rw [← this]
      exact hK env hx (fun _ _ => rfl)
    · exact absurd rfl hne
  | y :: ov, j, ctx, env, hc, os, ws, hform, hlen, hm, hwf, hx, hlt, hyl, hK => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨w, hw, ws', hws', rfl⟩ := hm
    have hjl : j < os.length := by simp at hlen; omega
    have hlook : hc.lookup? a = some { o with objs := os } := by
      rcases hform with rfl | ⟨rfl, rfl, -⟩
      · exact lookup_writeCell_self _ _ _ (by simp; omega)
      · exact ho
    have hwfw : valWellFormed (hc.eraseCell a) w = true := by
      rcases hform with rfl | ⟨rfl, -, -⟩
      · rw [eraseCell_writeCell_self]; exact hwf w (List.mem_cons_self ..)
      · exact hwf w (List.mem_cons_self ..)
    have hset : heapObjSet hc a j w = some (h.writeCell a { o with objs := os.set j w }) := by
      simp only [heapObjSet, hlook, hrc, hjl, hwfw, ↓reduceIte]
      rcases hform with rfl | ⟨rfl, -, -⟩
      · rw [writeCell_twice]
      · rfl
    have l1 := Nat.lt_succ_of_lt hlt
    have n0 : x ≠ ctx.nextVar := Nat.ne_of_lt hlt
    have ny : y ≠ ctx.nextVar := Nat.ne_of_lt (hyl y (List.mem_cons_self ..))
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, ctorSetCode, IngestCtx.allocTemp]
    refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h.writeCell a { o with objs := os.set j w })
      ?_ (hS.ext _ (by simp)) (hS.oset _ _ _ _ _ _ hset ⟨rfl, rfl⟩) ?_)
    · simp [evalLit, venv_lookup_bind_self, venv_lookup_bind_ne _ _ n0, venv_lookup_bind_ne _ _ ny, hx, hw]
    · rintro v hMid ⟨-, rfl⟩
      have hF1 : FrameBelow ctx.nextVar env ((env.bind ctx.nextVar
          (evalLit (.word .i32 (BitVec.ofNat 64 j)))).bind (ctx.nextVar + 1) v) := fun z hz => by
        rw [venv_lookup_bind_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hz)), venv_lookup_bind_ne _ _ (Nat.ne_of_lt hz)]
      refine ctorSet_sim hS ho hrc x K ov (j + 1) _ _ _ (os.set j w) ws' (Or.inl rfl)
        (by simp at hlen ⊢; omega) ?_ (fun w' hw' => hwf w' (List.mem_cons_of_mem _ hw')) ?_
        (Nat.lt_succ_of_lt l1) ?_ ?_
      · rw [← hws']
        exact mapM_frame (n := ctx.nextVar) hF1 ov (fun z hz => hyl z (List.mem_cons_of_mem _ hz))
      · rw [hF1 x hlt]; exact hx
      · intro z hz; exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hyl z (List.mem_cons_of_mem _ hz)))
      · intro env' hx' hF'
        rw [take_set_succ os j w hjl, List.append_assoc, List.singleton_append]
        exact hK env' hx' (fun z hz => by
          rw [hF' z (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hz)), hF1 z hz])

/-! ## `reuse` -/

/-- Counter bookkeeping shared by both `reuse` arms. -/
theorem reuse_bumps {ctx1 c2 c3 : IngestCtx} {slotId : VarId} {ov : List VarId}
    {sets tagc : LNIR0.Code → LNIR0.Code} {t : Option Nat}
    (hs : ctorSetCode slotId (ov.zip (List.range ov.length)) ctx1 = (sets, c2))
    (ht : setTagCode slotId t c2 = (tagc, c3)) : BumpOf ctx1 c3.allocTemp.2.allocTemp.2 := by
  have b2 := ctorSetCode_bump slotId (ov.zip (List.range ov.length)) ctx1
  have b3 := setTagCode_bump slotId t c2
  rw [hs] at b2
  rw [ht] at b3
  exact ((b2.trans b3).trans (BumpOf.allocTemp _)).trans (BumpOf.allocTemp _)

/-- **`reuse` of a scalar token** (`LCNFEval.reuseAlloc`): the guard takes the `alloc` arm. -/
theorem simR_reuseAlloc {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h h' : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {tok : FVarId} {c : Lean.Compiler.LCNF.CtorInfo} {u : Bool}
    {args : Array (Lean.Compiler.LCNF.Arg .impure)} {t : Nat} {vs : List Val} {v : Val}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .reuse tok c u args) (htok : ρ.lookup? tok = some (.imm t))
    (hvs : argVals ρ args = some vs) (hlen : vs.length = c.size)
    (hal : heapAlloc h c.cidx vs (ctorScalarArea c) = some (v, h'))
    {PJ : JPEnv → IngestCtx → Prop} (hPc : ∀ j, HeapPClosed (PJ j))
    (hPJ : ∀ c e, CtxWF c → PJ jpsN c → e.id = c.nextJp → PJ (jpExt e jpsN) c.allocJpTemp.2)
    (ih : ∀ jpsN', HeapIH (PJ jpsN') progN jpsN' [] (ρ.bind d.fvarId v) h' k Q)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (cd, ctx')) (hw : CtxWF ctx)
    (hP : PJ jpsN ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨slotId, sty, ov, sv, ctx1, wrap, sets, c2, tagc, c3, k', hlx, hc, hs, ht, hk, rfl⟩ :=
    lower_let_reuse_inv hv hl
  have hb1 := ctorFields_bump hc
  have hb3 := reuse_bumps hs ht
  have hw3 : CtxWF c3.allocTemp.2.allocTemp.2 := (hb1.trans hb3).wf hw
  have hwJ : CtxWF c3.allocTemp.2.allocTemp.2.allocJpTemp.2 := (allocJpTemp_grows hw3).1
  have hslot : env.lookup? slotId = some (.imm t) := hA.lookup htok hlx
  have hslt : slotId < ctx.nextVar := hw.1 _ (lookupVar_mem hlx)
  refine ctorFields_sim hc hw hA hvs hlen (fun env1 hA1 hF hm hsc _ => ?_)
  have hslot1 : env1.lookup? slotId = some (.imm t) := by rw [hF slotId hslt]; exact hslot
  have hAJ : VarAgree c3.allocTemp.2.allocTemp.2.allocJpTemp.2 ρ env1 :=
    VarAgree.allocJpTemp (VarAgree.ofBump hb3 hA1)
  refine .jp (.guardFalse (by simp [evalGuard, hslot1]) (.alloc hm hsc hal ?_))
  refine OmniEval.jmp (argVals := [v]) (by simp [venv_lookup_bind_self])
    (List.find?_cons_of_pos (by simp [JPEntry.id])) rfl ?_
  exact ih _ n _ _ _ _ hk (allocVar_wf hwJ _ _)
    ((hPc _).2.2.2 _ _ _ (by simp) (hPJ _ _ hw3 ((hPc jpsN).2.1 _ _ (hb1.trans hb3) hP) rfl))
    (varAgreeEx_nil.2 (hAJ.bind hwJ _ _ _))

/-- **In-place `reuse`** (`LCNFEval.reuseInPlace`). Static side conditions: the arguments fill the
    constructor (`hlen`) and the arm writes something (`hne`). Runtime side conditions
    `LCNFEval.reuseInPlace` does not check: the token cell is unique at the `reuse` (`hrc`), and no new
    field is the token cell itself (`hwf`). -/
theorem simR_reuseInPlace {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h h' : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {tok : FVarId} {c : Lean.Compiler.LCNF.CtorInfo} {u : Bool}
    {args : Array (Lean.Compiler.LCNF.Arg .impure)} {a : Addr} {o : HeapObj} {vs : List Val}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} (hS : ShimAgree progN)
    (hv : d.value = .reuse tok c u args) (htok : ρ.lookup? tok = some (.ptr a))
    (hvs : argVals ρ args = some vs) (hre : reuseInPlace h a c u vs = some h')
    (hlen : vs.length = c.size) (hne : vs ≠ [] ∨ u = true)
    (ho : h.lookup? a = some o) (hrc : o.rc = 1) (hwf : ∀ w ∈ vs, valWellFormed (h.eraseCell a) w = true)
    {PJ : JPEnv → IngestCtx → Prop} (hPc : ∀ j, HeapPClosed (PJ j))
    (hPJ : ∀ c e, CtxWF c → PJ jpsN c → e.id = c.nextJp → PJ (jpExt e jpsN) c.allocJpTemp.2)
    (ih : ∀ jpsN', HeapIH (PJ jpsN') progN jpsN' [] (ρ.bind d.fvarId (.ptr a)) h' k Q)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (cd, ctx')) (hw : CtxWF ctx)
    (hP : PJ jpsN ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨slotId, sty, ov, sv, ctx1, wrap, sets, c2, tagc, c3, k', hlx, hc, hs, ht, hk, rfl⟩ :=
    lower_let_reuse_inv hv hl
  simp only [reuseInPlace, ho, Option.bind_eq_bind, Option.bind_some] at hre
  split at hre
  · rename_i hcond
    have hlo : vs.length = o.objs.length := hcond.1
    simp only [Option.some.injEq] at hre
    subst hre
    have hb1 := ctorFields_bump hc
    have hb3 := reuse_bumps hs ht
    have hw1 : CtxWF ctx1 := hb1.wf hw
    have hw3 : CtxWF c3.allocTemp.2.allocTemp.2 := (hb1.trans hb3).wf hw
    have hwJ : CtxWF c3.allocTemp.2.allocTemp.2.allocJpTemp.2 := (allocJpTemp_grows hw3).1
    have hslot : env.lookup? slotId = some (.ptr a) := hA.lookup htok hlx
    have hslt : slotId < ctx.nextVar := hw.1 _ (lookupVar_mem hlx)
    have hslt1 : slotId < ctx1.nextVar := Nat.lt_of_lt_of_le hslt hb1.2
    refine ctorFields_sim hc hw hA hvs hlen (fun env1 hA1 hF hm hsc hov => ?_)
    have hslot1 : env1.lookup? slotId = some (.ptr a) := by rw [hF slotId hslt]; exact hslot
    have hAJ : VarAgree c3.allocTemp.2.allocTemp.2.allocJpTemp.2 ρ env1 :=
      VarAgree.allocJpTemp (VarAgree.ofBump hb3 hA1)
    have hovl : vs.length = ov.length := mapM_length_of_some ov hm
    -- after the field writes: heap `h1`, cell `{o with objs := vs}`
    let h1 : Heap := if ov = [] then h else h.writeCell a { o with objs := vs }
    have hl1 : h1.lookup? a = some { o with objs := vs } := by
      by_cases hov0 : ov = []
      · subst hov0
        have : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hovl)
        have ho0 : o.objs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlo, this]; rfl)
        simp only [h1, ↓reduceIte]
        rw [ho, this, ← ho0]
      · simp only [h1, hov0, ↓reduceIte]
        exact lookup_writeCell_self _ _ _ (by simp; omega)
    -- the tag write, the copy, and the jump
    have hjoin : ∀ env2, env2.lookup? slotId = some (.ptr a) →
        OmniEval progN env2 (jpExt (JPEntry.mk c3.nextJp [{ id := c3.nextVar + 2, ty := .obj }] env1 jpsN k') jpsN) h1
          (tagc (.letOp c3.nextVar .obj .copy [slotId] (.jmp c3.nextJp [c3.nextVar]))) Q := by
      intro env2 hs2
      have hfin : (if u then h1.writeCell a { o with objs := vs, tag := c.cidx } else h1) =
          h.writeCell a { o with tag := if u then c.cidx else o.tag, objs := vs } := by
        by_cases hov0 : ov = []
        · have hvs0 : vs = [] := List.eq_nil_of_length_eq_zero (by simpa [hov0] using hovl)
          have hu : u = true := by rcases hne with h0 | h0; exact absurd hvs0 h0; exact h0
          have ho0 : o.objs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlo, hvs0]; rfl)
          subst hu
          simp only [h1, hov0, ↓reduceIte, hvs0, ← ho0]
        · simp only [h1, hov0, ↓reduceIte]
          cases u <;> simp [writeCell_twice]
      rw [← hfin] at ih
      have hcopy : ∀ env3, env3.lookup? slotId = some (.ptr a) →
          (if u then h1.writeCell a { o with objs := vs, tag := c.cidx } else h1).lookup? a ≠ none →
          OmniEval progN env3 (jpExt (JPEntry.mk c3.nextJp [{ id := c3.nextVar + 2, ty := .obj }] env1 jpsN k') jpsN)
            (if u then h1.writeCell a { o with objs := vs, tag := c.cidx } else h1)
            (.letOp c3.nextVar .obj .copy [slotId] (.jmp c3.nextJp [c3.nextVar])) Q := by
        intro env3 h3 hlv
        refine OmniEval.letOp (argVals := [.ptr a]) (v := .ptr a) (by simp [h3])
          (by simp [evalPrimOp, valWellFormed, Heap.isLive, Option.isSome_iff_ne_none, hlv]) ?_
        refine OmniEval.jmp (argVals := [.ptr a]) (by simp [venv_lookup_bind_self])
          (List.find?_cons_of_pos (by simp [JPEntry.id])) rfl ?_
        exact ih _ n _ _ _ _ hk (allocVar_wf hwJ _ _)
          ((hPc _).2.2.2 _ _ _ (by simp) (hPJ _ _ hw3 ((hPc jpsN).2.1 _ _ (hb1.trans hb3) hP) rfl))
          (varAgreeEx_nil.2 (hAJ.bind hwJ _ _ _))
      have hc2 : c2.nextVar ≥ ctx1.nextVar := by
        have b2 := ctorSetCode_bump slotId (ov.zip (List.range ov.length)) ctx1
        rw [hs] at b2; exact b2.2
      have n0 : slotId ≠ c2.nextVar := Nat.ne_of_lt (Nat.lt_of_lt_of_le hslt1 hc2)
      have n1 : slotId ≠ c2.nextVar + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hslt1 hc2))
      cases u with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, setTagCode, Prod.mk.injEq] at ht hcopy
        obtain ⟨rfl, rfl⟩ := ht
        exact hcopy env2 hs2 (by rw [hl1]; simp)
      | true =>
        simp only [↓reduceIte, setTagCode, Prod.mk.injEq] at ht hcopy
        obtain ⟨rfl, rfl⟩ := ht
        have hts : heapTagSet h1 a c.cidx = some (h1.writeCell a { o with objs := vs, tag := c.cidx }) := by
          simp [heapTagSet, hl1, hrc]
        refine .letLit (.callExtern
          (Qmid := fun v h'' => v = .unit ∧ h'' = h1.writeCell a { o with objs := vs, tag := c.cidx })
          ?_ (hS.ext _ (by simp)) (hS.setTag _ _ _ _ _ hts ⟨rfl, rfl⟩) ?_)
        · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, venv_lookup_bind_ne _ _ n0, hs2]
        · rintro w hMid ⟨-, rfl⟩
          refine hcopy _ ?_ (by rw [lookup_writeCell_self _ _ _ (by simp; omega)]; simp)
          simp [IngestCtx.allocTemp, venv_lookup_bind_ne _ _ n0, venv_lookup_bind_ne _ _ n1, hs2]
    -- the guard and the field writes
    refine .jp (.guardTrue (by simp [evalGuard, hslot1, ho, hrc]) ?_)
    have hsets : sets = (ctorSetCode slotId (ov.zip (List.range' 0 ov.length)) ctx1).1 := by
      rw [← List.range_eq_range', hs]
    by_cases hov0 : ov = []
    · subst hov0
      simp only [List.zip_nil_left, ctorSetCode, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have : h1 = h := by simp [h1]
      rw [← this]
      exact hjoin env1 hslot1
    · rw [hsets]
      refine ctorSet_sim hS ho hrc slotId _ ov 0 ctx1 env1 h o.objs vs (Or.inr ⟨rfl, rfl, hov0⟩)
        (by omega) hm hwf hslot1 hslt1 hov (fun env' hx' _ => ?_)
      have : h1 = h.writeCell a { o with objs := vs } := by simp [h1, hov0]
      simp only [List.take_zero, List.nil_append]
      rw [← this]
      exact hjoin env' hx'
  · simp at hre

end LeanNative.Proofs.Ingest
