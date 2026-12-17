import LeanNative.Proofs.Ingest.IngestUnfoldIH

/-!
# Track C (stream C4): heap case lemmas against `SimIHP P` for *any* dead-token list `S`

C3's `simH_*` (e77384a) take `HeapIH P` (defeq `SimIHP P`) but fix `S := []` in the non-shared lemmas. After a
shared `reset`/`dec` the continuation runs under `S = tok :: S₀`, so the main induction needs every heap step
at arbitrary `S`. These are C3's proofs replayed with `VarAgreeEx ctx S ρ env`, `P ctx`/`PClosed P`, and
side conditions that every variable the step *reads* is outside `S` (tokens are only read by their own
`dec`, `inFragAux`'s `toks` discipline). `simHP_ctorAlloc` reuses C3's `ctorFields_sim` through `dropToks`.
With `S := []` they coincide with C3's lemmas.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs

/-! ## `VarAgreeEx` plumbing -/

theorem VarAgreeEx.bindV {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx) (fv : FVarId) (ty : LNIRType) (v : Val) :
    VarAgreeEx (ctx.allocVar fv ty).2 S (ρ.bind fv v) (env.bind ctx.nextVar v) := by
  intro fv' v' hS hρ
  by_cases he : fv' = fv
  · subst he
    rw [lenv_lookup_bind_self] at hρ
    cases hρ
    exact ⟨ctx.nextVar, ty, lookupVar_allocVar_self ctx fv' ty, venv_lookup_bind_self _ _ _⟩
  · rw [lenv_lookup_bind_ne ρ v he] at hρ
    obtain ⟨vid, ty', hl, hv⟩ := hA fv' v' hS hρ
    refine ⟨vid, ty', by rw [lookupVar_allocVar_ne ctx ty he]; exact hl, ?_⟩
    rw [venv_lookup_bind_ne env v (Nat.ne_of_lt (hw.1 _ (lookupVar_mem hl)))]
    exact hv

theorem VarAgreeEx.tempV {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx) {x : VarId} (hx : ctx.nextVar ≤ x) (v : Val) :
    VarAgreeEx ctx S ρ (env.bind x v) := by
  intro fv w hS hρ
  obtain ⟨vid, ty, hl, he⟩ := hA fv w hS hρ
  have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hl)
  exact ⟨vid, ty, hl, by rw [venv_lookup_bind_ne env v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hx))]; exact he⟩

/-- Agreement only reads `ctx.vars`. -/
theorem VarAgreeEx.of_vars {c1 c2 : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hv : c2.vars = c1.vars) (hA : VarAgreeEx c1 S ρ env) : VarAgreeEx c2 S ρ env := by
  intro fv w hS hρ
  obtain ⟨vid, ty, hl, he⟩ := hA fv w hS hρ
  refine ⟨vid, ty, ?_, he⟩
  simpa [IngestCtx.lookupVar?, hv] using hl

theorem VarAgreeEx.temp2V {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx) (v w : Val) :
    VarAgreeEx ctx.allocTemp.2.allocTemp.2 S ρ ((env.bind ctx.nextVar v).bind (ctx.nextVar + 1) w) :=
  VarAgreeEx.of_vars rfl ((hA.tempV hw (Nat.le_refl _) v).tempV hw (Nat.le_succ _) w)

theorem lookup_belowV {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx)
    {fv : FVarId} {v : Val} {vid : VarId} {ty : LNIRType} (hS : fv ∉ S) (hρ : ρ.lookup? fv = some v)
    (hl : ctx.lookupVar? fv = some (vid, ty)) (w : Val) :
    (env.bind ctx.nextVar w).lookup? vid = some v := by
  have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hl)
  rw [venv_lookup_bind_ne env w (Nat.ne_of_lt hlt)]; exact hA.lookup hS hρ hl

/-! ## `uproj`, `sproj`, wide `unbox` -/

theorem simHP_uproj {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {i : Nat} {y : FVarId} {a : Addr} {o : HeapObj} {v : Val}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .uproj i y) (hyS : y ∉ S) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hr : readScalar? o (i * 8) .usize = some v) (ih : SimIHP P progN jpsN S (ρ.bind d.fvarId v) h k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨srcId, sty, k', hlk, hk, rfl⟩ := lower_let_uproj_inv hv hl
  refine .letOp (argVals := [.ptr a]) ?_ (readScalar_projScalar ha hr)
    (ih n _ _ _ _ hk (allocVar_wf hw _ _) (hP.alloc _ (by simp) hp) (hA.bindV hw _ _ _))
  simp [hA.lookup hyS hy hlk]

theorem simHP_sproj {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {m off : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {s : ScalarTy} {v : Val} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .sproj m off y) (hs : scalarOfType? d.type = some s) (hyS : y ∉ S)
    (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hs1 : s = .i8 ∨ (o.objs.length * 8 ≤ m * 8 + off → slotAt? (m * 8 + off - o.objs.length * 8) .i8 o.scalars = none))
    (hr : readLcnfScalar? o (m * 8 + off) s = some v) (ih : SimIHP P progN jpsN S (ρ.bind d.fvarId v) h k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨srcId, sty, s', k', hty, hlk, hk, rfl⟩ := lower_let_sproj_inv hv hl
  rw [classify_of_scalarOfType hs] at hty
  cases hty
  refine .letOp (argVals := [.ptr a]) ?_ (readLcnfScalar_projScalar ha hs1 hr)
    (ih n _ _ _ _ hk (allocVar_wf hw _ _) (hP.alloc _ (by simp) hp) (hA.bindV hw _ _ _))
  simp [hA.lookup hyS hy hlk]

theorem simHP_unboxWide {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {y : FVarId} {a : Addr} {o : HeapObj}
    {s : ScalarTy} {v : Val} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .unbox y) (hs : scalarOfType? d.type = some s) (hbits : 32 < s.bits) (hyS : y ∉ S)
    (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hr : readScalar? o 0 s = some v) (ih : SimIHP P progN jpsN S (ρ.bind d.fvarId v) h k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨srcId, sty, s', k', hty, hlk, hk, rfl⟩ := lower_let_unbox_inv hv hl
  rw [classify_of_scalarOfType hs] at hty
  cases hty
  have hnb : ¬ s.bits ≤ 32 := by omega
  simp only [hnb, ↓reduceIte]
  refine .letOp (argVals := [.ptr a]) ?_ (readScalar_projScalar ha hr)
    (ih n _ _ _ _ hk (allocVar_wf hw _ _) (hP.alloc _ (by simp) hp) (hA.bindV hw _ _ _))
  simp [hA.lookup hyS hy hlk]

/-! ## Field writes through runtime shims -/

theorem simHP_setTag {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h h' : Heap} {y : FVarId} {cidx : Nat}
    {a : Addr} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} (hS : ShimAgree progN)
    (hyS : y ∉ S) (hy : ρ.lookup? y = some (.ptr a)) (ht : heapTagSet h a cidx = some h')
    (ih : SimIHP P progN jpsN S ρ h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.setTag y cidx k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨xId, xTy, k', hlx, hk, rfl⟩ := lower_setTag_inv hl
  refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ (hS.ext _ (by simp))
    (hS.setTag _ _ _ _ _ ht ⟨rfl, rfl⟩) ?_)
  · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_belowV hA hw hyS hy hlx]
  · rintro v hm ⟨rfl, rfl⟩
    exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw)) (hP.temp (hP.temp hp)) (hA.temp2V hw _ _)

theorem simHP_uset {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h h' : Heap} {y z : FVarId} {i j : Nat}
    {a : Addr} {o : HeapObj} {b : BitVec 64} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hS : ShimAgree progN) (hyS : y ∉ S) (hzS : z ∉ S) (hy : ρ.lookup? y = some (.ptr a))
    (hz : ρ.lookup? z = some (.word .usize b))
    (ha : h.lookup? a = some o) (hj : fieldSlot? o (i * 8) .usize = some j)
    (hs : heapScalarSet h a j .usize b = some h') (ih : SimIHP P progN jpsN S ρ h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.uset y i z k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨xId, xTy, yId, yTy, k', hlx, hly, hk, rfl⟩ := lower_uset_inv hl
  refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ (hS.ext _ (by simp))
    (hS.uset _ _ _ _ _ _ _ _ ha hj hs ⟨rfl, rfl⟩) ?_)
  · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_belowV hA hw hyS hy hlx,
      lookup_belowV hA hw hzS hz hly]
  · rintro v hm ⟨rfl, rfl⟩
    exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw)) (hP.temp (hP.temp hp)) (hA.temp2V hw _ _)

theorem simHP_sset {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h h' : Heap} {y z : FVarId} {i off : Nat}
    {ty : Lean.Expr} {s : ScalarTy} {a : Addr} {o : HeapObj} {b : BitVec 64}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hS : ShimAgree progN) (hst : scalarOfType? ty = some s) (hyS : y ∉ S) (hzS : z ∉ S)
    (hy : ρ.lookup? y = some (.ptr a))
    (hz : ρ.lookup? z = some (.word s b)) (ha : h.lookup? a = some o)
    (hs : writeLcnfScalar? h a (i * 8 + off) s b = some h')
    (ih : SimIHP P progN jpsN S ρ h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.sset y i off z ty k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨xId, xTy, yId, yTy, shim, sw, k', hlx, hly, hsh, hk, rfl⟩ := lower_sset_inv hl
  refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_
    (hS.ext _ (Or.inr (Or.inr (Or.inr ⟨ty, sw, hsh⟩))))
    (hS.sset _ _ _ _ _ _ _ _ _ _ _ _ hsh hst ha hs ⟨rfl, rfl⟩) ?_)
  · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_belowV hA hw hyS hy hlx,
      lookup_belowV hA hw hzS hz hly]
  · rintro v hm ⟨rfl, rfl⟩
    exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw)) (hP.temp (hP.temp hp)) (hA.temp2V hw _ _)

theorem simHP_oset {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h h' : Heap} {y : FVarId} {i : Nat}
    {arg : Lean.Compiler.LCNF.Arg .impure} {a : Addr} {v : Val} {k : Lean.Compiler.LCNF.Code .impure}
    {Q : Val → Heap → Prop} (hS : ShimAgree progN) (hyS : y ∉ S)
    (hargS : ∀ fv, arg = .fvar fv → fv ∉ S) (hy : ρ.lookup? y = some (.ptr a))
    (hv : argVal ρ arg = some v) (hs : heapObjSet h a i v = some h') (ih : SimIHP P progN jpsN S ρ h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.oset y i arg k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨xId, xTy, yIds, ctx1, wrap, k', hlx, hr, hk, rfl⟩ := lower_oset_inv hl
  have hext := hS.ext "lean_native_rt_ctor_set" (by simp)
  cases arg with
  | type _ _ => simp [argVal] at hv
  | fvar fv =>
    have hfS := hargS fv rfl
    simp only [resolveArgs, bind, Except.bind] at hr
    split at hr
    · rename_i vid fty hlf
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      simp only [argVal] at hv
      refine .letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ hext
        (hS.oset _ _ _ _ _ _ hs ⟨rfl, rfl⟩) ?_)
      · simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, lookup_belowV hA hw hyS hy hlx,
          lookup_belowV hA hw hfS hv hlf]
      · rintro w hm ⟨rfl, rfl⟩
        exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw)) (hP.temp (hP.temp hp)) (hA.temp2V hw _ _)
    · simp at hr
  | erased =>
    simp only [resolveArgs, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [argVal, Option.some.injEq] at hv
    subst hv
    have hw1 : CtxWF ctx.allocTemp.2 := allocTemp_wf hw
    have hA1 : VarAgreeEx ctx.allocTemp.2 S ρ (env.bind ctx.nextVar (.imm 0)) :=
      VarAgreeEx.of_vars rfl (hA.tempV hw (Nat.le_refl _) _)
    refine .letLit (.letLit (.callExtern (Qmid := fun v h'' => v = .unit ∧ h'' = h') ?_ hext
      (hS.oset _ _ _ _ _ _ hs ⟨rfl, rfl⟩) ?_))
    · have e1 := lookup_belowV hA1 hw1 hyS hy hlx (evalLit (.word .i32 (BitVec.ofNat 64 i)))
      simp only [IngestCtx.allocTemp, evalLit] at e1
      have e2 : ((env.bind ctx.nextVar (.imm 0)).bind (ctx.nextVar + 1)
          (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 i)))).lookup? ctx.nextVar = some (.imm 0) := by
        rw [venv_lookup_bind_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), venv_lookup_bind_self]
      simp [IngestCtx.allocTemp, evalLit, venv_lookup_bind_self, e1, e2]
    · rintro w hm ⟨rfl, rfl⟩
      exact ih n _ _ _ _ hk (allocTemp_wf (allocTemp_wf hw1)) (hP.temp (hP.temp (hP.temp hp)))
        (hA1.temp2V hw1 _ _)

/-! ## Constructor allocation (through `dropToks`) -/

theorem argVal_dropToks {S : List FVarId} {ρ : LEnv} :
    ∀ (a : Lean.Compiler.LCNF.Arg .impure), (∀ fv, a = .fvar fv → fv ∉ S) →
      argVal (dropToks S ρ) a = argVal ρ a
  | .fvar fv, h => by simp [argVal, lookup_dropToks (h fv rfl)]
  | .erased, _ => by simp [argVal]
  | .type _ _, _ => by simp [argVal]

theorem simHP_ctorAlloc {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h h' : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {c : Lean.Compiler.LCNF.CtorInfo}
    {args : Array (Lean.Compiler.LCNF.Arg .impure)} {vs : List Val} {v : Val}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .ctor c args) (hb : isBoolCtor c = false) (hz : ¬ (c.size = 0 ∧ c.usize = 0 ∧ c.ssize = 0))
    (hargS : ∀ fv, Lean.Compiler.LCNF.Arg.fvar fv ∈ args.toList → fv ∉ S)
    (hvs : argVals ρ args = some vs) (hlen : vs.length = c.size) (hss : c.ssize ≤ 1)
    (hal : heapAlloc h c.cidx vs (ctorScalarArea c) = some (v, h'))
    (ih : SimIHP P progN jpsN S (ρ.bind d.fvarId v) h' k Q)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (cd, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h cd Q := by
  simp only [isBoolCtor, Bool.or_eq_false_iff] at hb
  have hz' : (c.size == 0 && c.usize == 0 && c.ssize == 0) = false := by
    cases h1 : (c.size == 0) <;> cases h2 : (c.usize == 0) <;> cases h3 : (c.ssize == 0) <;> simp_all
  obtain ⟨ov, sv, ctx1, wrap, k', hc, hk, rfl⟩ := lower_let_ctor_alloc_inv hv hb.1 hb.2 hz' hl
  have hw1 : CtxWF ctx1 := (ctorFields_bump hc).wf hw
  have hvs' : argVals (dropToks S ρ) args = some vs := by
    rw [← hvs]; unfold argVals
    exact mapM_argVal_congr _ (fun a ha => argVal_dropToks a (fun fv e => hargS fv (e ▸ ha)))
  refine ctorFields_sim hc hw hA.toDrop hvs' hlen hss (fun env1 hA1 _ hm hsc => ?_)
  have hA1' : VarAgreeEx ctx1 S ρ env1 :=
    VarAgreeEx.of_lookup_eq hA1 (fun fv hS => (lookup_dropToks hS ρ).symm)
  exact .alloc hm hsc hal (ih n _ _ _ _ hk (allocVar_wf hw1 _ _)
    (hP.alloc _ (by simp) (hP.bump (ctorFields_bump hc) hp)) (hA1'.bindV hw1 _ _ _))

/-! ## `reset` / `dec t 1` (the consumer kept in the fragment; `reuse` is out by `noReuse`) -/

theorem simHP_resetDecExcl {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h hL h2 : Heap}
    {dR : Lean.Compiler.LCNF.LetDecl .impure} {nR : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {chk : Bool} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hvR : dR.value = .reset nR y) (hyS : y ∉ S) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hrc : o.rc = 1) (hrel : releaseFields h a nR = some hL)
    (hdec : heapRcDec hL (.ptr a) 1 = some h2)
    (ih : SimIHP P progN jpsN S (ρ.bind dR.fvarId (.ptr a)) h2 k Q)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let dR (.dec dR.fvarId 1 chk false none k)) = .ok (cd, ctx'))
    (hw : CtxWF ctx) (hp : P ctx) (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨srcId, sty, k1, hlk, hk1, rfl⟩ := lower_let_reset_inv hvR hl
  cases n with
  | zero => exact absurd hk1 (lower_zero _ _ _)
  | succ n =>
  obtain ⟨vid, ty, k', hlv, hk, rfl⟩ := lower_dec_inv hk1
  have hvid : vid = ctx.nextVar := by
    simp [IngestCtx.recordReset, IngestCtx.allocVar, IngestCtx.lookupVar?, fvarId_beq_self] at hlv
    exact hlv.1.symm
  subst hvid
  have hsrc : env.lookup? srcId = some (.ptr a) := hA.lookup hyS hy hlk
  have hwfa : valWellFormed h (.ptr a) = true := by simp [valWellFormed, Heap.isLive, ha]
  refine .letOp (argVals := [.ptr a]) (v := .ptr a) (by simp [hsrc]) (by simp [evalPrimOp, hwfa]) ?_
  refine .rcDec (venv_lookup_bind_self _ _ _) (reset_dec_lcnf ha hrc hrel hdec) ?_
  exact ih n _ _ _ _ hk (recordReset_wf (allocVar_wf hw _ _) _ _)
    (hP.reset _ _ (hP.alloc _ (by simp) hp))
    (VarAgreeEx.of_vars rfl (hA.bindV hw dR.fvarId .obj _))

theorem simHP_resetDecShared {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h h1 h2 : Heap}
    {dR : Lean.Compiler.LCNF.LetDecl .impure} {nR : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {chk : Bool} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hvR : dR.value = .reset nR y) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hd1 : heapRcDec h (.ptr a) 1 = some h1)
    (hd2 : heapRcDec h1 (.imm 0) 1 = some h2)
    (ih : SimIHP P progN jpsN (dR.fvarId :: S) (ρ.bind dR.fvarId (.imm 0)) h2 k Q)
    (hyS : y ∉ S)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let dR (.dec dR.fvarId 1 chk false none k)) = .ok (cd, ctx'))
    (hw : CtxWF ctx) (hp : P ctx) (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨srcId, sty, k1, hlk, hk1, rfl⟩ := lower_let_reset_inv hvR hl
  cases n with
  | zero => exact absurd hk1 (lower_zero _ _ _)
  | succ n =>
  obtain ⟨vid, ty, k', hlv, hk, rfl⟩ := lower_dec_inv hk1
  have hvid : vid = ctx.nextVar := by
    simp [IngestCtx.recordReset, IngestCtx.allocVar, IngestCtx.lookupVar?, fvarId_beq_self] at hlv
    exact hlv.1.symm
  subst hvid
  have hsrc : env.lookup? srcId = some (.ptr a) := hA.lookup hyS hy hlk
  have hwfa : valWellFormed h (.ptr a) = true := by simp [valWellFormed, Heap.isLive, ha]
  have h21 : h2 = h1 := by
    simp only [heapRcDec, heapRcDecAux, Option.some.injEq] at hd2; exact hd2.symm
  subst h21
  refine .letOp (argVals := [.ptr a]) (v := .ptr a) (by simp [hsrc]) (by simp [evalPrimOp, hwfa]) ?_
  refine .rcDec (venv_lookup_bind_self _ _ _) hd1 ?_
  exact ih n _ _ _ _ hk (recordReset_wf (allocVar_wf hw _ _) _ _)
    (hP.reset _ _ (hP.alloc _ (by simp) hp)) (hA.bindTok hw _ _ _ _)

end LeanNative.Proofs.Ingest
