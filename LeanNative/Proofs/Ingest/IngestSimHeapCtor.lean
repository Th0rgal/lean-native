import LeanNative.Proofs.Ingest.IngestSimHeap

/-!
# Track C (stream C3): constructor allocation case for `ingest_sound` (`IngestSimHeapCtor`)

* `simH_resolveArgs`: running the `resolveArgs` wrapper (one `.imm 0` literal per erased argument)
  yields an environment where the resolved ids hold exactly the semantics' `argVals`.
* `zeroScalars_sim`: the zero padding binds the scalar slots of `ctorScalarArea` (`ctorScalarArea_eq`).
* `ctorFields_sim`, `simH_ctorAlloc`.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs

/-- `env1` agrees with `env` below `n` (ingest temporaries are bound at or above `nextVar`). -/
def FrameBelow (n : Nat) (env env1 : VarEnv) : Prop := ∀ x : VarId, x < n → env1.lookup? x = env.lookup? x

theorem FrameBelow.agree {ctx : IngestCtx} {ρ : LEnv} {env env1 : VarEnv} (hA : VarAgree ctx ρ env) (hw : CtxWF ctx)
    (hF : FrameBelow ctx.nextVar env env1) : VarAgree ctx ρ env1 := by
  intro fv v hρ
  obtain ⟨vid, ty, hl, he⟩ := hA fv v hρ
  exact ⟨vid, ty, hl, by rw [hF vid (hw.1 _ (lookupVar_mem hl))]; exact he⟩

/-- Agreement depends only on the variable table, which a bump leaves unchanged. -/
theorem VarAgree.ofBump {ctx ctx' : IngestCtx} {ρ : LEnv} {env : VarEnv} (hb : BumpOf ctx ctx')
    (hA : VarAgree ctx ρ env) : VarAgree ctx' ρ env := by
  obtain ⟨e, -⟩ := hb
  rw [e]; exact hA

theorem simH_resolveArgs {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h : Heap} {K : LNIR0.Code}
    {Q : Val → Heap → Prop} :
    ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (ctx : IngestCtx) (ids : List VarId) (ctx1 : IngestCtx)
      (wrap : LNIR0.Code → LNIR0.Code) (env : VarEnv) (vs : List Val),
    resolveArgs ctx args = .ok (ids, ctx1, wrap) → CtxWF ctx → VarAgree ctx ρ env →
    args.mapM (argVal ρ) = some vs →
    (∀ env1, FrameBelow ctx.nextVar env env1 → ids.mapM env1.lookup? = some vs →
      (∀ x ∈ ids, x < ctx1.nextVar) → OmniEval progN env1 jpsN h K Q) →
    OmniEval progN env jpsN h (wrap K) Q
  | [], ctx, ids, ctx1, wrap, env, vs, hr, _, _, hvs, hK => by
    simp only [resolveArgs, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
    subst hvs
    exact hK env (fun _ _ => rfl) rfl (by simp)
  | a :: rest, ctx, ids, ctx1, wrap, env, vs, hr, hw, hA, hvs, hK => by
    cases a with
    | type e hp => cases hp
    | fvar fv =>
      simp only [resolveArgs] at hr
      split at hr
      · rename_i vid fty hlf
        obtain ⟨⟨r1, c1, w1⟩, hr1, hr⟩ := bind_ok.1 hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        simp only [List.mapM_cons, argVal, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hvs
        obtain ⟨v, hv, vs', hvs', rfl⟩ := hvs
        have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hlf)
        refine simH_resolveArgs rest ctx r1 c1 w1 env vs' hr1 hw hA hvs'
          (fun env1 hF hm hb => hK env1 hF ?_ ?_)
        · simp [List.mapM_cons, hF vid hlt, hA.lookup hv hlf, hm]
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Nat.lt_of_lt_of_le hlt (resolveArgs_bump rest ctx hr1).2
          · exact hb x hx
      · simp at hr
    | erased =>
      simp only [resolveArgs] at hr
      obtain ⟨⟨r1, c1, w1⟩, hr1, hr⟩ := bind_ok.1 hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      simp only [List.mapM_cons, argVal, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hvs
      obtain ⟨vs', hvs', rfl⟩ := hvs
      refine .letLit ?_
      refine simH_resolveArgs rest ctx.allocTemp.2 r1 c1 w1 _ vs' hr1 (allocTemp_wf hw)
        (hA.temp hw (Nat.le_refl _) _) hvs' (fun env1 hF hm hb => hK env1 ?_ ?_ ?_)
      · intro x hx
        rw [hF x (Nat.lt_succ_of_lt hx)]
        exact venv_lookup_bind_ne _ _ (Nat.ne_of_lt hx)
      · have h0 : env1.lookup? ctx.nextVar = some (.imm 0) := by
          rw [hF ctx.nextVar (Nat.lt_succ_self _)]; exact venv_lookup_bind_self _ _ _
        simp [List.mapM_cons, IngestCtx.allocTemp, h0, hm]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (resolveArgs_bump rest _ hr1).2
        · exact hb x hx

theorem clamp_zero (s : ScalarTy) : s.clamp 0#64 = 0#64 := by
  simp [ScalarTy.clamp]

/-- The scalar-slot reader of `OmniEval.alloc`/`reuse`. -/
def scalarRead (env : VarEnv) : VarId × ScalarTy → Option (ScalarTy × BitVec 64) := fun (x, s) => do
  match ← env.lookup? x with
  | .word s' bv => if s == s' then some (s, s.clamp bv) else none
  | _ => none

theorem zeroScalars_sim {progN : ProgEnv} {jpsN : JPEnv} {h : Heap} {K : LNIR0.Code}
    {Q : Val → Heap → Prop} :
    ∀ (tys : List ScalarTy) (ctx : IngestCtx) (env : VarEnv),
    (∀ env1, FrameBelow ctx.nextVar env env1 →
      (zeroScalars tys ctx).1.mapM (scalarRead env1) = some (tys.map (·, 0#64)) →
      OmniEval progN env1 jpsN h K Q) →
    OmniEval progN env jpsN h ((zeroScalars tys ctx).2.2 K) Q
  | [], ctx, env, hK => hK env (fun _ _ => rfl) rfl
  | s :: rest, ctx, env, hK => by
    simp only [zeroScalars]
    refine .letLit ?_
    refine zeroScalars_sim rest ctx.allocTemp.2 _ (fun env1 hF hm => hK env1 ?_ ?_)
    · intro x hx
      rw [hF x (Nat.lt_succ_of_lt hx)]
      exact venv_lookup_bind_ne _ _ (Nat.ne_of_lt hx)
    · have h0 : env1.lookup? ctx.nextVar = some (.word s (s.clamp 0#64)) := by
        rw [hF ctx.nextVar (Nat.lt_succ_self _)]; exact venv_lookup_bind_self _ _ _
      have hs : (s == s) = true := by cases s <;> rfl
      simp only [IngestCtx.allocTemp] at hm
      simp [zeroScalars, IngestCtx.allocTemp, List.mapM_cons, scalarRead, h0, hm, hs, clamp_zero]

theorem FrameBelow.trans {n m : Nat} {e1 e2 e3 : VarEnv} (h12 : FrameBelow n e1 e2) (h23 : FrameBelow m e2 e3)
    (hnm : n ≤ m) : FrameBelow n e1 e3 := fun x hx => by
  rw [h23 x (Nat.lt_of_lt_of_le hx hnm), h12 x hx]

theorem mapM_frame {n : Nat} {e e' : VarEnv} (hF : FrameBelow n e e') :
    ∀ (ids : List VarId), (∀ x ∈ ids, x < n) → ids.mapM e'.lookup? = ids.mapM e.lookup?
  | [], _ => rfl
  | x :: xs, hb => by
    simp only [List.mapM_cons, hF x (hb x (List.mem_cons_self ..)),
      mapM_frame hF xs (fun y hy => hb y (List.mem_cons_of_mem _ hy))]

theorem mapM_length_of_some {α β : Type} {f : α → Option β} :
    ∀ (l : List α) {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, bs, hbs, rfl⟩ := h
    simp [mapM_length_of_some l hbs]

theorem simH_resolveArgs_length : ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (ctx : IngestCtx)
    {ids : List VarId} {ctx' : IngestCtx} {w : LNIR0.Code → LNIR0.Code},
    resolveArgs ctx args = .ok (ids, ctx', w) → ids.length = args.length
  | [], ctx, ids, ctx', w, h => by
    simp only [resolveArgs, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | a :: rest, ctx, ids, ctx', w, h => by
    cases a with
    | fvar fv =>
      simp only [resolveArgs] at h
      split at h
      · obtain ⟨⟨r1, c1, w1⟩, hr, h⟩ := bind_ok.1 h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]; simp [simH_resolveArgs_length rest ctx hr]
      · simp at h
    | erased =>
      simp only [resolveArgs] at h
      obtain ⟨⟨r1, c1, w1⟩, hr, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; simp [simH_resolveArgs_length rest _ hr]
    | type e hp => cases hp

/-- Ingest's constructor fields for an all-object argument list (`argVals ρ args = vs`, `|vs| = c.size`):
    the object ids hold `vs` and the scalar ids hold `ctorScalarArea c` (zero padding). -/
theorem ctorFields_sim {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h : Heap} {K : LNIR0.Code}
    {Q : Val → Heap → Prop} {c : Lean.Compiler.LCNF.CtorInfo} {args : List (Lean.Compiler.LCNF.Arg .impure)}
    {ov : List VarId} {sv : List (VarId × ScalarTy)} {ctx ctx2 : IngestCtx} {wrap : LNIR0.Code → LNIR0.Code}
    {env : VarEnv} {vs : List Val}
    (hc : ctorFields ctx c args = .ok (ov, sv, ctx2, wrap)) (hw : CtxWF ctx) (hA : VarAgree ctx ρ env)
    (hvs : args.mapM (argVal ρ) = some vs) (hlen : vs.length = c.size)
    (hK : ∀ env1, VarAgree ctx2 ρ env1 → FrameBelow ctx.nextVar env env1 → ov.mapM env1.lookup? = some vs →
      sv.mapM (scalarRead env1) = some (ctorScalarArea c) → (∀ x ∈ ov, x < ctx2.nextVar) →
      OmniEval progN env1 jpsN h K Q) :
    OmniEval progN env jpsN h (wrap K) Q := by
  have hb2 := ctorFields_bump hc
  obtain ⟨sv0, ctx1, w0, hs, rfl, rfl, rfl⟩ := ctorFields_inv hc
  simp only [splitCtorArgs] at hs
  obtain ⟨⟨ids, c1, w1⟩, hr, hs⟩ := bind_ok.1 hs
  obtain ⟨svs, hsv, hs⟩ := bind_ok.1 hs
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  have hidl : ids.length = c.size := by
    rw [← hlen, mapM_length_of_some args hvs]
    exact simH_resolveArgs_length args ctx hr
  have hdrop : ids.drop c.size = [] := List.drop_eq_nil_of_le (by omega)
  rw [hdrop] at hsv
  simp only [List.mapM_nil] at hsv
  cases hsv
  have htake : ids.take c.size = ids := List.take_of_length_le (by omega)
  simp only [List.foldl_nil, List.nil_append, htake] at hK hb2 ⊢
  refine simH_resolveArgs args ctx ids c1 w1 env vs hr hw hA hvs (fun env1 hF hm hb => ?_)
  refine zeroScalars_sim _ c1 env1 (fun env2 hF2 hm2 => hK env2 ?_ (hF.trans hF2 (resolveArgs_bump args ctx hr).2) ?_ ?_ ?_)
  · exact VarAgree.ofBump hb2 ((hF.trans hF2 (resolveArgs_bump args ctx hr).2).agree hA hw)
  · rw [mapM_frame hF2 ids hb]; exact hm
  · rw [hm2, ctorScalarArea_eq]
  · exact fun x hx => Nat.lt_of_lt_of_le (hb x hx) (zeroScalars_bump _ c1).2

theorem simH_ctorAlloc {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h h' : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {c : Lean.Compiler.LCNF.CtorInfo}
    {args : Array (Lean.Compiler.LCNF.Arg .impure)} {vs : List Val} {v : Val}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .ctor c args) (hb : isBoolCtor c = false) (hz : ¬ (c.size = 0 ∧ c.usize = 0 ∧ c.ssize = 0))
    (hvs : argVals ρ args = some vs) (hlen : vs.length = c.size)
    (hal : heapAlloc h c.cidx vs (ctorScalarArea c) = some (v, h'))
    {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] (ρ.bind d.fvarId v) h' k Q)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (cd, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h cd Q := by
  simp only [isBoolCtor, Bool.or_eq_false_iff] at hb
  have hz' : (c.size == 0 && c.usize == 0 && c.ssize == 0) = false := by
    cases h1 : (c.size == 0) <;> cases h2 : (c.usize == 0) <;> cases h3 : (c.ssize == 0) <;> simp_all
  obtain ⟨ov, sv, ctx1, wrap, k', hc, hk, rfl⟩ := lower_let_ctor_alloc_inv hv hb.1 hb.2 hz' hl
  have hw1 : CtxWF ctx1 := (ctorFields_bump hc).wf hw
  refine ctorFields_sim hc hw hA hvs hlen (fun env1 hA1 _ hm hsc _ => ?_)
  exact .alloc hm hsc hal (ih n _ _ _ _ hk (allocVar_wf hw1 _ _)
    (hPc.2.2.2 _ _ _ (by simp) (hPc.2.1 _ _ (ctorFields_bump hc) hP)) (varAgreeEx_nil.2 (hA1.bind hw1 _ _ _)))

end LeanNative.Proofs.Ingest
