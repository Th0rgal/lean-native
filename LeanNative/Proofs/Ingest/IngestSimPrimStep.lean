import LeanNative.Proofs.Ingest.IngestSimPrim

/-!
# Track C (stream C2): `resolveArgs` and the `fapPrim` / call-branch case lemmas

Same shape as `sim_sl`'s induction step: `lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')`,
`CtxWF ctx`, `VarAgree ctx ρ env`, and a continuation hypothesis `ih` for `k` (already specialised to the
side conditions of the fragment, so C4 passes `fun n ctx c ctx' env jpsN => ih n ctx c ctx' env jpsN hs.2`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Ingest.PrimAgree

/-! ## `resolveArgs` on all-`fvar` argument lists -/

/-- On an all-`fvar` argument list, `resolveArgs` allocates nothing and emits no prefix, and the resolved
    `LNIR0` ids read back, in `env`, exactly the LCNF values `args.mapM (argVal ρ)` (= `argVals ρ args`). -/
theorem resolveArgs_fvars_agree {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hA : VarAgree ctx ρ env) :
    ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (vs : List Val),
      args.mapM (argVal ρ) = some vs → (∀ a ∈ args, ∃ fv, a = .fvar fv) →
      ∀ ids ctx' wrap, resolveArgs ctx args = .ok (ids, ctx', wrap) →
        ctx' = ctx ∧ wrap = id ∧ ids.mapM env.lookup? = some vs
  | [], vs, hm, _, ids, ctx', wrap, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp only [resolveArgs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, by simp⟩
  | a :: rest, vs, hm, hf, ids, ctx', wrap, h => by
    obtain ⟨fv, rfl⟩ := hf a (List.mem_cons_self ..)
    simp only [List.mapM_cons, argVal] at hm
    cases hl : ρ.lookup? fv with
    | none => simp [hl] at hm
    | some v =>
      simp only [hl] at hm
      cases hr : rest.mapM (argVal ρ) with
      | none => simp [hr] at hm
      | some vs' =>
        simp only [hr] at hm
        have hm' : v :: vs' = vs := Option.some.inj hm
        subst hm'
        simp only [resolveArgs] at h
        split at h
        · rename_i vid ty hlk
          obtain ⟨⟨restIds, c1, w1⟩, hres, h⟩ := bind_ok.1 h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨rfl, rfl, hm'⟩ :=
            resolveArgs_fvars_agree hA rest vs' hr (fun b hb => hf b (List.mem_cons_of_mem _ hb))
              _ _ _ hres
          refine ⟨rfl, rfl, ?_⟩
          simp [List.mapM_cons, hA.lookup hl hlk, hm']
        · simp at h

/-- Members of a successful `mapM` have a result. -/
theorem mapM_mem_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ a ∈ l, ∃ b ∈ r, f a = some b
  | [], r, _, a, ha => by simp at ha
  | x :: l, r, h, a, ha => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some r' =>
        simp only [hx, hl] at h
        have h' : b :: r' = r := Option.some.inj h
        subst h'
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨b, List.mem_cons_self .., hx⟩
        · obtain ⟨b', hb', hf⟩ := mapM_mem_some hl a ha
          exact ⟨b', List.mem_cons_of_mem _ hb', hf⟩

/-- A defined scalar intrinsic has only `fvar` arguments: an `erased` argument is `.imm 0`, not a word. -/
theorem fapPrim_args_fvars {ρ : LEnv} {args : Array (Lean.Compiler.LCNF.Arg .impure)} {vs : List Val}
    {fn : Lean.Name} {v : Val} (hvs : argVals ρ args = some vs) (hf : lcnfScalarFap fn vs = some v) :
    ∀ a ∈ args.toList, ∃ fv, a = .fvar fv := by
  intro a ha
  obtain ⟨x, hx, hax⟩ := mapM_mem_some hvs a ha
  obtain ⟨s, b, rfl⟩ := lcnfScalarFap_words hf x hx
  cases a with
  | fvar fv => exact ⟨fv, rfl⟩
  | erased => simp [argVal] at hax
  | type e hp => cases hp

/-! ## `fapPrim` -/

theorem lnirType_beq_i1 (t : LNIRType) : (t == .scalar .i1) = true ↔ t = .scalar .i1 := by
  cases t with
  | scalar s => cases s <;> decide
  | obj => decide
  | unit => decide

theorem allocTemp_varAgree {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} (hA : VarAgree ctx ρ env)
    (hw : CtxWF ctx) (v : Val) : VarAgree ctx.allocTemp.2 ρ (env.bind ctx.nextVar v) := by
  intro fv v' hρ
  obtain ⟨vid, ty, hl, he⟩ := hA fv v' hρ
  refine ⟨vid, ty, by rw [lookupVar_allocTemp]; exact hl, ?_⟩
  have hlt : vid < ctx.nextVar := hw.1 _ (lookupVar_mem hl)
  rw [venv_lookup_bind_ne env v (Nat.ne_of_lt hlt)]
  exact he

/-- **`fapPrim`**: the LCNF rule `d.value = .fap fn args`, `argVals ρ args = some vs`,
    `lcnfScalarFap fn vs = some v` is simulated by ingest's image, in both its forms (`letOp` for value
    primitives; `letOp` into `i1` and `zext i1 i8` for comparisons). The primitive branch is the one taken
    because `lcnfScalarFap` is defined (`fap_prim_xor_call`). -/
theorem sim_fapPrim {progN : ProgEnv} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {fn : Lean.Name} {args : Array (Lean.Compiler.LCNF.Arg .impure)}
    {vs : List Val} {v : Val} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .fap fn args) (hvs : argVals ρ args = some vs) (hf : lcnfScalarFap fn vs = some v)
    (ih : ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv) (jpsN : JPEnv),
      lowerImpureCode n ctx k = .ok (c, ctx') → CtxWF ctx → VarAgree ctx (ρ.bind d.fvarId v) env →
      OmniEval progN env jpsN h c Q) :
    ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv) (jpsN : JPEnv),
      lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx') → CtxWF ctx → VarAgree ctx ρ env →
      OmniEval progN env jpsN h c Q := by
  intro n ctx c ctx' env jpsN hl hw hA
  have hne := fap_prim_xor_call hf
  cases hm : matchScalarPrimOp? fn with
  | none => exact absurd hm hne
  | some p =>
    obtain ⟨op, opTy⟩ := p
    have hfv := fapPrim_args_fvars hvs hf
    by_cases hb : (opTy == .scalar .i1) = true
    · obtain ⟨argIds, ctx1, wrap, k', hr, hk, rfl⟩ := lower_let_fap_prim_i1_inv (pf := rfl) hv hm hb hl
      obtain ⟨rfl, rfl, hmap⟩ := resolveArgs_fvars_agree hA args.toList vs hvs hfv _ _ _ hr
      have hty : opTy = .scalar .i1 := (lnirType_beq_i1 opTy).1 hb
      have hcmp := lcnfScalarFap_agree_cmp hm hty vs h
      rw [hf] at hcmp
      obtain ⟨cbit, hcb, hz⟩ := Option.bind_eq_some_iff.1 hcmp
      have hA1 := allocTemp_varAgree hA hw cbit
      have hw1 := allocTemp_wf hw
      refine .letOp (argVals := vs) hmap hcb (.letOp (argVals := [cbit]) ?_ hz ?_)
      · simp [venv_lookup_bind_self]
      · exact ih n _ _ _ _ jpsN hk (allocVar_wf hw1 _ _) (hA1.bind hw1 _ _ _)
    · have hb' : (opTy == .scalar .i1) = false := by simpa using hb
      obtain ⟨argIds, ctx1, wrap, k', hr, hk, rfl⟩ := lower_let_fap_prim_inv (pf := rfl) hv hm hb' hl
      obtain ⟨rfl, rfl, hmap⟩ := resolveArgs_fvars_agree hA args.toList vs hvs hfv _ _ _ hr
      have hty : opTy ≠ .scalar .i1 := fun he => hb ((lnirType_beq_i1 opTy).2 he)
      have hval := lcnfScalarFap_agree_val hm hty vs h
      rw [hf] at hval
      exact .letOp (argVals := vs) hmap hval (ih n _ _ _ _ jpsN hk (allocVar_wf hw _ _) (hA.bind hw _ _ _))

/-! ## The call branch: a non-intrinsic `fap` is never lowered as a primitive -/

/-- For `fapLocal`/`fapExt` (which assume `∀ ws, lcnfScalarFap fn ws = none`), ingest's `fap` lowering is one
    of its three call shapes (known non-constant callee, nullary constant wrapper, runtime shim or mangled
    local call), never the primitive `letOp`. -/
theorem lower_let_fap_nonprim_cases {n : Nat} {ctx ctx' : IngestCtx}
    {ld : Lean.Compiler.LCNF.LetDecl .impure} {k} {c : LNIR0.Code} {fn : Lean.Name}
    {args : Array (Lean.Compiler.LCNF.Arg .impure)} {pf}
    (hv : ld.value = .fap fn args pf) (hnp : ∀ ws, lcnfScalarFap fn ws = none)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    matchScalarPrimOp? fn = none ∧
    ((∃ info, ctx.lookupCallee? fn = some info ∧ (info.arity == 0 && !info.isExtern) = false ∧
        ∃ dstTy argIds ctx1 wrap k', classifyImpureType? ld.type = .ok dstTy ∧
          resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) ∧
          lowerImpureCode n (ctx1.allocVar ld.fvarId dstTy).2 k = .ok (k', ctx') ∧
          c = wrap (.call ctx1.nextVar dstTy
            (if info.isExtern && !info.directExtern then externShimSym info.sym else info.sym)
            (keepArgs info.keep argIds) k')) ∨
     (∃ info, ctx.lookupCallee? fn = some info ∧ (info.arity == 0 && !info.isExtern) = true ∧
        ∃ dstTy k', classifyImpureType? ld.type = .ok dstTy ∧
          lowerImpureCode n (ctx.allocVar ld.fvarId dstTy).2 k = .ok (k', ctx') ∧
          c = .call ctx.nextVar dstTy (constReadSym info.sym) [] k') ∨
     (ctx.lookupCallee? fn = none ∧
        ∃ rtArgIds k', resolveNonErasedFvars ctx args.toList = .ok rtArgIds ∧
          ((∃ shimSym shimRetTy, matchRuntimeShimFap? fn rtArgIds.length = some (shimSym, shimRetTy) ∧
              lowerImpureCode n (ctx.allocVar ld.fvarId shimRetTy).2 k = .ok (k', ctx') ∧
              c = .call ctx.nextVar shimRetTy shimSym rtArgIds k') ∨
           (∃ dstTy argIds ctx1 wrap, matchRuntimeShimFap? fn rtArgIds.length = none ∧
              classifyImpureType? ld.type = .ok dstTy ∧
              resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) ∧
              lowerImpureCode n (ctx1.allocVar ld.fvarId dstTy).2 k = .ok (k', ctx') ∧
              c = wrap (.call ctx1.nextVar dstTy (mangleDeclName ctx.pkgPfx fn)
                (stripWorldArgs ctx1 argIds) k'))))) := by
  have hm := matchScalarPrimOp?_none_of_nonprim hnp
  refine ⟨hm, ?_⟩
  cases hc : ctx.lookupCallee? fn with
  | some info =>
    by_cases hn : (info.arity == 0 && !info.isExtern) = true
    · exact Or.inr (Or.inl ⟨info, rfl, hn, lower_let_fap_const_inv hv hm hc hn h⟩)
    · have hn' : (info.arity == 0 && !info.isExtern) = false := by simpa using hn
      exact Or.inl ⟨info, rfl, hn', lower_let_fap_callee_inv hv hm hc hn' h⟩
  | none => exact Or.inr (Or.inr ⟨rfl, lower_let_fap_shim_inv hv hm hc h⟩)

/-! ## Witnesses -/

/-- Positive witness for the call branch: `Nat.add` is a call for both sides. -/
theorem nonprim_witness :
    (∀ ws, lcnfScalarFap ``Nat.add ws = none) ∧ matchScalarPrimOp? ``Nat.add = none :=
  ⟨fun ws => lcnfScalarFap_none_of_match_none rfl ws, rfl⟩

/-- Mutant: `UInt64.add` is not a call, so the `fapLocal`/`fapExt` side condition fails for it
    (and `matchScalarPrimOp?_none_of_nonprim` cannot apply). -/
theorem prim_not_nonprim : ¬ ∀ ws, lcnfScalarFap ``UInt64.add ws = none := by
  intro hall
  have := hall [.word .i64 1#64, .word .i64 2#64]
  revert this; decide

/-- Positive witness for `resolveArgs_fvars_agree`: a bound variable resolves to its `VarId` and value. -/
theorem resolveArgs_witness (x : FVarId) (ty : LNIRType) :
    resolveArgs ({ vars := [(x, 0, ty)], nextVar := 1 } : IngestCtx) [.fvar x]
      = .ok ([0], { vars := [(x, 0, ty)], nextVar := 1 }, id) := by
  simp [resolveArgs, IngestCtx.lookupVar?, fvarId_beq_self]
  rfl

end LeanNative.Proofs.Ingest
