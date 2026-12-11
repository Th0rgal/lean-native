import LeanNative.IR.LCNFIngest

/-!
# Track C (stream C4): unfolding `lowerImpureCode`

Per-construct inversion lemmas for the LCNF → `LNIR0` ingest (`lowerImpureCode`, `lowerImpureDecl`): for
each `.ok` result, the `LNIR0` code produced and the resulting `IngestCtx`. These are the shapes an
induction on an `LCNFEval` derivation consumes.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest

theorem fvarId_beq_iff {a b : FVarId} : (a == b) = true ↔ a = b := by
  cases a; cases b
  rw [Lean.FVarId.mk.injEq, ← Lean.Name.beq_iff_eq]
  rfl

theorem fvarId_beq_self (a : FVarId) : (a == a) = true := fvarId_beq_iff.2 rfl

theorem lower_zero (ctx : IngestCtx) (c : Lean.Compiler.LCNF.Code .impure) (r) :
    lowerImpureCode 0 ctx c ≠ .ok r := by
  simp [lowerImpureCode]

theorem lower_return_inv {n : Nat} {ctx ctx' : IngestCtx} {fv : FVarId} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.return fv) = .ok (c, ctx')) :
    ∃ vid ty, ctx.lookupVar? fv = some (vid, ty) ∧ c = .ret vid ∧ ctx' = ctx := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i vid ty hl; simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨vid, ty, hl, h.1.symm, h.2.symm⟩
  · simp at h

theorem lower_inc_inv {n : Nat} {ctx ctx' : IngestCtx} {fv : FVarId} {m : Nat} {ch pe} {k} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.inc fv m ch pe k) = .ok (c, ctx')) :
    ∃ vid ty k', ctx.lookupVar? fv = some (vid, ty) ∧ lowerImpureCode n ctx k = .ok (k', ctx') ∧
      c = .rcInc vid m k' := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i vid ty hl
    cases hk : lowerImpureCode n ctx k with
    | error e => simp [hk, bind, Except.bind] at h
    | ok r =>
      obtain ⟨k', c2⟩ := r
      simp [hk, bind, Except.bind] at h
      exact ⟨vid, ty, k', hl, by rw [h.2], h.1.symm⟩
  · simp at h

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β} :
    (x >>= f) = .ok r ↔ ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp [bind, Except.bind]

theorem lower_dec_inv {n : Nat} {ctx ctx' : IngestCtx} {fv : FVarId} {m : Nat} {ch pe ps} {k} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.dec fv m ch pe ps k) = .ok (c, ctx')) :
    ∃ vid ty k', ctx.lookupVar? fv = some (vid, ty) ∧ lowerImpureCode n ctx k = .ok (k', ctx') ∧
      c = .rcDec vid m k' := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i vid ty hl
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨vid, ty, k', hl, by rw [hk, h.2], h.1.symm⟩
  · simp at h

theorem lower_del_inv {n : Nat} {ctx ctx' : IngestCtx} {fv : FVarId} {k} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.del fv k) = .ok (c, ctx')) :
    ∃ vid ty k', ctx.lookupVar? fv = some (vid, ty) ∧ lowerImpureCode n ctx k = .ok (k', ctx') ∧
      c = .rcDec vid 1 k' := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i vid ty hl
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨vid, ty, k', hl, by rw [hk, h.2], h.1.symm⟩
  · simp at h

theorem lower_unreach_inv {n : Nat} {ctx ctx' : IngestCtx} {t} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.unreach t) = .ok (c, ctx')) : c = .unreachable ∧ ctx' = ctx := by
  simp only [lowerImpureCode, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The common head of every `.let`: the destination type is classified first. -/
theorem lower_let_head {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ dstTy, classifyImpureType? ld.type = .ok dstTy := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, -⟩ := bind_ok.1 h
  exact ⟨dstTy, hty⟩

theorem lower_let_oproj_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {idx : Nat} {srcFv : FVarId} {ch}
    (hv : ld.value = .oproj idx srcFv ch) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ srcId sty k', ctx.lookupVar? srcFv = some (srcId, sty) ∧
      lowerImpureCode n (ctx.allocVar ld.fvarId .obj).2 k = .ok (k', ctx') ∧
      c = .letOp ctx.nextVar .obj (.projObj idx) [srcId] k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i srcId sty hl
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨srcId, sty, k', hl, by rw [hk, h.2], h.1.symm⟩
  · simp at h

theorem lower_let_erased_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} (hv : ld.value = .erased) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ k', lowerImpureCode n (ctx.allocVar ld.fvarId .obj).2 k = .ok (k', ctx') ∧
      c = .letLit ctx.nextVar .obj (.imm 0) k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨k', by rw [hk, h.2], h.1.symm⟩

theorem lower_let_isShared_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {srcFv : FVarId} {ch}
    (hv : ld.value = .isShared srcFv ch) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ srcId sty k', ctx.lookupVar? srcFv = some (srcId, sty) ∧
      lowerImpureCode n (ctx.allocVar ld.fvarId (.scalar .i8)).2 k = .ok (k', ctx') ∧
      c = .letOp ctx.nextVar (.scalar .i8) .isShared [srcId] k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i srcId sty hl
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨srcId, sty, k', hl, by rw [hk, h.2], h.1.symm⟩
  · simp at h

theorem lower_let_reset_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {sz : Nat} {srcFv : FVarId} {ch}
    (hv : ld.value = .reset sz srcFv ch) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ srcId sty rel c1 k', ctx.lookupVar? srcFv = some (srcId, sty) ∧
      releaseFieldsCode srcId (List.range sz) ctx = (rel, c1) ∧
      lowerImpureCode n (c1.allocTemp.2.allocJpTemp.2.allocVar ld.fvarId .obj).2 k = .ok (k', ctx') ∧
      c = .jp c1.nextJp [{ id := c1.nextVar + 1, ty := .obj }] k'
        (.guard (.isUniqueObj srcId) (rel (.jmp c1.nextJp [srcId]))
          (.rcDec srcId 1 (.letLit c1.nextVar .obj (.imm 0) (.jmp c1.nextJp [c1.nextVar])))) := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i srcId sty hl
    generalize hr : releaseFieldsCode srcId (List.range sz) ctx = r at h
    obtain ⟨rel, c1⟩ := r
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨srcId, sty, rel, c1, k', hl, hr, by rw [hk, h.2], h.1.symm⟩
  · simp at h

theorem lower_let_uproj_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {idx : Nat} {srcFv : FVarId} {ch}
    (hv : ld.value = .uproj idx srcFv ch) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ srcId sty k', ctx.lookupVar? srcFv = some (srcId, sty) ∧
      lowerImpureCode n (ctx.allocVar ld.fvarId (.scalar .usize)).2 k = .ok (k', ctx') ∧
      c = .letOp ctx.nextVar (.scalar .usize) (.projScalar (idx * 8) .usize) [srcId] k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i srcId sty hl
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨srcId, sty, k', hl, by rw [hk, h.2], h.1.symm⟩
  · simp at h

theorem lower_let_sproj_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {m off : Nat} {srcFv : FVarId} {ch}
    (hv : ld.value = .sproj m off srcFv ch) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ srcId sty s k', classifyImpureType? ld.type = .ok (.scalar s) ∧ ctx.lookupVar? srcFv = some (srcId, sty) ∧
      lowerImpureCode n (ctx.allocVar ld.fvarId (.scalar s)).2 k = .ok (k', ctx') ∧
      c = .letOp ctx.nextVar (.scalar s) (.projScalar (m * 8 + off) s) [srcId] k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i srcId sty hl
    cases dstTy with
    | scalar s' =>
      simp only [bind, Except.bind] at h
      cases hk : lowerImpureCode n (ctx.allocVar ld.fvarId (.scalar s')).2 k with
      | error e => simp [hk] at h
      | ok r =>
        obtain ⟨k', c2⟩ := r
        simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨srcId, sty, s', k', hty, hl, by rw [hk, h.2], h.1.symm⟩
    | _ => simp [bind, Except.bind] at h
  · simp at h

theorem lower_let_unbox_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {srcFv : FVarId} {ch}
    (hv : ld.value = .unbox srcFv ch) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ srcId sty s k', classifyImpureType? ld.type = .ok (.scalar s) ∧ ctx.lookupVar? srcFv = some (srcId, sty) ∧
      lowerImpureCode n (ctx.allocVar ld.fvarId (.scalar s)).2 k = .ok (k', ctx') ∧
      c = (if s.bits ≤ 32 then .letOp ctx.nextVar (.scalar s) (.unbox s) [srcId] k'
           else .letOp ctx.nextVar (.scalar s) (.projScalar 0 s) [srcId] k') := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i srcId sty hl
    cases dstTy with
    | scalar s' =>
      simp only [bind, Except.bind] at h
      cases hk : lowerImpureCode n (ctx.allocVar ld.fvarId (.scalar s')).2 k with
      | error e => simp [hk] at h
      | ok r =>
        obtain ⟨k', c2⟩ := r
        simp only [hk] at h
        refine ⟨srcId, sty, s', k', hty, hl, ?_⟩
        split at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;> rename_i hb <;>
          exact ⟨by rw [hk, h.2], by rw [← h.1]; simp [hb, IngestCtx.allocVar]⟩
    | _ => simp [bind, Except.bind] at h
  · simp at h

/-! ## `IngestCtx` invariants -/

/-- The variable and join-point tables are fresh below the counters and their ids are distinct. -/
def CtxWF (ctx : IngestCtx) : Prop :=
  (∀ e ∈ ctx.vars, e.2.1 < ctx.nextVar) ∧ (ctx.vars.map (·.2.1)).Nodup ∧
  (∀ e ∈ ctx.jps, e.2 < ctx.nextJp) ∧ (ctx.jps.map (·.2)).Nodup

theorem allocVar_wf {ctx : IngestCtx} (h : CtxWF ctx) (fv : FVarId) (ty : LNIRType) :
    CtxWF (ctx.allocVar fv ty).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, h3, h4⟩
  · intro e he
    simp only [IngestCtx.allocVar, List.mem_cons] at he ⊢
    rcases he with rfl | he
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h1 e he)
  · simp only [IngestCtx.allocVar, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, h2⟩
    rintro ⟨e, he, hq⟩
    exact absurd hq (Nat.ne_of_lt (h1 e he))

theorem allocTemp_wf {ctx : IngestCtx} (h : CtxWF ctx) : CtxWF ctx.allocTemp.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun e he => Nat.lt_succ_of_lt (h1 e he), h2, h3, h4⟩

theorem allocJp_wf {ctx : IngestCtx} (h : CtxWF ctx) (fv : FVarId) : CtxWF (ctx.allocJp fv).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · intro e he
    simp only [IngestCtx.allocJp, List.mem_cons] at he ⊢
    rcases he with rfl | he
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h3 e he)
  · simp only [IngestCtx.allocJp, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, h4⟩
    rintro ⟨e, he, hq⟩
    exact absurd hq (Nat.ne_of_lt (h3 e he))

theorem recordReset_wf {ctx : IngestCtx} (h : CtxWF ctx) (fv : FVarId) (v : VarId) :
    CtxWF (ctx.recordReset fv v) := h

/-- Raising the counters keeps the tables fresh (the `jp`/`cases` context resets). -/
theorem bump_wf {ctx : IngestCtx} (h : CtxWF ctx) {nv nj : Nat} (hv : ctx.nextVar ≤ nv) (hj : ctx.nextJp ≤ nj) :
    CtxWF { ctx with nextVar := nv, nextJp := nj } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun e he => Nat.lt_of_lt_of_le (h1 e he) hv, h2, fun e he => Nat.lt_of_lt_of_le (h3 e he) hj, h4⟩

theorem empty_wf (pfx : String) (cs : List (Lean.Name × CalleeInfo)) :
    CtxWF ({ pkgPfx := pfx, callees := cs } : IngestCtx) := by
  simp [CtxWF]

/-- The freshly allocated variable is what `lookupVar?` now returns for its `FVarId`. -/
theorem lookupVar_allocVar_self (ctx : IngestCtx) (fv : FVarId) (ty : LNIRType) :
    (ctx.allocVar fv ty).2.lookupVar? fv = some (ctx.nextVar, ty) := by
  simp [IngestCtx.allocVar, IngestCtx.lookupVar?, fvarId_beq_self]

theorem lookupVar_allocVar_ne (ctx : IngestCtx) {fv fv' : FVarId} (ty : LNIRType) (hne : fv' ≠ fv) :
    (ctx.allocVar fv ty).2.lookupVar? fv' = ctx.lookupVar? fv' := by
  have : (fv == fv') = false := Bool.eq_false_iff.2 (fun h => hne (fvarId_beq_iff.1 h).symm)
  simp [IngestCtx.allocVar, IngestCtx.lookupVar?, this]

theorem lookupVar_allocTemp (ctx : IngestCtx) (fv : FVarId) :
    ctx.allocTemp.2.lookupVar? fv = ctx.lookupVar? fv := rfl

/-- `lookupVar?` returns a table entry. -/
theorem lookupVar_mem {ctx : IngestCtx} {fv : FVarId} {vid : VarId} {ty : LNIRType}
    (h : ctx.lookupVar? fv = some (vid, ty)) : (fv, vid, ty) ∈ ctx.vars := by
  unfold IngestCtx.lookupVar? at h
  split at h
  · rename_i k v t hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hk : k = fv := fvarId_beq_iff.1 (by simpa using List.find?_some hf)
    subst hk; exact List.mem_of_find?_eq_some hf
  · simp at h

/-! ## `ctorFields` padding -/

/-- The padding fields have exactly the requested types, and only `nextVar` advances (by one per slot). -/
theorem zeroScalars_shape : ∀ (tys : List ScalarTy) (ctx : IngestCtx),
    (zeroScalars tys ctx).1.map (·.2) = tys ∧
    (zeroScalars tys ctx).2.1 = { ctx with nextVar := ctx.nextVar + tys.length }
  | [], ctx => by simp [zeroScalars]
  | s :: rest, ctx => by
    obtain ⟨h1, h3⟩ := zeroScalars_shape rest ctx.allocTemp.2
    rcases hz : zeroScalars rest ctx.allocTemp.2 with ⟨vs, c2, w⟩
    rw [hz] at h1 h3
    simp only at h1 h3
    simp only [zeroScalars]
    rw [hz]
    simp only [List.map_cons, h1, h3, IngestCtx.allocTemp, List.length_cons, true_and]
    rw [Nat.add_assoc, Nat.add_comm 1 rest.length]

theorem ctorFields_inv {ctx ctx' : IngestCtx} {cinfo : Lean.Compiler.LCNF.CtorInfo}
    {args : List (Lean.Compiler.LCNF.Arg .impure)} {ov : List VarId} {sv : List (VarId × ScalarTy)}
    {wrap : LNIR0.Code → LNIR0.Code} (h : ctorFields ctx cinfo args = .ok (ov, sv, ctx', wrap)) :
    ∃ sv0 ctx1 w0, splitCtorArgs ctx cinfo args = .ok (ov, sv0, ctx1, w0) ∧
      sv = sv0 ++ (zeroScalars (ctorPaddingTys cinfo (sv0.foldl (fun acc p => acc + p.2.byteSize) 0)) ctx1).1 ∧
      ctx' = (zeroScalars (ctorPaddingTys cinfo (sv0.foldl (fun acc p => acc + p.2.byteSize) 0)) ctx1).2.1 ∧
      wrap = fun k => w0 ((zeroScalars (ctorPaddingTys cinfo (sv0.foldl (fun acc p => acc + p.2.byteSize) 0)) ctx1).2.2 k) := by
  unfold ctorFields at h
  obtain ⟨⟨ov0, sv0, ctx1, w0⟩, hs, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨sv0, ctx1, w0, hs, rfl, rfl, rfl⟩

/-! ## Control flow: `jp`, `jmp`, `cases` -/

theorem lower_jp_inv {n : Nat} {ctx ctx' : IngestCtx} {jpFv : FVarId} {bn} {params} {ty}
    {body k : Lean.Compiler.LCNF.Code .impure} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.jp (.mk jpFv bn params ty body) k) = .ok (c, ctx')) :
    ∃ lnParams ctxBody wrapBody lnBody ctx2 lnK,
      bindParams (ctx.allocJp jpFv).2 params.toList = .ok (lnParams, ctxBody, wrapBody) ∧
      lowerImpureCode n ctxBody body = .ok (lnBody, ctx2) ∧
      lowerImpureCode n { (ctx.allocJp jpFv).2 with nextVar := ctx2.nextVar, nextJp := ctx2.nextJp } k
        = .ok (lnK, ctx') ∧
      c = .jp ctx.nextJp lnParams (wrapBody lnBody) lnK := by
  simp only [lowerImpureCode] at h
  obtain ⟨⟨lnParams, ctxBody, wrapBody⟩, hb, h⟩ := bind_ok.1 h
  obtain ⟨⟨lnBody, ctx2⟩, hbody, h⟩ := bind_ok.1 h
  obtain ⟨⟨lnK, ctx3⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨lnParams, ctxBody, wrapBody, lnBody, ctx2, lnK, hb, hbody, by rw [hk, h.2], ?_⟩
  rw [← h.1]; rfl

theorem lower_jmp_inv {n : Nat} {ctx ctx' : IngestCtx} {jpFv : FVarId} {args} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.jmp jpFv args) = .ok (c, ctx')) :
    ∃ jpId argIds wrap, ctx.lookupJp? jpFv = some jpId ∧
      resolveArgs ctx args.toList = .ok (argIds, ctx', wrap) ∧
      c = wrap (.jmp jpId (stripWorldArgs ctx' argIds)) := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i jpId hl
    obtain ⟨⟨argIds, c2, wrap⟩, hr, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    exact ⟨jpId, argIds, wrap, hl, hr, h1.symm⟩
  · simp at h

theorem lower_cases_inv {n : Nat} {ctx ctx' : IngestCtx} {tn : Lean.Name} {rt : Lean.Expr} {scrutFv : FVarId}
    {alts} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.cases (.mk tn rt scrutFv alts)) = .ok (c, ctx')) :
    ∃ scrutId scrutTy lnAlts lnDef, ctx.lookupVar? scrutFv = some (scrutId, scrutTy) ∧
      lowerImpureCode.lowerAlts n scrutTy alts.toList ctx [] none = .ok (lnAlts, lnDef, ctx') ∧
      c = .cases scrutId lnAlts lnDef := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i scrutId scrutTy hl
    obtain ⟨⟨lnAlts, lnDef, c2⟩, hr, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    exact ⟨scrutId, scrutTy, lnAlts, lnDef, hl, hr, h1.symm⟩
  · simp at h

theorem lowerAlts_nil {n : Nat} {sty : LNIRType} {c : IngestCtx} {acc} {d} {r}
    (h : lowerImpureCode.lowerAlts n sty [] c acc d = .ok r) : r = (acc, d, c) := by
  simp only [lowerImpureCode.lowerAlts, Except.ok.injEq] at h
  exact h.symm

/-- The `LNIR0` alternative `lowerAlts` emits for a constructor alternative (scalar scrutinees match on a
    word literal). -/
def altFor (sty : LNIRType) (cidx : Nat) (b' : LNIR0.Code) : LNIR0.Alt LNIR0.Code :=
  match sty with
  | .scalar sTy => .litAlt (.word sTy (BitVec.ofNat 64 cidx)) b'
  | _ => .ctorAlt cidx [] [] b'

theorem lowerAlts_ctor_inv {n : Nat} {sty : LNIRType} {cinfo} {body : Lean.Compiler.LCNF.Code .impure} {pf}
    {rest} {c : IngestCtx} {acc} {d} {r}
    (h : lowerImpureCode.lowerAlts n sty (.ctorAlt cinfo body pf :: rest) c acc d = .ok r) :
    ∃ b' cAfter, lowerImpureCode n c body = .ok (b', cAfter) ∧
      lowerImpureCode.lowerAlts n sty rest { c with nextVar := cAfter.nextVar, nextJp := cAfter.nextJp }
        (acc ++ [altFor sty cinfo.cidx b']) d = .ok r := by
  simp only [lowerImpureCode.lowerAlts] at h
  obtain ⟨⟨b', cAfter⟩, hb, h⟩ := bind_ok.1 h
  exact ⟨b', cAfter, hb, by cases sty <;> exact h⟩

theorem lowerAlts_default_inv {n : Nat} {sty : LNIRType} {body : Lean.Compiler.LCNF.Code .impure}
    {rest} {c : IngestCtx} {acc} {d} {r}
    (h : lowerImpureCode.lowerAlts n sty (.default body :: rest) c acc d = .ok r) :
    ∃ b' cAfter, lowerImpureCode n c body = .ok (b', cAfter) ∧
      lowerImpureCode.lowerAlts n sty rest { c with nextVar := cAfter.nextVar, nextJp := cAfter.nextJp }
        acc (some b') = .ok r := by
  simp only [lowerImpureCode.lowerAlts] at h
  obtain ⟨⟨b', cAfter⟩, hb, h⟩ := bind_ok.1 h
  exact ⟨b', cAfter, hb, h⟩

/-! ## Parameters and declarations -/

theorem bindParams_nil (ctx : IngestCtx) : bindParams ctx [] = .ok ([], ctx, id) := rfl

/-- `lowerImpureDecl` unfolded: the body is `wrapBody` applied to the lowered code, run in the context
    produced by binding the parameters in the empty context. -/
theorem lowerImpureDecl_inv {d : Lean.Compiler.LCNF.Decl .impure} {pkgPfx : String} {fuel : Nat}
    {callees : List (Lean.Name × CalleeInfo)} {dN : LNIR0.Decl}
    (h : lowerImpureDecl d pkgPfx fuel callees = .ok dN) :
    ∃ code params ctx1 wrapBody retTy body ctxE,
      d.safe = true ∧ d.value = .code code ∧
      bindParams { pkgPfx := pkgPfx, callees := callees } d.params.toList = .ok (params, ctx1, wrapBody) ∧
      returnTypeOfExpr? (d.params.size + 4) d.type = .ok retTy ∧
      lowerImpureCode fuel ctx1 code = .ok (body, ctxE) ∧
      dN = { name := mangleDeclName pkgPfx d.name, params := params, retTy := retTy,
             body := wrapBody body, recursive := d.recursive } := by
  unfold lowerImpureDecl at h
  cases hs : d.safe
  · simp [hs, bind, Except.bind] at h
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp at h
    · rename_i code hv
      obtain ⟨⟨params, ctx1, wrapBody⟩, hb, h⟩ := bind_ok.1 h
      obtain ⟨retTy, hr, h⟩ := bind_ok.1 h
      obtain ⟨⟨body, ctxE⟩, hc, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq] at h
      exact ⟨code, params, ctx1, wrapBody, retTy, body, ctxE, rfl, hv, hb, hr, hc, h.symm⟩

/-! ## Remaining `let` values: literals, constructors, `reuse`, `box` -/

/-- The literal and its type that `lowerImpureCode` emits for an LCNF literal (error: not ingested). -/
def litOf : Lean.Compiler.LCNF.LitValue → Except String (Lit × LNIRType)
  | .uint8 v  => .ok (Lit.word .i8 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i8)
  | .uint16 v => .ok (Lit.word .i16 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i16)
  | .uint32 v => .ok (Lit.word .i32 (BitVec.ofNat 64 v.toNat), LNIRType.scalar .i32)
  | .uint64 v => .ok (Lit.word .i64 v.toBitVec, LNIRType.scalar .i64)
  | .usize v  => .ok (Lit.word .usize v.toBitVec, LNIRType.scalar .usize)
  | .nat n    => if n < 2 ^ 31 then .ok (Lit.imm n, LNIRType.obj) else .error "large Nat literal requires stock/runtime shim"
  | .str _    => .error "string literal requires stock/runtime constant"

theorem lower_let_lit_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {lv : Lean.Compiler.LCNF.LitValue}
    (hv : ld.value = .lit lv) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ litVal ty k', litOf lv = .ok (litVal, ty) ∧
      lowerImpureCode n (ctx.allocVar ld.fvarId ty).2 k = .ok (k', ctx') ∧
      c = .letLit ctx.nextVar ty litVal k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  cases lv
  case nat m =>
    by_cases hm : m < 2 ^ 31
    · simp only [hm, ↓reduceIte] at h
      obtain ⟨⟨litVal, ty⟩, hl, h⟩ := bind_ok.1 h
      obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq] at hl
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨litVal, ty, k', by rw [← hl]; simp [litOf, hm], by rw [hk, h.2], h.1.symm⟩
    · simp [hm, bind, Except.bind] at h
  case str => simp [bind, Except.bind] at h
  all_goals
    obtain ⟨⟨litVal, ty⟩, hl, h⟩ := bind_ok.1 h
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq] at hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨litVal, ty, k', by rw [← hl]; rfl, by rw [hk, h.2], h.1.symm⟩

theorem lower_let_ctor_false_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {cinfo : Lean.Compiler.LCNF.CtorInfo} {args} {pf}
    (hv : ld.value = .ctor cinfo args pf) (hf : (cinfo.name == ``Bool.false) = true)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ k', lowerImpureCode n (ctx.allocVar ld.fvarId (.scalar .i8)).2 k = .ok (k', ctx') ∧
      c = .letLit ctx.nextVar (.scalar .i8) (.word .i8 0#64) k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only [hf, ↓reduceIte] at h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨k', by rw [hk, h.2], h.1.symm⟩

theorem lower_let_ctor_true_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure} {k}
    {c : LNIR0.Code} {cinfo : Lean.Compiler.LCNF.CtorInfo} {args} {pf}
    (hv : ld.value = .ctor cinfo args pf) (hf : (cinfo.name == ``Bool.false) = false)
    (ht : (cinfo.name == ``Bool.true) = true)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ k', lowerImpureCode n (ctx.allocVar ld.fvarId (.scalar .i8)).2 k = .ok (k', ctx') ∧
      c = .letLit ctx.nextVar (.scalar .i8) (.word .i8 1#64) k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only [hf, ht, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨k', by rw [hk, h.2], h.1.symm⟩

theorem lower_let_ctor_nullary_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {cinfo : Lean.Compiler.LCNF.CtorInfo} {args} {pf}
    (hv : ld.value = .ctor cinfo args pf) (hf : (cinfo.name == ``Bool.false) = false)
    (ht : (cinfo.name == ``Bool.true) = false)
    (hz : (cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0) = true)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ k', lowerImpureCode n (ctx.allocVar ld.fvarId .obj).2 k = .ok (k', ctx') ∧
      c = .letLit ctx.nextVar .obj (.imm cinfo.cidx) k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only [hf, ht, hz, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨k', by rw [hk, h.2], h.1.symm⟩

theorem lower_let_ctor_alloc_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {cinfo : Lean.Compiler.LCNF.CtorInfo} {args} {pf}
    (hv : ld.value = .ctor cinfo args pf) (hf : (cinfo.name == ``Bool.false) = false)
    (ht : (cinfo.name == ``Bool.true) = false)
    (hz : (cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0) = false)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ objVars scalarVars ctx1 wrap k', ctorFields ctx cinfo args.toList = .ok (objVars, scalarVars, ctx1, wrap) ∧
      lowerImpureCode n (ctx1.allocVar ld.fvarId .obj).2 k = .ok (k', ctx') ∧
      c = wrap (.alloc ctx1.nextVar cinfo.cidx objVars scalarVars k') := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only [hf, ht, hz, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨objVars, scalarVars, ctx1, wrap⟩, hc, h⟩ := bind_ok.1 h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨objVars, scalarVars, ctx1, wrap, k', hc, by rw [hk, h.2], h.1.symm⟩

theorem lower_let_reuse_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {slotFv : FVarId} {cinfo : Lean.Compiler.LCNF.CtorInfo} {upd} {args} {pf}
    (hv : ld.value = .reuse slotFv cinfo upd args pf)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ slotId sty objVars scalarVars ctx1 wrap sets c2 tagc c3 k', ctx.lookupVar? slotFv = some (slotId, sty) ∧
      ctorFields ctx cinfo args.toList = .ok (objVars, scalarVars, ctx1, wrap) ∧
      ctorSetCode slotId (objVars.zip (List.range objVars.length)) ctx1 = (sets, c2) ∧
      setTagCode slotId (if upd then some cinfo.cidx else none) c2 = (tagc, c3) ∧
      lowerImpureCode n (c3.allocTemp.2.allocTemp.2.allocJpTemp.2.allocVar ld.fvarId .obj).2 k = .ok (k', ctx') ∧
      c = wrap (.jp c3.nextJp [{ id := c3.nextVar + 2, ty := .obj }] k'
        (.guard (.isUniqueObj slotId)
          (sets (tagc (.letOp c3.nextVar .obj .copy [slotId] (.jmp c3.nextJp [c3.nextVar]))))
          (.alloc (c3.nextVar + 1) cinfo.cidx objVars scalarVars (.jmp c3.nextJp [c3.nextVar + 1])))) := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i slotId sty hl
    obtain ⟨⟨objVars, scalarVars, ctx1, wrap⟩, hc, h⟩ := bind_ok.1 h
    generalize hs : ctorSetCode slotId (objVars.zip (List.range objVars.length)) ctx1 = r at h
    obtain ⟨sets, c2⟩ := r
    generalize ht : setTagCode slotId (if upd then some cinfo.cidx else none) c2 = r at h
    obtain ⟨tagc, c3⟩ := r
    obtain ⟨⟨k', c4⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨slotId, sty, objVars, scalarVars, ctx1, wrap, sets, c2, tagc, c3, k', hl, hc, hs, ht,
      by rw [hk, h.2], h.1.symm⟩
  · simp at h

/-- `box` of a source whose variable already has a scalar type `s`. -/
theorem lower_let_box_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {bx : Lean.Expr} {srcFv : FVarId} {pf} {srcId : VarId} {s : ScalarTy}
    (hv : ld.value = .box bx srcFv pf) (hl : ctx.lookupVar? srcFv = some (srcId, .scalar s))
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ k', lowerImpureCode n (ctx.allocVar ld.fvarId .obj).2 k = .ok (k', ctx') ∧
      c = (if s.bits ≤ 32 then .letOp ctx.nextVar .obj (.box s) [srcId] k'
           else .alloc ctx.nextVar 0 [] [(srcId, s)] k') := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only [hl] at h
  obtain ⟨sTy, hs, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq] at hs
  subst hs
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  refine ⟨k', ?_, ?_⟩
  · by_cases hb : s.bits ≤ 32
    · simp only [hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rw [hk, h.2]
    · simp only [hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rw [hk, h.2]
  · by_cases hb : s.bits ≤ 32
    · simp only [hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
    · simp only [hb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl

/-! ## `fap`: scalar primitives, known callees, runtime shims, mangled calls -/

theorem lower_let_fap_prim_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {fn : Lean.Name} {args} {pf} {op : PrimOp} {opTy : LNIRType}
    (hv : ld.value = .fap fn args pf) (hm : matchScalarPrimOp? fn = some (op, opTy))
    (hb : (opTy == .scalar .i1) = false)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ argIds ctx1 wrap k', resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) ∧
      lowerImpureCode n (ctx1.allocVar ld.fvarId opTy).2 k = .ok (k', ctx') ∧
      c = wrap (.letOp ctx1.nextVar opTy op argIds k') := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
  simp only [hm, hb, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨argIds, ctx1, wrap, k', hr, by rw [hk, h.2], h.1.symm⟩

/-- Boolean-valued primitives compute an `i1` and zero-extend it into the `i8` destination. -/
theorem lower_let_fap_prim_i1_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {fn : Lean.Name} {args} {pf} {op : PrimOp} {opTy : LNIRType}
    (hv : ld.value = .fap fn args pf) (hm : matchScalarPrimOp? fn = some (op, opTy))
    (hb : (opTy == .scalar .i1) = true)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ argIds ctx1 wrap k', resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) ∧
      lowerImpureCode n (ctx1.allocTemp.2.allocVar ld.fvarId (.scalar .i8)).2 k = .ok (k', ctx') ∧
      c = wrap (.letOp ctx1.allocTemp.1 (.scalar .i1) op argIds
        (.letOp ctx1.allocTemp.2.nextVar (.scalar .i8) (.zext .i1 .i8) [ctx1.allocTemp.1] k')) := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
  simp only [hm, hb, ↓reduceIte] at h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨argIds, ctx1, wrap, k', hr, by rw [hk, h.2], h.1.symm⟩

/-- A known callee (not a nullary constant): a direct call with the callee's `keep` mask applied. -/
theorem lower_let_fap_callee_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {fn : Lean.Name} {args} {pf} {info : CalleeInfo}
    (hv : ld.value = .fap fn args pf) (hm : matchScalarPrimOp? fn = none)
    (hc : ctx.lookupCallee? fn = some info) (hn : (info.arity == 0 && !info.isExtern) = false)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ dstTy argIds ctx1 wrap k', classifyImpureType? ld.type = .ok dstTy ∧
      resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) ∧
      lowerImpureCode n (ctx1.allocVar ld.fvarId dstTy).2 k = .ok (k', ctx') ∧
      c = wrap (.call ctx1.nextVar dstTy
        (if info.isExtern && !info.directExtern then externShimSym info.sym else info.sym)
        (keepArgs info.keep argIds) k') := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
  simp only [hm, hc, hn, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨dstTy, argIds, ctx1, wrap, k', hty, hr, by rw [hk, h.2], h.1.symm⟩

/-- A nullary constant callee: read through its constant wrapper (no arguments, no prefix). -/
theorem lower_let_fap_const_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {fn : Lean.Name} {args} {pf} {info : CalleeInfo}
    (hv : ld.value = .fap fn args pf) (hm : matchScalarPrimOp? fn = none)
    (hc : ctx.lookupCallee? fn = some info) (hn : (info.arity == 0 && !info.isExtern) = true)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ dstTy k', classifyImpureType? ld.type = .ok dstTy ∧
      lowerImpureCode n (ctx.allocVar ld.fvarId dstTy).2 k = .ok (k', ctx') ∧
      c = .call ctx.nextVar dstTy (constReadSym info.sym) [] k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
  simp only [hm, hc, hn, ↓reduceIte] at h
  obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨dstTy, k', hty, by rw [hk, h.2], h.1.symm⟩

/-- A runtime-shim `fap` (no known callee, matched by name and non-erased arity). -/
theorem lower_let_fap_shim_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {fn : Lean.Name} {args} {pf}
    (hv : ld.value = .fap fn args pf) (hm : matchScalarPrimOp? fn = none)
    (hc : ctx.lookupCallee? fn = none)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ rtArgIds k',
      resolveNonErasedFvars ctx args.toList = .ok rtArgIds ∧
      ((∃ shimSym shimRetTy, matchRuntimeShimFap? fn rtArgIds.length = some (shimSym, shimRetTy) ∧
          lowerImpureCode n (ctx.allocVar ld.fvarId shimRetTy).2 k = .ok (k', ctx') ∧
          c = .call ctx.nextVar shimRetTy shimSym rtArgIds k') ∨
       (∃ dstTy argIds ctx1 wrap, matchRuntimeShimFap? fn rtArgIds.length = none ∧
          classifyImpureType? ld.type = .ok dstTy ∧
          resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) ∧
          lowerImpureCode n (ctx1.allocVar ld.fvarId dstTy).2 k = .ok (k', ctx') ∧
          c = wrap (.call ctx1.nextVar dstTy (mangleDeclName ctx.pkgPfx fn) (stripWorldArgs ctx1 argIds) k'))) := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
  simp only [hm, hc] at h
  obtain ⟨rtArgIds, hrt, h⟩ := bind_ok.1 h
  split at h
  · rename_i shimSym shimRetTy hs
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨rtArgIds, k', hrt, .inl ⟨shimSym, shimRetTy, hs, by rw [hk, h.2], h.1.symm⟩⟩
  · rename_i hs
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨rtArgIds, k', hrt, .inr ⟨dstTy, argIds, ctx1, wrap, hs, hty, hr, by rw [hk, h.2], h.1.symm⟩⟩

/-! ## Field writes -/

theorem lower_oset_inv {n : Nat} {ctx ctx' : IngestCtx} {xFv : FVarId} {i : Nat} {y} {k} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.oset xFv i y k) = .ok (c, ctx')) :
    ∃ xId xTy yIds ctx1 wrap k', ctx.lookupVar? xFv = some (xId, xTy) ∧
      resolveArgs ctx [y] = .ok (yIds, ctx1, wrap) ∧
      lowerImpureCode n ctx1.allocTemp.2.allocTemp.2 k = .ok (k', ctx') ∧
      c = wrap (.letLit ctx1.allocTemp.1 (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
        (.call ctx1.allocTemp.2.allocTemp.1 .unit "lean_native_rt_ctor_set" (xId :: ctx1.allocTemp.1 :: yIds) k')) := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i xId xTy hl
    obtain ⟨⟨yIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨xId, xTy, yIds, ctx1, wrap, k', hl, hr, by rw [hk, h.2], h.1.symm⟩
  · simp at h

theorem lower_uset_inv {n : Nat} {ctx ctx' : IngestCtx} {xFv : FVarId} {i : Nat} {yFv : FVarId} {k}
    {c : LNIR0.Code} (h : lowerImpureCode (n + 1) ctx (.uset xFv i yFv k) = .ok (c, ctx')) :
    ∃ xId xTy yId yTy k', ctx.lookupVar? xFv = some (xId, xTy) ∧ ctx.lookupVar? yFv = some (yId, yTy) ∧
      lowerImpureCode n ctx.allocTemp.2.allocTemp.2 k = .ok (k', ctx') ∧
      c = .letLit ctx.allocTemp.1 (.scalar .i32) (.word .i32 (BitVec.ofNat 64 i))
        (.call ctx.allocTemp.2.allocTemp.1 .unit "lean_native_rt_ctor_set_usize" [xId, ctx.allocTemp.1, yId] k') := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i xId xTy hl
    split at h
    · rename_i yId yTy hy
      obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨xId, xTy, yId, yTy, k', hl, hy, by rw [hk, h.2], h.1.symm⟩
    · simp at h
  · simp at h

theorem lower_sset_inv {n : Nat} {ctx ctx' : IngestCtx} {xFv : FVarId} {i off : Nat} {yFv : FVarId} {ty} {k}
    {c : LNIR0.Code} (h : lowerImpureCode (n + 1) ctx (.sset xFv i off yFv ty k) = .ok (c, ctx')) :
    ∃ xId xTy yId yTy shim sw k', ctx.lookupVar? xFv = some (xId, xTy) ∧ ctx.lookupVar? yFv = some (yId, yTy) ∧
      ssetShim? ty = .ok (shim, sw) ∧
      lowerImpureCode n ctx.allocTemp.2.allocTemp.2 k = .ok (k', ctx') ∧
      c = .letLit ctx.allocTemp.1 (.scalar .i32) (.word .i32 (BitVec.ofNat 64 (8 * i + off)))
        (.call ctx.allocTemp.2.allocTemp.1 .unit shim [xId, ctx.allocTemp.1, yId] k') := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i xId xTy hl
    split at h
    · rename_i yId yTy hy
      obtain ⟨⟨shim, sw⟩, hs, h⟩ := bind_ok.1 h
      obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨xId, xTy, yId, yTy, shim, sw, k', hl, hy, hs, by rw [hk, h.2], h.1.symm⟩
    · simp at h
  · simp at h

theorem lower_setTag_inv {n : Nat} {ctx ctx' : IngestCtx} {xFv : FVarId} {cidx : Nat} {k} {c : LNIR0.Code}
    (h : lowerImpureCode (n + 1) ctx (.setTag xFv cidx k) = .ok (c, ctx')) :
    ∃ xId xTy k', ctx.lookupVar? xFv = some (xId, xTy) ∧
      lowerImpureCode n ctx.allocTemp.2.allocTemp.2 k = .ok (k', ctx') ∧
      c = .letLit ctx.allocTemp.1 (.scalar .i8) (.word .i8 (BitVec.ofNat 64 cidx))
        (.call ctx.allocTemp.2.allocTemp.1 .unit "lean_native_rt_ctor_set_tag" [xId, ctx.allocTemp.1] k') := by
  simp only [lowerImpureCode] at h
  split at h
  · rename_i xId xTy hl
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨xId, xTy, k', hl, by rw [hk, h.2], h.1.symm⟩
  · simp at h

/-- `fvar` with no arguments is a copy (closure application with arguments is phase 2). -/
theorem lower_let_fvar_copy_inv {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {fv : FVarId} {args : Array (Lean.Compiler.LCNF.Arg .impure)}
    (hv : ld.value = .fvar fv args) (ha : args.isEmpty = true)
    (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ dstTy fId fTy k', classifyImpureType? ld.type = .ok dstTy ∧ ctx.lookupVar? fv = some (fId, fTy) ∧
      lowerImpureCode n (ctx.allocVar ld.fvarId dstTy).2 k = .ok (k', ctx') ∧
      c = .letOp ctx.nextVar dstTy .copy [fId] k' := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, hty, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i fId fTy hl
    simp only [ha, ↓reduceIte] at h
    obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨dstTy, fId, fTy, k', hty, hl, by rw [hk, h.2], h.1.symm⟩
  · simp at h

/-! ## Context growth: helpers produce bumped contexts -/

/-- `ctx'` is `ctx` with only `nextVar` raised (fresh temporaries, no new bindings). -/
def BumpOf (ctx ctx' : IngestCtx) : Prop :=
  ctx' = { ctx with nextVar := ctx'.nextVar } ∧ ctx.nextVar ≤ ctx'.nextVar

theorem BumpOf.refl (ctx : IngestCtx) : BumpOf ctx ctx := ⟨rfl, Nat.le_refl _⟩

theorem BumpOf.trans {a b c : IngestCtx} (h1 : BumpOf a b) (h2 : BumpOf b c) : BumpOf a c := by
  obtain ⟨e1, l1⟩ := h1
  obtain ⟨e2, l2⟩ := h2
  refine ⟨?_, Nat.le_trans l1 l2⟩
  rw [e2, e1]

theorem BumpOf.allocTemp (ctx : IngestCtx) : BumpOf ctx ctx.allocTemp.2 :=
  ⟨rfl, Nat.le_succ _⟩

theorem BumpOf.wf {a b : IngestCtx} (h : BumpOf a b) (hw : CtxWF a) : CtxWF b := by
  obtain ⟨e, l⟩ := h
  rw [e]
  exact bump_wf hw l (Nat.le_refl _)

theorem resolveArgs_bump : ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (ctx : IngestCtx) {ids ctx' w},
    resolveArgs ctx args = .ok (ids, ctx', w) → BumpOf ctx ctx'
  | [], ctx, ids, ctx', w, h => by
    simp only [resolveArgs, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]; exact BumpOf.refl ctx
  | a :: rest, ctx, ids, ctx', w, h => by
    cases a with
    | fvar fv =>
      simp only [resolveArgs] at h
      split at h
      · obtain ⟨⟨r1, c1, w1⟩, hr, h⟩ := bind_ok.1 h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]; exact resolveArgs_bump rest ctx hr
      · simp at h
    | erased =>
      simp only [resolveArgs] at h
      obtain ⟨⟨r1, c1, w1⟩, hr, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]; exact (BumpOf.allocTemp ctx).trans (resolveArgs_bump rest _ hr)
    | type e hp => cases hp

theorem splitCtorArgs_bump {ctx : IngestCtx} {cinfo} {args} {ov sv ctx' w}
    (h : splitCtorArgs ctx cinfo args = .ok (ov, sv, ctx', w)) : BumpOf ctx ctx' := by
  simp only [splitCtorArgs] at h
  obtain ⟨⟨r1, c1, w1⟩, hr, h⟩ := bind_ok.1 h
  obtain ⟨svs, -, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2.2.1]; exact resolveArgs_bump args ctx hr

theorem zeroScalars_bump (tys : List ScalarTy) (ctx : IngestCtx) : BumpOf ctx (zeroScalars tys ctx).2.1 := by
  obtain ⟨-, h⟩ := zeroScalars_shape tys ctx
  rw [h]; exact ⟨rfl, Nat.le_add_right _ _⟩

theorem ctorFields_bump {ctx : IngestCtx} {cinfo} {args} {ov sv ctx' w}
    (h : ctorFields ctx cinfo args = .ok (ov, sv, ctx', w)) : BumpOf ctx ctx' := by
  simp only [ctorFields] at h
  obtain ⟨⟨o1, s1, c1, w1⟩, hs, h⟩ := bind_ok.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2.2.1]; exact (splitCtorArgs_bump hs).trans (zeroScalars_bump _ _)

/-- `ctx'` is a well-formed extension of `ctx` with both counters raised. -/
theorem releaseFieldsCode_bump (x : VarId) : ∀ (is : List Nat) (ctx : IngestCtx),
    BumpOf ctx (releaseFieldsCode x is ctx).2
  | [], ctx => BumpOf.refl ctx
  | _ :: is, ctx =>
    ((((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)).trans (BumpOf.allocTemp _)).trans
      (BumpOf.allocTemp _)).trans (releaseFieldsCode_bump x is _)

theorem ctorSetCode_bump (x : VarId) : ∀ (ys : List (VarId × Nat)) (ctx : IngestCtx),
    BumpOf ctx (ctorSetCode x ys ctx).2
  | [], ctx => BumpOf.refl ctx
  | _ :: ys, ctx => ((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)).trans (ctorSetCode_bump x ys _)

theorem setTagCode_bump (x : VarId) : ∀ (t : Option Nat) (ctx : IngestCtx), BumpOf ctx (setTagCode x t ctx).2
  | none, ctx => BumpOf.refl ctx
  | some _, ctx => (BumpOf.allocTemp _).trans (BumpOf.allocTemp _)

def Grows (ctx ctx' : IngestCtx) : Prop :=
  CtxWF ctx' ∧ ctx.nextVar ≤ ctx'.nextVar ∧ ctx.nextJp ≤ ctx'.nextJp

theorem Grows.trans {a b c : IngestCtx} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

theorem BumpOf.grows {a b : IngestCtx} (h : BumpOf a b) (hw : CtxWF a) : Grows a b := by
  refine ⟨h.wf hw, h.2, ?_⟩
  rw [h.1]; exact Nat.le_refl _

theorem allocJpTemp_grows {ctx : IngestCtx} (hw : CtxWF ctx) : Grows ctx ctx.allocJpTemp.2 :=
  ⟨bump_wf hw (Nat.le_refl _) (Nat.le_succ _), Nat.le_refl _, Nat.le_succ _⟩

theorem allocVar_grows {ctx : IngestCtx} (hw : CtxWF ctx) (fv : FVarId) (ty : LNIRType) :
    Grows ctx (ctx.allocVar fv ty).2 :=
  ⟨allocVar_wf hw fv ty, Nat.le_succ _, Nat.le_refl _⟩

theorem allocTemp_grows {ctx : IngestCtx} (hw : CtxWF ctx) : Grows ctx ctx.allocTemp.2 :=
  (BumpOf.allocTemp ctx).grows hw

/-- One step of the `bindParams` fold. -/
def bpStep (st : List LNIR0.Param × IngestCtx × (Code → Code)) (p : Lean.Compiler.LCNF.Param .impure) :
    Except String (List LNIR0.Param × IngestCtx × (Code → Code)) :=
  let (acc, c, wrap) := st
  do
    let ty ← classifyImpureType? p.type
    let (vid, c') := c.allocVar p.fvarId ty
    if ty == .unit then
      .ok (acc, c', fun k => wrap (.letLit vid .unit .unit k))
    else
      let lp : LNIR0.Param := { id := vid, name := p.binderName.toString, ty := ty, borrow := p.borrow }
      .ok (acc ++ [lp], c', wrap)

theorem bindParams_eq (ctx : IngestCtx) (ps : List (Lean.Compiler.LCNF.Param .impure)) :
    bindParams ctx ps = ps.foldlM bpStep ([], ctx, id) := rfl

theorem bpFold_grows : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (st r),
    ps.foldlM bpStep st = .ok r → CtxWF st.2.1 → Grows st.2.1 r.2.1
  | [], st, r, h, hw => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact ⟨hw, Nat.le_refl _, Nat.le_refl _⟩
  | p :: ps, ⟨acc, c, wrap⟩, r, h, hw => by
    simp only [List.foldlM] at h
    obtain ⟨st', hs, h⟩ := bind_ok.1 h
    simp only [bpStep] at hs
    obtain ⟨ty, -, hs⟩ := bind_ok.1 hs
    have hg : Grows c st'.2.1 := by
      split at hs <;> (simp only [Except.ok.injEq] at hs; rw [← hs]; exact allocVar_grows hw _ _)
    exact hg.trans (bpFold_grows ps st' r h hg.1)

theorem bindParams_grows {ctx : IngestCtx} {ps} {lp ctx' w} (h : bindParams ctx ps = .ok (lp, ctx', w))
    (hw : CtxWF ctx) : Grows ctx ctx' := by
  rw [bindParams_eq] at h
  exact bpFold_grows ps _ _ h hw

/-! ## Continuations of the remaining `let` values (`box` in general, `pap`, closure application) -/

theorem lower_let_box_cont {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {bx : Lean.Expr} {srcFv : FVarId} {pf}
    (hv : ld.value = .box bx srcFv pf) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ k', lowerImpureCode n (ctx.allocVar ld.fvarId .obj).2 k = .ok (k', ctx') := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · split at h
    all_goals (try split at h)
    all_goals first
      | (simp [bind, Except.bind] at h; done)
      | (obtain ⟨sTy, -, h⟩ := bind_ok.1 h
         obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
         refine ⟨k', ?_⟩
         split at h <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [hk, h.2]))
  · simp at h

theorem foldl_bump {α β : Type} (f : β × IngestCtx → α → β × IngestCtx) (hf : ∀ s x, BumpOf s.2 (f s x).2) :
    ∀ (l : List α) (s : β × IngestCtx), BumpOf s.2 (l.foldl f s).2
  | [], _ => BumpOf.refl _
  | x :: l, s => (hf s x).trans (foldl_bump f hf l (f s x))

theorem lower_let_pap_cont {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {fn : Lean.Name} {args} {pf}
    (hv : ld.value = .pap fn args pf) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ argIds ctx1 wrap cF k', resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) ∧
      BumpOf (ctx1.allocTemp.2.allocTemp.2.allocTemp.2.allocVar ld.fvarId .obj).2 cF ∧
      lowerImpureCode n cF k = .ok (k', ctx') := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · rename_i info hc
    split at h
    · simp at h
    · obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
      obtain ⟨⟨k', c6⟩, hk, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [h.2] at hk
      refine ⟨argIds, ctx1, wrap, _, k', hr, ?_, hk⟩
      exact foldl_bump _ (fun ⟨_, _⟩ ⟨_, _⟩ => (BumpOf.allocTemp _).trans (BumpOf.allocTemp _)) _ _
  · simp at h

theorem lower_let_fvar_cont {n : Nat} {ctx ctx' : IngestCtx} {ld : Lean.Compiler.LCNF.LetDecl .impure}
    {k} {c : LNIR0.Code} {fv : FVarId} {args : Array (Lean.Compiler.LCNF.Arg .impure)}
    (hv : ld.value = .fvar fv args) (h : lowerImpureCode (n + 1) ctx (.let ld k) = .ok (c, ctx')) :
    ∃ ctx1 ty k', BumpOf ctx ctx1 ∧ lowerImpureCode n (ctx1.allocVar ld.fvarId ty).2 k = .ok (k', ctx') := by
  simp only [lowerImpureCode] at h
  obtain ⟨dstTy, -, h⟩ := bind_ok.1 h
  rw [hv] at h
  simp only at h
  split at h
  · split at h
    · obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨ctx, dstTy, k', BumpOf.refl _, by rw [hk, h.2]⟩
    · split at h
      · simp at h
      · split at h
        · simp at h
        · obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
          obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨ctx1, .obj, k', resolveArgs_bump _ _ hr, by rw [hk, h.2]⟩
  · simp at h

/-! ## `lowerImpureCode` only grows a well-formed context -/

theorem allocJp_grows {ctx : IngestCtx} (hw : CtxWF ctx) (fv : FVarId) : Grows ctx (ctx.allocJp fv).2 :=
  ⟨allocJp_wf hw fv, Nat.le_refl _, Nat.le_succ _⟩

theorem Grows.refl {ctx : IngestCtx} (hw : CtxWF ctx) : Grows ctx ctx := ⟨hw, Nat.le_refl _, Nat.le_refl _⟩

/-- The `jp`/`cases` reset: keep `c`'s tables, take `c2`'s counters. -/
theorem Grows.reset {c c1 c2 : IngestCtx} (hw : CtxWF c) (h1 : Grows c c1) (h2 : Grows c1 c2) :
    Grows c { c with nextVar := c2.nextVar, nextJp := c2.nextJp } :=
  ⟨bump_wf hw (Nat.le_trans h1.2.1 h2.2.1) (Nat.le_trans h1.2.2 h2.2.2),
    Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

/-- Every successful lowering run starts and ends in well-formed contexts with both counters raised:
    fresh `VarId`s / `JoinPointId`s stay fresh across sibling subterms (`jp` body vs. continuation,
    `cases` alternatives). -/
theorem lower_grows : ∀ (n : Nat) (ctx : IngestCtx) (code : Lean.Compiler.LCNF.Code .impure) (c : LNIR0.Code)
    (ctx' : IngestCtx), lowerImpureCode n ctx code = .ok (c, ctx') → CtxWF ctx → Grows ctx ctx'
  | 0, ctx, code, c, ctx', h, _ => absurd h (lower_zero ctx code _)
  | n + 1, ctx, code, c, ctx', h, hw => by
    have cont : ∀ {c1 : IngestCtx} {k : Lean.Compiler.LCNF.Code .impure} {k'},
        Grows ctx c1 → lowerImpureCode n c1 k = .ok (k', ctx') → Grows ctx ctx' :=
      fun g hk => g.trans (lower_grows n _ _ _ _ hk g.1)
    cases code with
    | «return» fv =>
      obtain ⟨_, _, _, _, rfl⟩ := lower_return_inv h; exact Grows.refl hw
    | unreach t =>
      obtain ⟨_, rfl⟩ := lower_unreach_inv h; exact Grows.refl hw
    | inc fv m ch pe k =>
      obtain ⟨_, _, _, _, hk, _⟩ := lower_inc_inv h; exact cont (Grows.refl hw) hk
    | dec fv m ch pe ps k =>
      obtain ⟨_, _, _, _, hk, _⟩ := lower_dec_inv h; exact cont (Grows.refl hw) hk
    | del fv k =>
      obtain ⟨_, _, _, _, hk, _⟩ := lower_del_inv h; exact cont (Grows.refl hw) hk
    | jp fd k =>
      obtain ⟨jpFv, bn, params, ty, body⟩ := fd
      obtain ⟨_, _, _, _, ctx2, _, hb, hbody, hk, _⟩ := lower_jp_inv h
      have g1 := allocJp_grows hw jpFv
      have g2 := bindParams_grows hb g1.1
      have g3 := lower_grows n _ _ _ _ hbody g2.1
      exact cont (g1.trans (Grows.reset g1.1 g2 g3)) hk
    | jmp jpFv args =>
      obtain ⟨_, _, _, _, hr, _⟩ := lower_jmp_inv h
      exact (resolveArgs_bump _ _ hr).grows hw
    | cases cs =>
      obtain ⟨tn, rt, scrutFv, alts⟩ := cs
      obtain ⟨_, sty, _, _, _, hr, _⟩ := lower_cases_inv h
      have alts_g : ∀ (as : List (Lean.Compiler.LCNF.Alt .impure)) (c0 : IngestCtx) acc d r,
          lowerImpureCode.lowerAlts n sty as c0 acc d = .ok r → CtxWF c0 → Grows c0 r.2.2 := by
        intro as
        induction as with
        | nil => intro c0 acc d r hl hw0; rw [lowerAlts_nil hl]; exact Grows.refl hw0
        | cons alt rest ih =>
          intro c0 acc d r hl hw0
          cases alt with
          | ctorAlt cinfo body pf =>
            obtain ⟨_, cAfter, hb, hl⟩ := lowerAlts_ctor_inv hl
            have gb := lower_grows n _ _ _ _ hb hw0
            have gr := Grows.reset hw0 (Grows.refl hw0) gb
            exact gr.trans (ih _ _ _ _ hl gr.1)
          | default body =>
            obtain ⟨_, cAfter, hb, hl⟩ := lowerAlts_default_inv hl
            have gb := lower_grows n _ _ _ _ hb hw0
            have gr := Grows.reset hw0 (Grows.refl hw0) gb
            exact gr.trans (ih _ _ _ _ hl gr.1)
          | alt _ _ _ hp => cases hp
      exact alts_g _ _ _ _ _ hr hw
    | oset xFv i y k =>
      obtain ⟨_, _, _, ctx1, _, _, _, hr, hk, _⟩ := lower_oset_inv h
      exact cont ((((resolveArgs_bump _ _ hr).trans (BumpOf.allocTemp _)).trans (BumpOf.allocTemp _)).grows hw) hk
    | uset xFv i yFv k =>
      obtain ⟨_, _, _, _, _, _, _, hk, _⟩ := lower_uset_inv h
      exact cont (((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)).grows hw) hk
    | sset xFv i off yFv ty k =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hk, _⟩ := lower_sset_inv h
      exact cont (((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)).grows hw) hk
    | setTag xFv cidx k =>
      obtain ⟨_, _, _, _, hk, _⟩ := lower_setTag_inv h
      exact cont (((BumpOf.allocTemp _).trans (BumpOf.allocTemp _)).grows hw) hk
    | «let» ld k =>
      have av : ∀ ty, Grows ctx (ctx.allocVar ld.fvarId ty).2 := fun ty => allocVar_grows hw _ ty
      have bav : ∀ {c1 : IngestCtx} ty, BumpOf ctx c1 → Grows ctx (c1.allocVar ld.fvarId ty).2 :=
        fun ty hb => (hb.grows hw).trans (allocVar_grows (hb.wf hw) _ ty)
      have bjv : ∀ {c1 : IngestCtx}, BumpOf ctx c1 → Grows ctx (c1.allocJpTemp.2.allocVar ld.fvarId .obj).2 :=
        fun hb => ((hb.grows hw).trans (allocJpTemp_grows (hb.wf hw))).trans
          (allocVar_grows (allocJpTemp_grows (hb.wf hw)).1 _ _)
      cases hv : ld.value with
      | lit lv => obtain ⟨_, _, _, _, hk, _⟩ := lower_let_lit_inv hv h; exact cont (av _) hk
      | erased => obtain ⟨_, hk, _⟩ := lower_let_erased_inv hv h; exact cont (av _) hk
      | oproj idx srcFv ch => obtain ⟨_, _, _, _, hk, _⟩ := lower_let_oproj_inv hv h; exact cont (av _) hk
      | uproj idx srcFv ch => obtain ⟨_, _, _, _, hk, _⟩ := lower_let_uproj_inv hv h; exact cont (av _) hk
      | sproj m off srcFv ch =>
        obtain ⟨_, _, _, _, _, _, hk, _⟩ := lower_let_sproj_inv hv h; exact cont (av _) hk
      | isShared srcFv ch => obtain ⟨_, _, _, _, hk, _⟩ := lower_let_isShared_inv hv h; exact cont (av _) hk
      | unbox srcFv ch =>
        obtain ⟨_, _, _, _, _, _, hk, _⟩ := lower_let_unbox_inv hv h; exact cont (av _) hk
      | box bx srcFv pf => obtain ⟨_, hk⟩ := lower_let_box_cont hv h; exact cont (av _) hk
      | reset sz srcFv ch =>
        obtain ⟨srcId, _, _, _, _, _, hr, hk, _⟩ := lower_let_reset_inv hv h
        have b := releaseFieldsCode_bump srcId (List.range sz) ctx
        rw [hr] at b
        exact cont (bjv (b.trans (BumpOf.allocTemp _))) hk
      | proj _ _ _ hp => cases hp
      | const _ _ _ hp => cases hp
      | reuse slotFv cinfo upd args pf =>
        obtain ⟨slotId, _, ov, _, ctx1, _, _, c2, _, _, _, _, hc, hs, ht, hk, _⟩ := lower_let_reuse_inv hv h
        have b1 := ctorSetCode_bump slotId (ov.zip (List.range ov.length)) ctx1
        have b3 := setTagCode_bump slotId (if upd then some cinfo.cidx else none) c2
        rw [hs] at b1
        rw [ht] at b3
        have b2 := b1.trans b3
        exact cont (bjv ((((ctorFields_bump hc).trans b2).trans (BumpOf.allocTemp _)).trans (BumpOf.allocTemp _))) hk
      | ctor cinfo args pf =>
        cases hf : (cinfo.name == ``Bool.false)
        · cases ht : (cinfo.name == ``Bool.true)
          · cases hz : (cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0)
            · obtain ⟨_, _, _, _, _, hc, hk, _⟩ := lower_let_ctor_alloc_inv hv hf ht hz h
              exact cont (bav _ (ctorFields_bump hc)) hk
            · obtain ⟨_, hk, _⟩ := lower_let_ctor_nullary_inv hv hf ht hz h; exact cont (av _) hk
          · obtain ⟨_, hk, _⟩ := lower_let_ctor_true_inv hv hf ht h; exact cont (av _) hk
        · obtain ⟨_, hk, _⟩ := lower_let_ctor_false_inv hv hf h; exact cont (av _) hk
      | fap fn args pf =>
        cases hm : matchScalarPrimOp? fn with
        | some p =>
          obtain ⟨op, opTy⟩ := p
          cases hb : (opTy == .scalar .i1)
          · obtain ⟨_, _, _, _, hr, hk, _⟩ := lower_let_fap_prim_inv hv hm hb h
            exact cont (bav _ (resolveArgs_bump _ _ hr)) hk
          · obtain ⟨_, _, _, _, hr, hk, _⟩ := lower_let_fap_prim_i1_inv hv hm hb h
            exact cont (bav _ ((resolveArgs_bump _ _ hr).trans (BumpOf.allocTemp _))) hk
        | none =>
          cases hc : ctx.lookupCallee? fn with
          | some info =>
            cases hn : (info.arity == 0 && !info.isExtern)
            · obtain ⟨_, _, _, _, _, _, hr, hk, _⟩ := lower_let_fap_callee_inv hv hm hc hn h
              exact cont (bav _ (resolveArgs_bump _ _ hr)) hk
            · obtain ⟨_, _, _, hk, _⟩ := lower_let_fap_const_inv hv hm hc hn h
              exact cont (av _) hk
          | none =>
            obtain ⟨_, _, _, hcase⟩ := lower_let_fap_shim_inv hv hm hc h
            rcases hcase with ⟨_, _, _, hk, _⟩ | ⟨_, _, _, _, _, _, hr, hk, _⟩
            · exact cont (av _) hk
            · exact cont (bav _ (resolveArgs_bump _ _ hr)) hk
      | pap fn args pf =>
        obtain ⟨_, _, _, _, _, hr, hb, hk⟩ := lower_let_pap_cont hv h
        have b3 := (((resolveArgs_bump _ _ hr).trans (BumpOf.allocTemp _)).trans (BumpOf.allocTemp _)).trans
          (BumpOf.allocTemp _)
        have g := (bav .obj b3).trans (hb.grows (bav .obj b3).1)
        exact cont g hk
      | fvar fv args =>
        obtain ⟨_, _, _, hb, hk⟩ := lower_let_fvar_cont hv h
        exact cont (bav _ hb) hk
    | «fun» _ _ hp => cases hp

/-! ## Fuel monotonicity -/

/-- One more unit of fuel never changes a successful lowering. -/
theorem lower_succ : ∀ (n : Nat) (ctx : IngestCtx) (code : Lean.Compiler.LCNF.Code .impure) (c : LNIR0.Code)
    (ctx' : IngestCtx), lowerImpureCode n ctx code = .ok (c, ctx') → lowerImpureCode (n + 1) ctx code = .ok (c, ctx')
  | 0, ctx, code, c, ctx', h => absurd h (lower_zero ctx code _)
  | n + 1, ctx, code, c, ctx', h => by
    have S := lower_succ n
    cases code with
    | «return» fv =>
      obtain ⟨vid, ty, hl, rfl, rfl⟩ := lower_return_inv h
      simp [lowerImpureCode, hl]
    | unreach t =>
      obtain ⟨rfl, rfl⟩ := lower_unreach_inv h
      simp [lowerImpureCode]
    | inc fv m ch pe k =>
      obtain ⟨vid, ty, k', hl, hk, rfl⟩ := lower_inc_inv h
      simp [lowerImpureCode, hl, S _ _ _ _ hk, bind, Except.bind]
    | dec fv m ch pe ps k =>
      obtain ⟨vid, ty, k', hl, hk, rfl⟩ := lower_dec_inv h
      simp [lowerImpureCode, hl, S _ _ _ _ hk, bind, Except.bind]
    | del fv k =>
      obtain ⟨vid, ty, k', hl, hk, rfl⟩ := lower_del_inv h
      simp [lowerImpureCode, hl, S _ _ _ _ hk, bind, Except.bind]
    | jp fd k =>
      obtain ⟨jpFv, bn, params, ty, body⟩ := fd
      obtain ⟨lp, cb, wb, lb, ctx2, lk, hb, hbody, hk, rfl⟩ := lower_jp_inv h
      simp [lowerImpureCode, hb, S _ _ _ _ hbody, S _ _ _ _ hk, bind, Except.bind] <;> rfl
    | jmp jpFv args =>
      obtain ⟨jpId, argIds, wrap, hl, hr, rfl⟩ := lower_jmp_inv h
      simp [lowerImpureCode, hl, hr, bind, Except.bind]
    | cases cs =>
      obtain ⟨tn, rt, scrutFv, alts⟩ := cs
      obtain ⟨scrutId, sty, lnAlts, lnDef, hl, hr, rfl⟩ := lower_cases_inv h
      have alts_s : ∀ (as : List (Lean.Compiler.LCNF.Alt .impure)) (c0 : IngestCtx) acc d r,
          lowerImpureCode.lowerAlts n sty as c0 acc d = .ok r →
          lowerImpureCode.lowerAlts (n + 1) sty as c0 acc d = .ok r := by
        intro as
        induction as with
        | nil => intro c0 acc d r hl; rw [lowerAlts_nil hl]; rfl
        | cons alt rest ih =>
          intro c0 acc d r hl
          cases alt with
          | ctorAlt cinfo body pf =>
            obtain ⟨b', cAfter, hb, hl⟩ := lowerAlts_ctor_inv hl
            simp only [lowerImpureCode.lowerAlts, S _ _ _ _ hb, bind, Except.bind]
            have := ih _ _ _ _ hl
            cases sty <;> exact this
          | default body =>
            obtain ⟨b', cAfter, hb, hl⟩ := lowerAlts_default_inv hl
            simp only [lowerImpureCode.lowerAlts, S _ _ _ _ hb, bind, Except.bind]
            exact ih _ _ _ _ hl
          | alt _ _ _ hp => cases hp
      simp [lowerImpureCode, hl, alts_s _ _ _ _ _ hr, bind, Except.bind]
    | oset xFv i y k =>
      obtain ⟨xId, xTy, yIds, ctx1, wrap, k', hl, hr, hk, rfl⟩ := lower_oset_inv h
      simp [lowerImpureCode, hl, hr, S _ _ _ _ hk, bind, Except.bind] <;> rfl
    | uset xFv i yFv k =>
      obtain ⟨xId, xTy, yId, yTy, k', hl, hy, hk, rfl⟩ := lower_uset_inv h
      simp [lowerImpureCode, hl, hy, S _ _ _ _ hk, bind, Except.bind] <;> rfl
    | sset xFv i off yFv ty k =>
      obtain ⟨xId, xTy, yId, yTy, shim, sw, k', hl, hy, hs, hk, rfl⟩ := lower_sset_inv h
      simp [lowerImpureCode, hl, hy, hs, S _ _ _ _ hk, bind, Except.bind] <;> rfl
    | setTag xFv cidx k =>
      obtain ⟨xId, xTy, k', hl, hk, rfl⟩ := lower_setTag_inv h
      simp [lowerImpureCode, hl, S _ _ _ _ hk, bind, Except.bind] <;> rfl
    | «fun» _ _ hp => cases hp
    | «let» ld k =>
      obtain ⟨dstTy, hty⟩ := lower_let_head h
      cases hv : ld.value with
      | proj _ _ _ hp => cases hp
      | const _ _ _ hp => cases hp
      | lit lv =>
        obtain ⟨litVal, ty, k', hl, hk, rfl⟩ := lower_let_lit_inv hv h
        cases lv with
        | nat m =>
          simp only [litOf] at hl
          split at hl
          · rename_i hm
            simp only [Except.ok.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            simp [lowerImpureCode, hty, hv, hm, S _ _ _ _ hk, bind, Except.bind] <;> rfl
          · simp at hl
        | str _ => simp [litOf] at hl
        | _ =>
          simp only [litOf, Except.ok.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          simp [lowerImpureCode, hty, hv, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | erased =>
        obtain ⟨k', hk, rfl⟩ := lower_let_erased_inv hv h
        simp [lowerImpureCode, hty, hv, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | oproj idx srcFv ch =>
        obtain ⟨srcId, sty, k', hl, hk, rfl⟩ := lower_let_oproj_inv hv h
        simp [lowerImpureCode, hty, hv, hl, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | uproj idx srcFv ch =>
        obtain ⟨srcId, sty, k', hl, hk, rfl⟩ := lower_let_uproj_inv hv h
        simp [lowerImpureCode, hty, hv, hl, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | sproj m off srcFv ch =>
        obtain ⟨srcId, sty, s', k', hty', hl, hk, rfl⟩ := lower_let_sproj_inv hv h
        simp [lowerImpureCode, hty', hv, hl, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | isShared srcFv ch =>
        obtain ⟨srcId, sty, k', hl, hk, rfl⟩ := lower_let_isShared_inv hv h
        simp [lowerImpureCode, hty, hv, hl, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | unbox srcFv ch =>
        obtain ⟨srcId, sty, s', k', hty', hl, hk, rfl⟩ := lower_let_unbox_inv hv h
        by_cases hb : s'.bits ≤ 32 <;>
          simp [lowerImpureCode, hty', hv, hl, hb, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | reset sz srcFv ch =>
        obtain ⟨srcId, sty, rel, c1, k', hl, hr, hk, rfl⟩ := lower_let_reset_inv hv h
        simp [lowerImpureCode, hty, hv, hl, hr, S _ _ _ _ hk, bind, Except.bind] <;>
          simp [IngestCtx.allocTemp, IngestCtx.allocJpTemp, IngestCtx.allocVar]
      | reuse slotFv cinfo upd args pf =>
        obtain ⟨slotId, sty, ov, sv, ctx1, wrap, sets, c2, tagc, c3, k', hl, hc, hs, ht, hk, rfl⟩ :=
          lower_let_reuse_inv hv h
        simp [lowerImpureCode, hty, hv, hl, hc, hs, ht, S _ _ _ _ hk, bind, Except.bind] <;>
          simp [IngestCtx.allocTemp, IngestCtx.allocJpTemp, IngestCtx.allocVar]
      | ctor cinfo args pf =>
        cases hf : (cinfo.name == ``Bool.false)
        · cases ht : (cinfo.name == ``Bool.true)
          · cases hz : (cinfo.size == 0 && cinfo.usize == 0 && cinfo.ssize == 0)
            · obtain ⟨ov, sv, ctx1, wrap, k', hc, hk, rfl⟩ := lower_let_ctor_alloc_inv hv hf ht hz h
              simp [lowerImpureCode, hty, hv, hf, ht, hz, hc, S _ _ _ _ hk, bind, Except.bind] <;> rfl
            · obtain ⟨k', hk, rfl⟩ := lower_let_ctor_nullary_inv hv hf ht hz h
              simp [lowerImpureCode, hty, hv, hf, ht, hz, S _ _ _ _ hk, bind, Except.bind] <;> rfl
          · obtain ⟨k', hk, rfl⟩ := lower_let_ctor_true_inv hv hf ht h
            simp [lowerImpureCode, hty, hv, hf, ht, S _ _ _ _ hk, bind, Except.bind] <;> rfl
        · obtain ⟨k', hk, rfl⟩ := lower_let_ctor_false_inv hv hf h
          simp [lowerImpureCode, hty, hv, hf, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | fap fn args pf =>
        cases hm : matchScalarPrimOp? fn with
        | some p =>
          obtain ⟨op, opTy⟩ := p
          cases hb : (opTy == .scalar .i1)
          · obtain ⟨argIds, ctx1, wrap, k', hr, hk, rfl⟩ := lower_let_fap_prim_inv hv hm hb h
            simp [lowerImpureCode, hty, hv, hm, hb, hr, S _ _ _ _ hk, bind, Except.bind] <;> rfl
          · obtain ⟨argIds, ctx1, wrap, k', hr, hk, rfl⟩ := lower_let_fap_prim_i1_inv hv hm hb h
            simp [lowerImpureCode, hty, hv, hm, hb, hr, S _ _ _ _ hk, bind, Except.bind] <;> rfl
        | none =>
          cases hc : ctx.lookupCallee? fn with
          | some info =>
            cases hn : (info.arity == 0 && !info.isExtern)
            · obtain ⟨dT, argIds, ctx1, wrap, k', hty', hr, hk, rfl⟩ := lower_let_fap_callee_inv hv hm hc hn h
              simp [lowerImpureCode, hty', hv, hm, hc, hn, hr, S _ _ _ _ hk, bind, Except.bind] <;> rfl
            · obtain ⟨dT, k', hty', hk, rfl⟩ := lower_let_fap_const_inv hv hm hc hn h
              obtain ⟨argIds, ctx1, wrap, hr⟩ : ∃ argIds ctx1 wrap,
                  resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) := by
                simp only [lowerImpureCode] at h
                obtain ⟨_, _, h⟩ := bind_ok.1 h
                rw [hv] at h
                obtain ⟨⟨a, b, w⟩, hr, -⟩ := bind_ok.1 h
                exact ⟨a, b, w, hr⟩
              simp [lowerImpureCode, hty', hv, hm, hc, hn, hr, S _ _ _ _ hk, bind, Except.bind] <;> rfl
          | none =>
            obtain ⟨rtArgIds, k', hrt, hcase⟩ := lower_let_fap_shim_inv hv hm hc h
            obtain ⟨argIds, ctx1, wrap, hr⟩ : ∃ argIds ctx1 wrap,
                resolveArgs ctx args.toList = .ok (argIds, ctx1, wrap) := by
              simp only [lowerImpureCode] at h
              obtain ⟨_, _, h⟩ := bind_ok.1 h
              rw [hv] at h
              obtain ⟨⟨a, b, w⟩, hr, -⟩ := bind_ok.1 h
              exact ⟨a, b, w, hr⟩
            rcases hcase with ⟨shimSym, shimRetTy, hs, hk, rfl⟩ | ⟨dT, argIds', ctx1', wrap', hs, hty', hr', hk, rfl⟩
            · simp [lowerImpureCode, hty, hv, hm, hc, hr, hrt, hs, S _ _ _ _ hk, bind, Except.bind] <;> rfl
            · simp [lowerImpureCode, hty', hv, hm, hc, hr', hrt, hs, S _ _ _ _ hk, bind, Except.bind] <;> rfl
      | box bx srcFv pf =>
        simp only [lowerImpureCode] at h ⊢
        obtain ⟨dT, hty', h⟩ := bind_ok.1 h
        rw [hty']
        refine bind_ok.2 ⟨dT, rfl, ?_⟩
        rw [hv] at h ⊢
        simp only at h ⊢
        split at h
        · rename_i srcId srcTy hl

          split at h
          all_goals (try split at h)
          all_goals first
            | (simp [bind, Except.bind] at h; done)
            | (obtain ⟨sTy, hs, h⟩ := bind_ok.1 h
               obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
               have hk2 := S _ _ _ _ hk
               simp_all [bind, Except.bind])
        · simp at h
      | pap fn args pf =>
        simp only [lowerImpureCode] at h ⊢
        obtain ⟨dT, hty', h⟩ := bind_ok.1 h
        rw [hty']
        refine bind_ok.2 ⟨dT, rfl, ?_⟩
        rw [hv] at h ⊢
        simp only at h ⊢
        split at h
        · split at h
          · simp at h
          · obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
            obtain ⟨⟨k', c6⟩, hk, h⟩ := bind_ok.1 h
            have hk2 := S _ _ _ _ hk
            simp_all [bind, Except.bind]
        · simp at h
      | fvar fv args =>
        simp only [lowerImpureCode] at h ⊢
        obtain ⟨dT, hty', h⟩ := bind_ok.1 h
        rw [hty']
        refine bind_ok.2 ⟨dT, rfl, ?_⟩
        rw [hv] at h ⊢
        simp only at h ⊢
        split at h
        · split at h
          · obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
            have hk2 := S _ _ _ _ hk
            simp_all [bind, Except.bind]
          · split at h
            · simp at h
            · split at h
              · simp at h
              · obtain ⟨⟨argIds, ctx1, wrap⟩, hr, h⟩ := bind_ok.1 h
                obtain ⟨⟨k', c2⟩, hk, h⟩ := bind_ok.1 h
                have hk2 := S _ _ _ _ hk
                simp_all [bind, Except.bind]
        · simp at h
/-- Fuel monotonicity: any larger fuel gives the same successful lowering. -/
theorem lower_mono {n m : Nat} (hnm : n ≤ m) {ctx : IngestCtx} {code : Lean.Compiler.LCNF.Code .impure}
    {c : LNIR0.Code} {ctx' : IngestCtx} (h : lowerImpureCode n ctx code = .ok (c, ctx')) :
    lowerImpureCode m ctx code = .ok (c, ctx') := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact lower_succ _ _ _ _ _ ih

end LeanNative.Proofs.Ingest
