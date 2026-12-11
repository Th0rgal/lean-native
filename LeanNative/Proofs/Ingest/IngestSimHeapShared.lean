import LeanNative.Proofs.Ingest.IngestSimHeapReset

/-!
# Track C (stream C3): shared `reset` cases for `ingest_sound` (`IngestSimHeapShared`)

On a *shared* cell `LCNFEval.resetShared` decrements `y` and binds the token to `.imm 0`, while ingest's
copy binds the token's `LNIR0` variable to `.ptr a`. The heaps agree again after the consumer
(`reuseAlloc` / `dec`), but the dead token's values differ, so these steps are stated against
`VarAgreeEx ctx S ρ env`: agreement on every variable outside the dead-token list `S` (`inFragAux`'s
`toks`: a token is only mentioned by its `reuse`/`dec`). With `S = []` it is `VarAgree`
(`varAgreeEx_nil`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs

/-- Agreement on every LCNF variable outside the dead reset tokens `S`. -/
def VarAgreeEx (ctx : IngestCtx) (S : List FVarId) (ρ : LEnv) (env : VarEnv) : Prop :=
  ∀ fv v, fv ∉ S → ρ.lookup? fv = some v → ∃ vid ty, ctx.lookupVar? fv = some (vid, ty) ∧ env.lookup? vid = some v

theorem varAgreeEx_nil {ctx : IngestCtx} {ρ : LEnv} {env : VarEnv} :
    VarAgreeEx ctx [] ρ env ↔ VarAgree ctx ρ env :=
  ⟨fun h fv v hρ => h fv v (List.not_mem_nil) hρ, fun h fv v _ hρ => h fv v hρ⟩

/-- The induction hypothesis of a `sim_sl` generalised to dead tokens `S`. -/
def SimIHEx (progN : ProgEnv) (jpsN : JPEnv) (S : List FVarId) (ρ : LEnv) (h : Heap)
    (k : Lean.Compiler.LCNF.Code .impure) (Q : Val → Heap → Prop) : Prop :=
  ∀ (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv),
    lowerImpureCode n ctx k = .ok (c, ctx') → CtxWF ctx → VarAgreeEx ctx S ρ env →
    OmniEval progN env jpsN h c Q

/-- Binding a new token: agreement outside `tok :: S` (the token's own values may differ). -/
theorem VarAgreeEx.bindTok {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) (hw : CtxWF ctx) (tok : FVarId) (ty : LNIRType) (v w : Val) :
    VarAgreeEx (ctx.allocVar tok ty).2 (tok :: S) (ρ.bind tok v) (env.bind ctx.nextVar w) := by
  intro fv u hS hρ
  have hne : fv ≠ tok := fun e => hS (e ▸ List.mem_cons_self ..)
  have hS' : fv ∉ S := fun m => hS (List.mem_cons_of_mem _ m)
  rw [lenv_lookup_bind_ne ρ v hne] at hρ
  obtain ⟨vid, ty', hl, he⟩ := hA fv u hS' hρ
  refine ⟨vid, ty', by rw [lookupVar_allocVar_ne ctx ty hne]; exact hl, ?_⟩
  rw [venv_lookup_bind_ne env w (Nat.ne_of_lt (hw.1 _ (lookupVar_mem hl)))]
  exact he

theorem VarAgreeEx.lookup {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) {fv : FVarId} {v : Val} {vid : VarId} {ty : LNIRType} (hS : fv ∉ S)
    (hρ : ρ.lookup? fv = some v) (hl : ctx.lookupVar? fv = some (vid, ty)) : env.lookup? vid = some v := by
  obtain ⟨vid', ty', hl', he⟩ := hA fv v hS hρ
  rw [hl] at hl'; cases hl'; exact he

/-- **Adjacent shared `reset` / `dec t 1`** (`resetShared`, then `dec` of the `.imm 0` token; the rule's `o.rc ≠ 1` is not needed):
    `LNIR0` decrements the source once through the copied token. -/
theorem simH_resetDecShared {progN : ProgEnv} {jpsN : JPEnv} {S : List FVarId} {ρ : LEnv} {h h1 h2 : Heap}
    {dR : Lean.Compiler.LCNF.LetDecl .impure} {nR : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {chk : Bool} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hvR : dR.value = .reset nR y) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hd1 : heapRcDec h (.ptr a) 1 = some h1)
    (hd2 : heapRcDec h1 (.imm 0) 1 = some h2)
    (ih : SimIHEx progN jpsN (dR.fvarId :: S) (ρ.bind dR.fvarId (.imm 0)) h2 k Q)
    (hyS : y ∉ S)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let dR (.dec dR.fvarId 1 chk false none k)) = .ok (cd, ctx'))
    (hw : CtxWF ctx) (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h cd Q := by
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
  exact ih n _ _ _ _ hk (recordReset_wf (allocVar_wf hw _ _) _ _) (hA.bindTok hw _ _ _ _)

/-! ## Shared `reset` / `reuse` (`resetShared` then `reuseAlloc`) -/

local instance : LawfulBEq FVarId where
  eq_of_beq h := fvarId_beq_iff.1 h
  rfl := fvarId_beq_self _

/-- `ρ` without the dead tokens `S`. -/
def dropToks (S : List FVarId) (ρ : LEnv) : LEnv := ρ.filter (fun p => !S.contains p.1)

theorem lookup_dropToks {S : List FVarId} {fv : FVarId} (hS : fv ∉ S) :
    ∀ (ρ : LEnv), (dropToks S ρ).lookup? fv = ρ.lookup? fv
  | [] => rfl
  | p :: ρ => by
    have ih := lookup_dropToks hS ρ
    unfold dropToks LEnv.lookup? at ih ⊢
    by_cases hp : p.1 ∈ S
    · have hne : (p.1 == fv) = false := by
        cases e : (p.1 == fv)
        · rfl
        · exfalso; rw [fvarId_beq_iff.1 e] at hp; exact hS hp
      rw [List.filter_cons_of_neg (by simpa using hp), ih, List.find?_cons_of_neg (by simp [hne])]
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      cases hb : (p.1 == fv)
      · rw [List.find?_cons_of_neg (by simp [hb]), List.find?_cons_of_neg (by simp [hb]), ih]
      · rw [List.find?_cons_of_pos (by simp [hb]), List.find?_cons_of_pos (by simp [hb])]

theorem lookup_dropToks_mem {S : List FVarId} {fv : FVarId} (hS : fv ∈ S) :
    ∀ (ρ : LEnv), (dropToks S ρ).lookup? fv = none
  | [] => rfl
  | p :: ρ => by
    have ih := lookup_dropToks_mem hS ρ
    unfold dropToks LEnv.lookup? at ih ⊢
    by_cases hp : p.1 ∈ S
    · rw [List.filter_cons_of_neg (by simpa using hp), ih]
    · have hne : (p.1 == fv) = false := by
        cases e : (p.1 == fv)
        · rfl
        · exfalso; rw [fvarId_beq_iff.1 e] at hp; exact hp hS
      rw [List.filter_cons_of_pos (by simpa using hp), List.find?_cons_of_neg (by simp [hne]), ih]

theorem VarAgreeEx.toDrop {ctx : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv}
    (hA : VarAgreeEx ctx S ρ env) : VarAgree ctx (dropToks S ρ) env := by
  intro fv v hρ
  by_cases hS : fv ∈ S
  · rw [lookup_dropToks_mem hS] at hρ; cases hρ
  · rw [lookup_dropToks hS] at hρ; exact hA fv v hS hρ

theorem VarAgreeEx.of_lookup_eq {ctx : IngestCtx} {S : List FVarId} {ρ ρ' : LEnv} {env : VarEnv}
    (hA : VarAgree ctx ρ' env) (he : ∀ fv, fv ∉ S → ρ.lookup? fv = ρ'.lookup? fv) :
    VarAgreeEx ctx S ρ env := fun fv v hS hρ => hA fv v (by rw [← he fv hS]; exact hρ)

theorem mapM_argVal_congr {ρ ρ' : LEnv} :
    ∀ (l : List (Lean.Compiler.LCNF.Arg .impure)), (∀ a ∈ l, argVal ρ a = argVal ρ' a) →
      l.mapM (argVal ρ) = l.mapM (argVal ρ')
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_argVal_congr l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- **Adjacent shared `reset` / `reuse`**: `LNIR0`'s `heapReuse` on the shared cell is `heapRcDec`
    then `heapAlloc`, as `resetShared` then `reuseAlloc`. The `reuse` arguments are not tokens. -/
theorem simH_resetReuseShared {progN : ProgEnv} {jpsN : JPEnv} {S : List FVarId} {ρ : LEnv}
    {h h1 h2 : Heap} {dR dU : Lean.Compiler.LCNF.LetDecl .impure} {nR : Nat} {y : FVarId} {a : Addr}
    {o : HeapObj} {c : Lean.Compiler.LCNF.CtorInfo} {u : Bool} {args : Array (Lean.Compiler.LCNF.Arg .impure)}
    {vs : List Val} {v : Val} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    -- `resetShared`
    (hvR : dR.value = .reset nR y) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hrc : o.rc ≠ 1) (hd1 : heapRcDec h (.ptr a) 1 = some h1)
    -- `reuseAlloc`
    (hvU : dU.value = .reuse dR.fvarId c u args)
    (hvs : argVals (ρ.bind dR.fvarId (.imm 0)) args = some vs) (hlen : vs.length = c.size)
    (hal : heapAlloc h1 c.cidx vs (ctorScalarArea c) = some (v, h2))
    (ih : SimIHEx progN jpsN (dR.fvarId :: S) ((ρ.bind dR.fvarId (.imm 0)).bind dU.fvarId v) h2 k Q)
    -- static (`inFragAux`'s `tokFree` / `argsTokFree`)
    (hyS : y ∉ S) (hargs : ∀ fv, Lean.Compiler.LCNF.Arg.fvar fv ∈ args.toList → fv ∉ dR.fvarId :: S)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let dR (.let dU k)) = .ok (cd, ctx')) (hw : CtxWF ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨srcId, sty, k1, hlk, hk1, rfl⟩ := lower_let_reset_inv hvR hl
  cases n with
  | zero => exact absurd hk1 (lower_zero _ _ _)
  | succ n =>
  obtain ⟨slotId, ov, sv, ctx1, wrap, k', hslot, hc, hk, rfl⟩ := lower_let_reuse_inv hvU hk1
  have hslot' : slotId = srcId := by
    simp [IngestCtx.lookupResetSlot?, IngestCtx.recordReset] at hslot
    exact hslot.symm
  subst hslot'
  have hsrc : env.lookup? slotId = some (.ptr a) := hA.lookup hyS hy hlk
  have hslt : slotId < ctx.nextVar := hw.1 _ (lookupVar_mem hlk)
  have hwfa : valWellFormed h (.ptr a) = true := by simp [valWellFormed, Heap.isLive, ha]
  refine .letOp (argVals := [.ptr a]) (v := .ptr a) (by simp [hsrc]) (by simp [evalPrimOp, hwfa]) ?_
  have hwR : CtxWF ((ctx.allocVar dR.fvarId .obj).2.recordReset dR.fvarId slotId) :=
    recordReset_wf (allocVar_wf hw _ _) _ _
  have hAR : VarAgreeEx ((ctx.allocVar dR.fvarId .obj).2.recordReset dR.fvarId slotId) (dR.fvarId :: S)
      (ρ.bind dR.fvarId (.imm 0)) (env.bind ctx.nextVar (.ptr a)) := hA.bindTok hw _ _ _ _
  have hvs' : argVals (dropToks (dR.fvarId :: S) (ρ.bind dR.fvarId (.imm 0))) args = some vs := by
    rw [← hvs]; unfold argVals
    refine mapM_argVal_congr _ (fun b hb => ?_)
    cases b with
    | fvar fv => exact lookup_dropToks (hargs fv hb) _
    | _ => rfl
  have hw1 : CtxWF ctx1 := (ctorFields_bump hc).wf hwR
  have hR : heapReuse h (.ptr a) c.cidx vs (ctorScalarArea c) = some (v, h2) := by
    simp [heapReuse, ha, hrc, hd1, hal]
  refine ctorFields_sim hc hwR hAR.toDrop hvs' hlen (fun env1 hA1 hF hm hsc' => ?_)
  have hslot1 : env1.lookup? slotId = some (.ptr a) := by
    rw [hF slotId (Nat.lt_succ_of_lt hslt), venv_lookup_bind_ne _ _ (Nat.ne_of_lt hslt), hsrc]
  refine .reuse hslot1 hm hsc' hR (ih n _ _ _ _ hk (allocVar_wf hw1 _ _) ?_)
  refine VarAgreeEx.of_lookup_eq (hA1.bind hw1 dU.fvarId .obj v) (fun fv hS => ?_)
  by_cases he : fv = dU.fvarId
  · subst he; rw [lenv_lookup_bind_self, lenv_lookup_bind_self]
  · rw [lenv_lookup_bind_ne _ _ he, lenv_lookup_bind_ne _ _ he, lookup_dropToks hS]

end LeanNative.Proofs.Ingest
