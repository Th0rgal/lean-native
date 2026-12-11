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

end LeanNative.Proofs.Ingest
