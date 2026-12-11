import LeanNative.Proofs.Ingest.IngestSimHeapReset

/-!
# Track C (stream C3): dead-token agreement (`IngestSimHeapShared`)

`VarAgreeEx ctx S ρ env`-level facts (agreement outside a list `S` of dead reset tokens), used by
C4's `SimIHP` interface (`IngestUnfoldIH`). With the faithful `reset` lowering (`IngestSimReset`) the
token's `LNIR0` variable holds exactly `LCNFEval`'s token value, so the `reset`/`reuse` cases need
`S = []` only.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs

/-- The `P := True` instance of `HeapIH` with dead tokens `S` (see `IngestUnfoldIH.simIHP_true_ex`). -/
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

end LeanNative.Proofs.Ingest
