import LeanNative.Proofs.Ingest.IngestRel

/-!
# Track C: parameter binding after world-token erasure (`IngestRelParams`)

`bindParams` (ingest) allocates one fresh `VarId` per LCNF parameter, keeps only the non-world
ones as `LNIR0` parameters, and binds world tokens through a `letLit _ .unit .unit` prefix.
`bindParams_varRel`: binding the kept parameters to `eraseWorld ps vs` establishes `VarRel` between
the LCNF entry environment (`LCNFEval.bindL?`) and the `LNIR0` one, and keeps the table fresh.
-/

namespace LeanNative.Proofs.Ingest

open Lean
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Semantics

/-- An `lcVoid` parameter (`LCNFEval.isVoidType`) is classified `.unit` by ingest. -/
theorem classify_of_isVoidType : ∀ {e : Lean.Expr}, LCNFImpure.isVoidType e = true →
    classifyImpureType? e = .ok .unit
  | .const n us, h => by
    simp only [LCNFImpure.isVoidType, beq_iff_eq] at h
    subst h
    rfl
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .app _ _, h | .lam _ _ _ _, h
  | .forallE _ _ _ _, h | .letE _ _ _ _ _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by
    simp [LCNFImpure.isVoidType] at h

/-- All table ids are below `n` (ingest's `nextVar`). -/
def VarsBelow (vars : List (FVarId × VarId × LNIRType)) (n : VarId) : Prop := ∀ e ∈ vars, e.2.1 < n

/-- Binding a variable whose every table entry is a world token keeps `VarRel`
    (ingest's `letLit vid .unit .unit` prefix for `lcVoid` parameters). -/
theorem varRel_bind_unitEntry {vars : List (FVarId × VarId × LNIRType)} {ρ : List (FVarId × Val)}
    {env : VarEnv} (hR : VarRel vars ρ env) {vid : VarId}
    (hu : ∀ e ∈ vars, e.2.1 = vid → e.2.2 = .unit) (v : Val) :
    VarRel vars ρ (env.bind vid v) := by
  intro fv' vid' ty' hl hty
  obtain ⟨k, hk⟩ := varsLookup_mem hl
  have hne : vid' ≠ vid := fun e => hty (hu _ hk e)
  rw [lookup_bind_ne env v hne]
  exact hR fv' vid' ty' hl hty

/-- The fold inside `bindParams`, generalized over its accumulator. -/
theorem bindParams_fold : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure))
    (acc : List LNIR0.Param) (c : IngestCtx) (w : Code → Code)
    (lps : List LNIR0.Param) (c' : IngestCtx) (w' : Code → Code),
    ps.foldlM (init := (acc, c, w)) (fun (x : List LNIR0.Param × IngestCtx × (Code → Code)) p =>
      match x with
      | (acc, c, wrap) => do
        let ty ← classifyImpureType? p.type
        let (vid, c') := c.allocVar p.fvarId ty
        if ty == LNIRType.unit then
          (Except.ok (acc, c', fun k => wrap (Code.letLit vid LNIRType.unit Lit.unit k)) :
            Except String (List LNIR0.Param × IngestCtx × (Code → Code)))
        else
          let lp : LNIR0.Param := { id := vid, name := p.binderName.toString, ty := ty, borrow := p.borrow }
          .ok (acc ++ [lp], c', wrap)) = .ok (lps, c', w') →
    ∀ (vs : List Val) (ρ : LCNFImpure.LEnv) (env : VarEnv),
      vs.length = ps.length → VarRel c.vars ρ env → VarsBelow c.vars c.nextVar →
      ∃ newPs, lps = acc ++ newPs ∧ c.nextVar ≤ c'.nextVar ∧ VarsBelow c'.vars c'.nextVar ∧
        (∀ lp ∈ newPs, c.nextVar ≤ lp.id) ∧
        ∃ env' ρ', bindParamList newPs (eraseWorld ps vs) env = some env' ∧
          LCNFImpure.bindL? ps vs ρ = some ρ' ∧ VarRel c'.vars ρ' env'
  | [], acc, c, w, lps, c', w', h, vs, ρ, env, hlen, hR, hB => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    match vs, hlen with
    | [], _ =>
      exact ⟨[], by simp, Nat.le_refl _, hB, by simp, env, ρ, by simp [eraseWorld, bindParamList],
        by simp [LCNFImpure.bindL?], hR⟩
  | p :: ps, acc, c, w, lps, c', w', h, vs, ρ, env, hlen, hR, hB => by
    match vs, hlen with
    | v :: vs, hlen =>
    simp only [List.foldlM] at h
    cases hty : classifyImpureType? p.type with
    | error e => simp [hty, bind, Except.bind] at h
    | ok ty =>
      simp only [hty, bind, Except.bind] at h
      have hfresh : VarFresh c.vars c.nextVar := varFresh_of_lt hB
      have hB1 : VarsBelow ((p.fvarId, c.nextVar, ty) :: c.vars) (c.nextVar + 1) :=
        varFresh_cons hB (Nat.lt_succ_self _)
      by_cases hu : ty = .unit
      · subst hu
        simp only [IngestCtx.allocVar, show (LNIRType.unit == LNIRType.unit) = true from rfl,
          ite_true] at h
        have hR1 : VarRel ((p.fvarId, c.nextVar, .unit) :: c.vars)
            (LCNFImpure.LEnv.bind ρ p.fvarId (if LCNFImpure.isVoidType p.type then .unit else v)) env :=
          varRel_bind_unit hR _
        obtain ⟨newPs, hl, hle, hB', hids, env', ρ', hb, hρ, hR'⟩ :=
          bindParams_fold ps acc _ _ lps c' w' h vs _ env (by simpa using hlen) hR1 hB1
        have hw : isWorldParam p = true := by simp [isWorldParam, hty]
        have hle' : c.nextVar + 1 ≤ c'.nextVar := hle
        refine ⟨newPs, hl, Nat.le_of_succ_le hle', hB',
          fun lp hlp => by exact Nat.le_of_succ_le (hids lp hlp), env', ρ', ?_, ?_, hR'⟩
        · simpa [eraseWorld, hw] using hb
        · simpa [LCNFImpure.bindL?] using hρ
      · have hne : (ty == .unit) = false := by
          revert hu; cases ty <;> intro hu <;> first | rfl | exact absurd rfl hu
        simp only [IngestCtx.allocVar, hne, Bool.false_eq_true, ite_false] at h
        have hvoid : LCNFImpure.isVoidType p.type = false := by
          cases hv : LCNFImpure.isVoidType p.type with
          | false => rfl
          | true => rw [classify_of_isVoidType hv] at hty; cases hty; exact absurd rfl hu
        have hR1 : VarRel ((p.fvarId, c.nextVar, ty) :: c.vars)
            (LCNFImpure.LEnv.bind ρ p.fvarId (if LCNFImpure.isVoidType p.type then .unit else v))
            (env.bind c.nextVar v) := by
          rw [hvoid]; exact varRel_bind hR hfresh v
        obtain ⟨newPs, hl, hle, hB', hids, env', ρ', hb, hρ, hR'⟩ :=
          bindParams_fold ps _ _ _ lps c' w' h vs _ _ (by simpa using hlen) hR1 hB1
        have hw : isWorldParam p = false := by
          simp only [isWorldParam, hty]; revert hu; cases ty <;> intro hu <;> first | rfl | exact absurd rfl hu
        refine ⟨{ id := c.nextVar, name := p.binderName.toString, ty := ty, borrow := p.borrow } :: newPs,
          by simp [hl], Nat.le_of_succ_le hle, hB', ?_, env', ρ', ?_, ?_, hR'⟩
        · intro lp hlp
          rcases List.mem_cons.mp hlp with rfl | hlp
          · exact Nat.le_refl _
          · exact Nat.le_of_succ_le (hids lp hlp)
        · simpa [eraseWorld, hw, bindParamList] using hb
        · simpa [LCNFImpure.bindL?] using hρ

/-- `bindParams` binds the kept parameters to `eraseWorld ps vs` and establishes `VarRel`. -/
theorem bindParams_varRel {ctx ctx' : IngestCtx} {ps : List (Lean.Compiler.LCNF.Param .impure)}
    {lps : List LNIR0.Param} {wrap : Code → Code}
    (h : bindParams ctx ps = .ok (lps, ctx', wrap)) (vs : List Val) (ρ : LCNFImpure.LEnv)
    (env : VarEnv) (hlen : vs.length = ps.length) (hR : VarRel ctx.vars ρ env)
    (hB : VarsBelow ctx.vars ctx.nextVar) :
    ctx.nextVar ≤ ctx'.nextVar ∧ VarsBelow ctx'.vars ctx'.nextVar ∧
      ∃ env' ρ', bindParamList lps (eraseWorld ps vs) env = some env' ∧
        LCNFImpure.bindL? ps vs ρ = some ρ' ∧ VarRel ctx'.vars ρ' env' := by
  obtain ⟨newPs, hl, hle, hB', _, env', ρ', hb, hρ, hR'⟩ :=
    bindParams_fold ps [] ctx id lps ctx' wrap h vs ρ env hlen hR hB
  simp only [List.nil_append] at hl
  subst hl
  exact ⟨hle, hB', env', ρ', hb, hρ, hR'⟩

end LeanNative.Proofs.Ingest
