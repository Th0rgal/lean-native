import LeanNative.Plugins.CertifiedRewrite
import LeanNative.Plugins.Loader
import LeanNative.Transform.CodeRewriteCert
import LeanNative.Proofs.H3.RcPairCancelSoundness

/-!
# Phase 5 Lane 5: Certified Hot Plugin 1 — `ConLeche.Level.isEquiv` (Tier B)

Models the hot `ConLeche.Level.isEquiv` kernel function (`lp_con_x2dleche_ConLeche_Level_isEquiv`,
identified with 2 `pairCancel` RC sites in `benchmarks/h3_5_code_rewrite.json`):
- **`levelIsEquivDecl` / `levelIsEquivOrig`**: borrows both `Level` objects with balanced
  `incRef`/`decRef` pairs around a structural scalar-field comparison, returning `true` on match
  or calling `ConLeche.Level.isEquivSlow` (normalized-level fallback) on mismatch.
- **`levelIsEquivPlugin` (Tier B)**: installs a read-only structural-equality fast-path guard
  (`ctorGetScalar 0 0 == ctorGetScalar 1 0`) that short-circuits directly to `true` with **zero**
  `incRef`/`decRef` traffic and **zero** slow-path allocation, falling back verbatim to
  `levelIsEquivOrig` when the guard evaluates to `false`.
- **`levelIsEquiv_plugin_sound`**: kernel-checked `CodeRefinesRc` proof composing
  `replayCodeCertRc_sound` (cancelling both RC pairs via Rule 3 `pairCancel`) with exact
  branch equivalence and `evalCode_bind_not_uses` fallback preservation (`0 sorryAx`,
  `0 ofReduceBool`).
-/

namespace LeanNative.Plugins.Hot.LevelIsEquiv

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs
open LeanNative.Proofs.H3.HeapRcEquiv
open LeanNative.Proofs.H3.RcPairCancelSoundness
open LeanNative.Transform.CodeRewriteCert
open LeanNative.Plugins

/-- Original lowered LNIR body of `ConLeche.Level.isEquiv` (with 2 balanced RC pairs). -/
def levelIsEquivOrig : LNIRCode :=
  .incRef 0 1
    (.incRef 1 1
      (.letBind 2 .i64 (.ctorGetScalar 0 0 .i64)
        (.letBind 3 .i64 (.ctorGetScalar 1 0 .i64)
          (.letBind 4 .i1 (.scalar (.binOp .eq (.var 2) (.var 3)))
            (.decRef 1 1
              (.decRef 0 1
                (.ite 4
                  (.letBind 5 .i1 (.scalar (.constBool true)) (.ret 5))
                  (.letBind 6 .i1 (.call "ConLeche.Level.isEquivSlow" [0, 1] .i1 false) (.ret 6)))))))))

/-- Full `LNIRDecl` for `ConLeche.Level.isEquiv`. -/
def levelIsEquivDecl : LNIRDecl :=
  { name := "ConLeche.Level.isEquiv"
    params := [{ id := 0, name := "l1", ty := .objPtr }, { id := 1, name := "l2", ty := .objPtr }]
    retTy := .i1
    body := levelIsEquivOrig }

/-- Intermediate RC-elided body produced by replaying Rule 3 (`pairCancel`) twice. -/
def levelIsEquivNoRc : LNIRCode :=
  .letBind 2 .i64 (.ctorGetScalar 0 0 .i64)
    (.letBind 3 .i64 (.ctorGetScalar 1 0 .i64)
      (.letBind 4 .i1 (.scalar (.binOp .eq (.var 2) (.var 3)))
        (.ite 4
          (.letBind 5 .i1 (.scalar (.constBool true)) (.ret 5))
          (.letBind 6 .i1 (.call "ConLeche.Level.isEquivSlow" [0, 1] .i1 false) (.ret 6)))))

/-- Two-step `CodeRewriteCert` cancelling both `incRef`/`decRef` pairs in `levelIsEquivOrig`. -/
def levelIsEquivRcCert : CodeRewriteCert :=
  [([0], 3), ([], 3)]

/-- Fast-path guard variable (fresh in `levelIsEquivOrig`). -/
def levelIsEquivGuard : VarId := 12

/-- Read-only structural equality guard preamble (zero RC traffic, zero allocation). -/
def levelIsEquivGuardPre (k : LNIRCode) : LNIRCode :=
  .letBind 10 .i64 (.ctorGetScalar 0 0 .i64)
    (.letBind 11 .i64 (.ctorGetScalar 1 0 .i64)
      (.letBind 12 .i1 (.scalar (.binOp .eq (.var 10) (.var 11))) k))

/-- Fast-path replacement when structural equality holds: immediately return `true`. -/
def levelIsEquivRepl : LNIRCode :=
  .letBind 5 .i1 (.scalar (.constBool true)) (.ret 5)

/-- Certificate replay witness: replaying `levelIsEquivRcCert` yields `levelIsEquivNoRc`. -/
theorem levelIsEquiv_rcCert_replays :
    replayCodeCertRc verifiedCodeRuleCatalogRc levelIsEquivRcCert levelIsEquivOrig =
      some levelIsEquivNoRc :=
  rfl

/-- Step 1 soundness: eliminating both RC pairs in `levelIsEquivOrig` refines under `CodeRefinesRc`. -/
theorem levelIsEquiv_noRc_refines :
    CodeRefinesRc levelIsEquivOrig levelIsEquivNoRc :=
  replayCodeCertRc_sound verifiedCodeRuleCatalogRc levelIsEquivRcCert
    levelIsEquivOrig levelIsEquivNoRc levelIsEquiv_rcCert_replays

private theorem levelIsEquiv_guardVar10_unused :
    codeUsesVar 10 levelIsEquivOrig = false := rfl

private theorem levelIsEquiv_guardVar11_unused :
    codeUsesVar 11 levelIsEquivOrig = false := rfl

private theorem levelIsEquiv_guardVar12_unused :
    codeUsesVar 12 levelIsEquivOrig = false := rfl

private theorem evalCtorGet_state_eq (env : VarEnv) (st : HeapState) (ctorVar : VarId)
    (idx : Nat) (isObj : Bool) (v : Val) (st' : HeapState)
    (h : evalCtorGet env st ctorVar idx isObj = .ok (v, st')) : st' = st := by
  unfold evalCtorGet at h
  cases hEnv : env ctorVar with
  | none => simp [hEnv] at h
  | some w =>
    cases w with
    | objPtr oid =>
      simp only [hEnv] at h
      cases hLive : st.liveHeapObj oid with
      | error _ => simp [hLive, Except.bind] at h
      | ok obj =>
        simp only [hLive, Except.bind] at h
        cases hGet : (if isObj then obj.objFields else obj.scalarFields)[idx]? with
        | none => simp [hGet] at h
        | some fv =>
          simp only [hGet, Except.ok.injEq, Prod.mk.injEq] at h
          exact h.2.symm
    | tuple ts =>
      cases ts with
      | nil => simp [hEnv] at h
      | cons _ vals =>
        simp only [hEnv] at h
        cases hGet : vals[idx]? with
        | none => simp [hGet] at h
        | some fv =>
          simp only [hGet, Except.ok.injEq, Prod.mk.injEq] at h
          exact h.2.symm
    | _ => simp [hEnv] at h

/-- Core Tier B soundness theorem for `ConLeche.Level.isEquiv`:
    `levelIsEquivGuardPre (.ite 12 levelIsEquivRepl levelIsEquivOrig)` refines
    `levelIsEquivOrig` modulo `HeapRcSim` (`CodeRefinesRc`). -/
theorem levelIsEquiv_plugin_sound :
    CodeRefinesRc levelIsEquivOrig
      (levelIsEquivGuardPre (.ite levelIsEquivGuard levelIsEquivRepl levelIsEquivOrig)) := by
  intro fuel env st1 st2 val st1' hSim hOrig
  obtain ⟨st2', hNoRc, hSim'⟩ :=
    levelIsEquiv_noRc_refines fuel env st1 st2 val st1' hSim hOrig
  have hNoRc' := hNoRc
  simp only [levelIsEquivNoRc, evalCode, evalExpr] at hNoRc'
  cases h0 : evalCtorGet env st2 0 0 false with
  | error e => rw [h0] at hNoRc'; contradiction
  | ok p0 =>
    rcases p0 with ⟨v0, stA⟩
    rw [h0] at hNoRc'
    dsimp only at hNoRc'
    have hstA : stA = st2 := evalCtorGet_state_eq env st2 0 0 false v0 stA h0
    subst stA
    have h1Env : evalCtorGet (env.bind 2 v0) st2 1 0 false = evalCtorGet env st2 1 0 false := by
      unfold evalCtorGet
      rw [VarEnv.bind_ne env 2 1 v0 (by decide)]
    rw [h1Env] at hNoRc'
    cases h1 : evalCtorGet env st2 1 0 false with
    | error e => rw [h1] at hNoRc'; contradiction
    | ok p1 =>
      rcases p1 with ⟨v1, stB⟩
      rw [h1] at hNoRc'
      dsimp only at hNoRc'
      have hstB : stB = st2 := evalCtorGet_state_eq env st2 1 0 false v1 stB h1
      subst stB
      have hEqLookup :
          evalScalarExpr ((env.bind 2 v0).bind 3 v1) (.binOp .eq (.var 2) (.var 3)) =
            evalBinOp .eq v0 v1 := by
        simp [evalScalarExpr]
      rw [hEqLookup] at hNoRc'
      cases hCmp : evalBinOp .eq v0 v1 with
      | error e => rw [hCmp] at hNoRc'; contradiction
      | ok vCmp =>
        rw [hCmp] at hNoRc'
        dsimp only at hNoRc'
        have hBool : ∃ b : Bool, vCmp = .bool b := by
          unfold evalBinOp at hCmp
          cases v0 <;> cases v1 <;> simp at hCmp
          · exact ⟨_, hCmp.symm⟩
          · exact ⟨_, hCmp.symm⟩
          · exact ⟨_, hCmp.symm⟩
        rcases hBool with ⟨b, rfl⟩
        have h1EnvG : evalCtorGet (env.bind 10 v0) st2 1 0 false = evalCtorGet env st2 1 0 false := by
          unfold evalCtorGet
          rw [VarEnv.bind_ne env 10 1 v0 (by decide)]
        have hEqLookupG :
            evalScalarExpr ((env.bind 10 v0).bind 11 v1) (.binOp .eq (.var 10) (.var 11)) =
              evalBinOp .eq v0 v1 := by
          simp [evalScalarExpr]
        simp only [levelIsEquivGuardPre, levelIsEquivGuard, evalCode, evalExpr,
          h0, h1EnvG, h1, hEqLookupG, hCmp, VarEnv.bind_self]
        cases b with
        | true =>
          simp only [VarEnv.bind_self, evalScalarExpr] at hNoRc'
          injection hNoRc' with hPair
          injection hPair with hVal hSt
          subst hVal
          subst hSt
          refine ⟨st2, ?_, hSim'⟩
          simp [levelIsEquivRepl, evalCode, evalExpr, evalScalarExpr]
        | false =>
          rw [evalCode_bind_not_uses fuel levelIsEquivOrig _ st2 12 (.bool false)
                levelIsEquiv_guardVar12_unused,
              evalCode_bind_not_uses fuel levelIsEquivOrig _ st2 11 v1
                levelIsEquiv_guardVar11_unused,
              evalCode_bind_not_uses fuel levelIsEquivOrig _ st2 10 v0
                levelIsEquiv_guardVar10_unused]
          exact evalCode_rcSim_congr fuel env st1 st2 levelIsEquivOrig val st1' hSim hOrig

/-- Certified Tier B plugin for `ConLeche.Level.isEquiv` bound to
    `(defaultCompilerEpoch, declStructuralHashU64 levelIsEquivDecl, defaultTargetTriple)`. -/
def levelIsEquivPlugin (epoch : String := defaultCompilerEpoch)
    (triple : String := defaultTargetTriple) : CertifiedRewrite where
  name := "hot:ConLeche.Level.isEquiv"
  binding := Binding.ofDecl epoch levelIsEquivDecl triple
  orig := levelIsEquivOrig
  repl := levelIsEquivRepl
  guard := levelIsEquivGuard
  guardPre := levelIsEquivGuardPre
  sound := levelIsEquiv_plugin_sound

/-- Admission witness: `Loader.admit` accepts `levelIsEquivPlugin` on `levelIsEquivDecl`
    under matching `(epoch, triple)`. -/
theorem levelIsEquiv_admit_accepts (epoch triple : String) :
    Loader.admit epoch triple (levelIsEquivPlugin epoch triple) levelIsEquivDecl =
      some { levelIsEquivDecl with body := (levelIsEquivPlugin epoch triple).guarded } := by
  simp only [Loader.admit, levelIsEquivPlugin, levelIsEquivDecl, Binding.ofDecl, ↓reduceIte,
    lnirCodeExactEq_refl]
  have hRefl : symbolicCodeRefines levelIsEquivOrig levelIsEquivOrig = true := by decide
  simp [hRefl]

end LeanNative.Plugins.Hot.LevelIsEquiv
