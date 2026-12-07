import LeanNative.Plugins.CertifiedRewrite
import LeanNative.Plugins.Loader

/-!
# Phase 5 Lane 5: Certified Hot Plugin 2 — `ConLeche.Level.isEquivList` (Tier A)

Models the hot `ConLeche.Level.isEquivList` kernel function
(`lp_con_x2dleche_ConLeche_Level_isEquivList`, identified in `benchmarks/h3_5_code_rewrite.json`):
- **`levelIsEquivListDecl` / `levelIsEquivListOrig`**: compares list lengths `lsLen == rsLen`,
  boxes `(lenEq, headEq)` into an intermediate `.mkTuple` carrier and projects both fields before
  branching to return `headEq` or `false`.
- **`levelIsEquivListRepl`**: unboxed scalar Bool fast path eliminating the `.mkTuple` allocation
  and both `.projTuple` projections, validated **in-kernel via `symbolicCodeRefines ... = true`
  by `decide`** (`0 ofReduceBool`, `0 sorryAx`).
- **`levelIsEquivListPlugin` (Tier A)**: constructed via `CertifiedRewrite.ofGuardedValidator`
  guarded by `lsLen == rsLen` (`guard := 10`), falling back verbatim to `levelIsEquivListOrig`
  when `lsLen ≠ rsLen`.
-/

namespace LeanNative.Plugins.Hot.LevelIsEquivList

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs
open LeanNative.Proofs.H3.HeapRcEquiv
open LeanNative.Plugins

/-- Original LNIR body of `ConLeche.Level.isEquivList` step: checks `lsLen == rsLen`,
    normalizes `headEq`, constructs an intermediate `(lenEq, headEq)` tuple carrier,
    projects both fields, and returns `headEq` when lengths match or `false` otherwise. -/
def levelIsEquivListOrig : LNIRCode :=
  .letBind 3 .i1 (.scalar (.binOp .eq (.var 0) (.var 1)))
    (.letBind 8 .i1 (.scalar (.binOp .eq (.var 2) (.constBool true)))
      (.letBind 4 (.tuple [.i1, .i1]) (.mkTuple [3, 8])
        (.letBind 5 .i1 (.projTuple 4 0)
          (.letBind 6 .i1 (.projTuple 4 1)
            (.ite 5
              (.ret 6)
              (.letBind 7 .i1 (.scalar (.constBool false)) (.ret 7)))))))

/-- Full `LNIRDecl` for `ConLeche.Level.isEquivList`. -/
def levelIsEquivListDecl : LNIRDecl :=
  { name := "ConLeche.Level.isEquivList"
    params := [{ id := 0, name := "lsLen", ty := .i64 },
               { id := 1, name := "rsLen", ty := .i64 },
               { id := 2, name := "headEq", ty := .i1 }]
    retTy := .i1
    body := levelIsEquivListOrig }

/-- Unboxed Bool replacement: eliminates `.mkTuple` allocation and both `.projTuple` loads. -/
def levelIsEquivListRepl : LNIRCode :=
  .letBind 3 .i1 (.scalar (.binOp .eq (.var 0) (.var 1)))
    (.letBind 8 .i1 (.scalar (.binOp .eq (.var 2) (.constBool true)))
      (.letBind 5 .i1 (.scalar (.var 3))
        (.letBind 6 .i1 (.scalar (.var 8))
          (.ite 5
            (.ret 6)
            (.letBind 7 .i1 (.scalar (.constBool false)) (.ret 7))))))

/-- Guard variable (`ls.length == rs.length`), fresh in both `orig` and `repl`. -/
def levelIsEquivListGuard : VarId := 10

/-- Guard scalar expression checking `lsLen == rsLen`. -/
def levelIsEquivListGuardExpr : ScalarExpr :=
  .binOp .eq (.var 0) (.var 1)

/-- Tier A in-kernel validation witness (`decide`, zero `ofReduceBool`/`ofReduceNat`). -/
theorem levelIsEquivList_symbolic_valid :
    symbolicCodeRefines levelIsEquivListOrig levelIsEquivListRepl = true := by
  decide

theorem levelIsEquivList_guard_fresh_orig :
    codeUsesVar levelIsEquivListGuard levelIsEquivListOrig = false := by
  decide

theorem levelIsEquivList_guard_fresh_repl :
    codeUsesVar levelIsEquivListGuard levelIsEquivListRepl = false := by
  decide

/-- Whenever `levelIsEquivListOrig` succeeds, its entry comparison `var 0 == var 1`
    necessarily evaluates to a `Bool`. -/
theorem levelIsEquivList_guard_total :
    ∀ fuel env st v st',
      evalCode fuel env st levelIsEquivListOrig = .ok (v, st') →
      ∃ b : Bool, evalScalarExpr env levelIsEquivListGuardExpr = .ok (.bool b) := by
  intro fuel env st v st' hOrig
  simp only [levelIsEquivListOrig, evalCode, evalExpr] at hOrig
  cases hEval : evalScalarExpr env (.binOp .eq (.var 0) (.var 1)) with
  | error e => rw [hEval] at hOrig; contradiction
  | ok val =>
    have hBool : ∃ b : Bool, val = .bool b := by
      simp only [evalScalarExpr] at hEval
      cases h0 : env 0 with
      | none => simp [h0] at hEval
      | some v0 =>
        cases h1 : env 1 with
        | none => simp [h0, h1] at hEval
        | some v1 =>
          simp only [h0, h1] at hEval
          unfold evalBinOp at hEval
          cases v0 <;> cases v1 <;> simp at hEval
          · exact ⟨_, hEval.symm⟩
          · exact ⟨_, hEval.symm⟩
          · exact ⟨_, hEval.symm⟩
    rcases hBool with ⟨b, rfl⟩
    exact ⟨b, hEval⟩

/-- Certified Tier A plugin for `ConLeche.Level.isEquivList` constructed via
    `CertifiedRewrite.ofGuardedValidator` (`symbolicCodeRefines ... = true` proved by `decide`). -/
def levelIsEquivListPlugin (epoch : String := defaultCompilerEpoch)
    (triple : String := defaultTargetTriple) : CertifiedRewrite :=
  CertifiedRewrite.ofGuardedValidator
    "hot:ConLeche.Level.isEquivList"
    (Binding.ofDecl epoch levelIsEquivListDecl triple)
    levelIsEquivListOrig
    levelIsEquivListRepl
    levelIsEquivListGuard
    levelIsEquivListGuardExpr
    levelIsEquivList_symbolic_valid
    levelIsEquivList_guard_fresh_orig
    levelIsEquivList_guard_fresh_repl
    levelIsEquivList_guard_total

/-- Kernel soundness theorem for `ConLeche.Level.isEquivList` (Tier A). -/
theorem levelIsEquivList_plugin_sound (epoch triple : String) :
    CodeRefinesRc levelIsEquivListOrig (levelIsEquivListPlugin epoch triple).guarded :=
  (levelIsEquivListPlugin epoch triple).sound

/-- Admission witness: `Loader.admit` accepts `levelIsEquivListPlugin` on `levelIsEquivListDecl`
    under matching `(epoch, triple)`. -/
theorem levelIsEquivList_admit_accepts (epoch triple : String) :
    Loader.admit epoch triple (levelIsEquivListPlugin epoch triple) levelIsEquivListDecl =
      some { levelIsEquivListDecl with body := (levelIsEquivListPlugin epoch triple).guarded } := by
  simp only [Loader.admit, levelIsEquivListPlugin, CertifiedRewrite.ofGuardedValidator,
    levelIsEquivListDecl, Binding.ofDecl, ↓reduceIte, lnirCodeExactEq_refl]
  have hRefl : symbolicCodeRefines levelIsEquivListOrig levelIsEquivListOrig = true := by decide
  simp [hRefl]

end LeanNative.Plugins.Hot.LevelIsEquivList
