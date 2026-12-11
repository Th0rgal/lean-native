import LeanNative.Proofs.Passes.PerceusReuseReject
import LeanNative.Transform.InlineCases
import LeanNative.Proofs.Passes.InlineFrag

/-!
# Inlining is not sound with duplicate declaration names (`LeanNative.Proofs.Passes.InlineDupReject`)

`OmniEval.callInternal` calls the **first** declaration named `fn` (`prog.decls.find? (·.name == fn)`).
`InlineCases.inlineCodeRound` inlines the first declaration named `fn` that is also non-recursive with
matching arity and return type. When two declarations share a name, these can be different
declarations. So `RcFree` alone is not enough: the InlineCases theorem also needs distinct
declaration names (`NamesNodup`, decidable).

Smallest counterexample (`dupModule`, no external calls, strong admission):

    f (x0 : obj) := x1 := g(); ret x1
    g () := y0 := imm 0; ret y0        -- recursive := true (so not eligible for inlining)
    g () := y0 := imm 1; ret y0

The reference calls the first `g` and returns `imm 0`. The pass inlines the second `g`
(`dup_f_body`), so the optimized code returns `imm 1`. The module is `RcFree` (`dupModule_rcFree`).
-/

namespace LeanNative.Proofs.Passes.InlineDupReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PerceusReuseReject

/-- Distinct declaration names (decidable). -/
def NamesNodup (m : Module) : Prop := (m.decls.map (·.name)).Nodup

instance (m : Module) : Decidable (NamesNodup m) := by unfold NamesNodup; infer_instance

/-- The first `g`: marked recursive, so the pass never inlines it. -/
def gRecDecl : Decl :=
  { name := "g", params := [], retTy := .obj, body := .letLit 0 .obj (.imm 0) (.ret 0),
    recursive := true }

/-- The second `g`, which the pass inlines. -/
def gDupDecl : Decl :=
  { name := "g", params := [], retTy := .obj, body := .letLit 0 .obj (.imm 1) (.ret 0) }

def fDupDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj, body := .call 1 .obj "g" [] (.ret 1) }

def dupModule : Module := { moduleName := "dup", decls := [fDupDecl, gRecDecl, gDupDecl] }

theorem dupModule_not_namesNodup : ¬ NamesNodup dupModule := by decide

theorem dupModule_rcFree : InlineFrag.RcFree dupModule := by decide

theorem dup_f_body :
    (runDecl dupModule.decls 3 fDupDecl).body =
      .letLit 3 .obj (.imm 1) (.letOp 1 .obj .copy [3] (.ret 1)) := rfl

/-- **Proven rejection.** For every oracle, under the strong admission, `InlineCases.runModule`
    does not refine `dupModule`. -/
theorem inline_not_modRefines_dup (ext : ExtOracle) :
    ¬ ModRefines ext strongAdm dupModule (runModule dupModule) := by
  intro hR
  obtain ⟨d', hd', -, hRef⟩ := hR "f" fDupDecl rfl
  have hd'eq : d' = runDecl dupModule.decls 3 fDupDecl := by
    have : (runModule dupModule).decls.find? (·.name == "f") =
        some (runDecl dupModule.decls 3 fDupDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf ext dupModule) [(0, .ptr 0)] [] heap0 fDupDecl.body retZero := by
    refine .callInternal (d := gRecDecl) (Qmid := fun v _ => v = .imm 0) rfl rfl rfl ?_ ?_
    · exact .letLit (.ret rfl rfl rfl)
    · intro _ _ hv
      subst hv
      exact .ret rfl rfl (by simp [retZero, denote, denoteAux])
  have hOpt := hRef [] _ heap0 retZero strongAdm_heap0 retZero_obsClosed hE
  rw [dup_f_body] at hOpt
  cases hOpt with
  | letLit hk =>
    cases hk with
    | letOp hargs hop hk2 =>
      cases hargs
      simp [evalPrimOp, valWellFormed, evalLit] at hop
      subst hop
      cases hk2 with
      | ret hl _ hq =>
        cases hl
        simp [retZero, denote, denoteAux] at hq

/-- Consequently `InlineCases.runModule` is not `PassSound` for any oracle and any `WF`
    admitting `dupModule`. -/
theorem inline_not_passSound_dup (ext : ExtOracle) (WF : Module → Prop) (hW : WF dupModule) :
    ¬ PassSound ext strongAdm WF runModule :=
  fun hP => inline_not_modRefines_dup ext (hP dupModule hW).2

end LeanNative.Proofs.Passes.InlineDupReject
