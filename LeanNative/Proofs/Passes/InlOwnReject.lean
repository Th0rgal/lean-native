import LeanNative.Proofs.Passes.InlOwnOwn5

/-!
# `NamesNodup` is needed on the ownership fragment (`InlOwnReject`)

`dupOwnModule` is `InlineDupReject.dupModule` with a parameterless `f`: the whole module is a
checked call-closed set (`ownClosed`), but `f` calls the first `g` (recursive, returns `imm 0`)
while the pass inlines the second `g` (returns `imm 1`). So the per-declaration theorem
`inline_modRefinesOn_own` fails without `NamesNodup`, for every oracle, under `callAdm`.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlineFold (inlineModule inlineDecl)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup gRecDecl gDupDecl)
open LeanNative.Proofs.Passes.PerceusReuseReject (retZero retZero_obsClosed)

def fDup0Decl : Decl := { name := "f", params := [], retTy := .obj, body := .call 1 .obj "g" [] (.ret 1) }

def dupOwnModule : Module := { moduleName := "dupOwn", decls := [fDup0Decl, gRecDecl, gDupDecl] }

theorem dupOwn_ownClosed (extSig : Sig) : ownClosed extSig dupOwnModule ["f", "g"] = true := rfl

theorem dupOwn_not_namesNodup : ¬ NamesNodup dupOwnModule := by decide

theorem dupOwn_f_body : (inlineDecl dupOwnModule.decls fDup0Decl).body =
    .letLit 3 .obj (.imm 1) (.letOp 1 .obj .copy [3] (.ret 1)) := rfl

/-- **Rejection**: without distinct names, the ownership theorem's conclusion fails on an
    `ownClosed` set, for every oracle. -/
theorem inline_not_modRefinesOn_dupOwn (ext : ExtOracle) :
    ¬ ModRefinesOn (· ∈ ["f", "g"]) ext callAdm dupOwnModule (inlineModule dupOwnModule) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "f" fDup0Decl rfl (by simp)
  have hd'eq : d' = inlineDecl dupOwnModule.decls fDup0Decl := by
    have : (inlineModule dupOwnModule).decls.find? (·.name == "f") =
        some (inlineDecl dupOwnModule.decls fDup0Decl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf ext dupOwnModule) [] [] {} fDup0Decl.body retZero := by
    refine .callInternal (d := gRecDecl) (Qmid := fun v _ => v = .imm 0) rfl rfl rfl ?_ ?_
    · exact .letLit (.ret rfl rfl rfl)
    · intro _ _ hv
      subst hv
      exact .ret rfl rfl (by simp [retZero, denote, denoteAux])
  have hOpt := hRef [] [] {} retZero callAdm_empty retZero_obsClosed hE
  rw [dupOwn_f_body] at hOpt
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

end LeanNative.Proofs.Passes.InlOwn
