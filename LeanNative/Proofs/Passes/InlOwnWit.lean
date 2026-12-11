import LeanNative.Proofs.Passes.InlOwnOwn5

/-!
# Non-vacuity of `inline_modRefinesOn_own` (`InlOwnWit`)

`inlWitModule`: `main` calls `f`, whose body frees its owned argument and allocates
(`rcDec`, so the module is not `RcFree`). `inlineModule` splices `f` into `main`, and the
ownership theorem covers both declarations under the constant oracle.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlineFrag (RcFree)
open LeanNative.Proofs.Passes.InlineFold (inlineModule)

/-- `main x := f x`. -/
def inlMainDecl : Decl :=
  { name := "main", params := [{ id := 0, ty := .obj }], retTy := .obj, body := .call 1 .obj "f" [0] (.ret 1) }

def inlWitModule : Module := { moduleName := "inlWit", decls := [ownDecl, inlMainDecl] }

theorem inlWit_not_rcFree : ¬ RcFree inlWitModule := fun h => by
  have := h ownDecl (by simp [inlWitModule])
  simp [ownDecl, LeanNative.Proofs.Passes.InlineFrag.rcFreeCode] at this

/-- Inlining fires: `f`'s body (renamed) replaces the call. -/
theorem inlWit_inlines : (inlineModule inlWitModule).decls.find? (·.name == "main") =
    some { inlMainDecl with body := .letOp 3 .obj .copy [0] (.rcDec 3 1 (.alloc 4 0 [] []
      (.letOp 1 .obj .copy [4] (.ret 1)))) } := rfl

theorem inlWit_ownClosed (extSig : Sig) : ownClosed extSig inlWitModule ["main", "f"] = true := rfl

theorem extSelf_const (m : Module) : ExtSelf (progOf extConst m) :=
  extSelf_of (extRename_const m) (fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩)

/-- **Non-vacuity**: the inlined `main` and `f` are covered. -/
theorem inline_modRefinesOn_wit (extSig : Sig) :
    ModRefinesOn (· ∈ ["main", "f"]) extConst callAdm inlWitModule (inlineModule inlWitModule) :=
  inline_modRefinesOn_own (extSig := extSig) _ (by decide) (extOwn_of_sig (extOwnSig_const extSig) _)
    (extSelf_const _) (inlWit_ownClosed extSig)

end LeanNative.Proofs.Passes.InlOwn
