import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Backend.LLVMLower

/-!
# SysV extension-attribute post-pass (D1) (`LeanNative.Backend.ExtAttrs`)

Lean and the C runtime only pass/return unsigned `uintN_t`/`_Bool` at narrow
(`i1`/`i8`/`i16`) widths, so every such parameter/return without an explicit
extension attribute gets `zeroext`. This runs on the already-verified module
after `LLVMLower.lowerModuleChecked`; without it clang `-O2` callees trust
caller extension and dirty upper register bits leak across the C boundary.
-/

namespace LeanNative.Backend.ExtAttrs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower

/-- Every narrow (`i1`/`i8`/`i16`) parameter of a `declare`/`define` without an explicit
    extension attribute gets `zeroext`; native definitions keep their printer-injected
    `zeroext` return. -/
def annotateExtAttrs (m : LLVMModule)
    (decls : List LNIR0.Decl) (externSigs : List (String × List LNIRType × LNIRType)) : LLVMModule :=
  let hasNarrow (tys : List LNIRType) : Bool :=
    tys.any fun
      | .scalar .i1 => true
      | .scalar .i8 => true
      | .scalar .i16 => true
      | _ => false
  let widenFn (fn : LLVMFn) : LLVMFn :=
    match decls.find? (·.name == fn.name) with
    | some d =>
      if hasNarrow (d.params.map (·.ty)) then
        { fn with params := fn.params.map fun p =>
            if p.attrs.isEmpty then { p with attrs := (PP.extAttrOfTy p.ty).toList }
            else p }
      else fn
    | none => fn
  let widenExt (e : LLVMExtern) : LLVMExtern :=
    let known :=
      match externSigs.find? (·.1 == e.name) with
      | some (_, pTys, _) => hasNarrow pTys
      | none => e.paramTys.any fun t => (PP.extAttrOfTy t).isSome
    let pa :=
      (e.paramTys.zip (e.paramExtAttrs ++ List.replicate e.paramTys.length none)).map
        fun (ty, a) => a <|> PP.extAttrOfTy ty
    let pa := if pa.all (fun a => a.isNone) then [] else pa
    let pa := if known then pa else e.paramExtAttrs
    let nr := e.retExtAttr <|> PP.extAttrOfTy e.retTy
    { e with retExtAttr := nr, paramExtAttrs := pa }
  { m with externs := m.externs.map widenExt, fns := m.fns.map widenFn }

/-- Verified LLVM text for an LNIR0 module, with SysV extension attributes applied. -/
def emitModuleLLVMExtAttr? (m : LNIR0.Module)
    (arch : TargetArch := TargetArch.hostDefault) : Option String :=
  (lowerModuleChecked m arch).map fun ll =>
    PP.ppModule (annotateExtAttrs ll m.decls m.externSigs)

end LeanNative.Backend.ExtAttrs
