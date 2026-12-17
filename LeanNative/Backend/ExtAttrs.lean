import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Backend.LLVMLower

/-!
# Target-aware C-ABI extension-attribute post-pass (D1) (`LeanNative.Backend.ExtAttrs`)

Lean and the C runtime only pass/return unsigned `uintN_t`/`_Bool` at narrow
(`i1`/`i8`/`i16`) widths. Where the target C ABI extends narrow integer arguments and
returns (x86-64 SysV, Darwin arm64/x86-64, RISC-V LP64), clang marks them `zeroext` and
its `-O2` callees/callers trust the extension, so every such unannotated `declare`/`define`
parameter and return gets `zeroext`. AArch64 AAPCS64 (Linux `.arm64`) leaves the upper bits
unspecified and clang emits no attribute: there the module is left unchanged, because a
`zeroext` would make native code drop the masks that stock-C callers/callees rely on.
An unrecognised host (`.hostUnknown`) has no known extension convention (clang does emit `zeroext`
on many such hosts and their callees rely on it), so emission fails closed with `none`, matching
`scripts/host_arch.py`, which also refuses unrecognised hosts.
This runs on the already-verified module after `LLVMLower.lowerModuleChecked`, and its output is
re-gated through `verifyModuleRoundtrip` (fail-closed `none` if it does not roundtrip).
-/

namespace LeanNative.Backend.ExtAttrs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower

/-- Whether the target's C ABI zero-extends narrow unsigned arguments and returns, matching
    `clang --target=<arch.triple>` on `uint8_t`/`uint16_t`/`_Bool`; `false` for `.hostUnknown`,
    which `verifyAnnotatedExtAttrs?` rejects before this is consulted. -/
def extendsNarrowArgs : TargetArch → Bool
  | .x86_64 | .riscv64 | .macosArm64 | .macosX86_64 => true
  | .arm64 | .hostUnknown => false

/-- Whether `callee` names an LLVM intrinsic (`llvm.` prefix). Intrinsic call sites carry
    target-defined extension semantics and are never annotated. -/
def isIntrinsicCallee (callee : GlobalSym) : Bool :=
  ['l', 'l', 'v', 'm', '.'].isPrefixOf callee.toList

/-- Keep only the extension attributes (`zeroext` / `signext`), dropping any non-extension
    `ParamAttr` so call-site annotation preserves explicit `signext`/`zeroext` while never
    retaining unprintable non-extension attributes. -/
def keepExtAttr : Option ParamAttr → Option ParamAttr
  | some .zeroext => some .zeroext
  | some .signext => some .signext
  | _ => none

/-- Per-argument call-site extension attribute: preserve any pre-existing `zeroext`/`signext`
    (dropping non-extension `ParamAttr`s), falling back to the attribute the argument type
    requires; wide types never carry extension attributes. -/
def mergeArgAttrs : List (LLVMType × Operand) → List (Option ParamAttr) → List (Option ParamAttr)
  | [], _ => []
  | (ty, _) :: ps, a :: as =>
    (if (PP.extAttrOfTy ty).isSome then keepExtAttr a <|> PP.extAttrOfTy ty else none) ::
      mergeArgAttrs ps as
  | (ty, _) :: ps, [] => PP.extAttrOfTy ty :: mergeArgAttrs ps []

/-- Call-site argument extension attributes. An all-`none` list is normalized to `[]` so the
    annotated module stays `Parse.KnownCallExtAttrs` and roundtrips through `parseModule`. -/
def callArgExtAttrs (args : List (LLVMType × Operand)) (argExtAttrs : List (Option ParamAttr)) :
    List (Option ParamAttr) :=
  let pa := mergeArgAttrs args argExtAttrs
  if pa.all (fun a => a.isNone) then [] else pa

/-- Call-site annotation: a non-intrinsic `call` preserves any explicit `zeroext`/`signext`
    on narrow types (dropping non-extension `ParamAttr`s and wide-type ext attrs) and fills in the
    extension attribute required by narrow return and argument types. -/
def annotateCallInstr (ins : LLVMInstr) : LLVMInstr :=
  match ins with
  | .call dst? retTy callee args cc retExtAttr argExtAttrs =>
    if isIntrinsicCallee callee then ins
    else .call dst? retTy callee args cc
           (if (PP.extAttrOfTy retTy).isSome then keepExtAttr retExtAttr <|> PP.extAttrOfTy retTy else none)
           (callArgExtAttrs args argExtAttrs)
  | _ => ins

/-- Block annotation: only the instruction list changes. -/
def annotateBlock (b : LLVMBlock) : LLVMBlock :=
  { b with body := b.body.map annotateCallInstr }

/-- On an extending target, every narrow parameter or return of a `declare`/`define` without an
    explicit extension attribute gets `zeroext`, and so does every non-intrinsic call site; on
    `.arm64` the module is returned unchanged. -/
def annotateExtAttrs (arch : TargetArch) (m : LLVMModule) : LLVMModule :=
  if !extendsNarrowArgs arch then m else
  let widenFn (fn : LLVMFn) : LLVMFn :=
    { fn with
      retExtAttr := fn.retExtAttr <|> PP.extAttrOfTy fn.retTy
      params := fn.params.map fun p =>
        if p.attrs.isEmpty then { p with attrs := (PP.extAttrOfTy p.ty).toList } else p
      blocks := fn.blocks.map annotateBlock }
  let widenExt (e : LLVMExtern) : LLVMExtern :=
    let pa :=
      (e.paramTys.zip (e.paramExtAttrs ++ List.replicate e.paramTys.length none)).map
        fun (ty, a) => a <|> PP.extAttrOfTy ty
    { e with
      retExtAttr := e.retExtAttr <|> PP.extAttrOfTy e.retTy
      paramExtAttrs := if pa.all (fun a => a.isNone) then [] else pa }
  { m with externs := m.externs.map widenExt, fns := m.fns.map widenFn }

/-- The annotated module re-verified by `verifyModuleRoundtrip`; `none` on `.hostUnknown` (unknown
    extension convention) or if the annotated module does not roundtrip. -/
def verifyAnnotatedExtAttrs? (arch : TargetArch) (ll : LLVMModule) : Option LLVMModule :=
  match arch with
  | .hostUnknown => none
  | _ => verifyModuleRoundtrip (annotateExtAttrs arch ll)

/-- Verified LLVM text for an LNIR0 module, with the target's extension attributes applied and the
    annotated module re-verified by `verifyModuleRoundtrip`; fail-closed `none` on `.hostUnknown`. -/
def emitModuleLLVMExtAttr? (m : LNIR0.Module)
    (arch : TargetArch := TargetArch.hostDefault) : Option String :=
  match arch with
  | .hostUnknown => none
  | _ => ((lowerModuleChecked m arch).bind (verifyAnnotatedExtAttrs? arch)).map PP.ppModule

end LeanNative.Backend.ExtAttrs
