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
An unrecognised host (`.hostUnknown`) is treated the same way: no extension attribute is emitted.
This runs on the already-verified module after `LLVMLower.lowerModuleChecked`, and its output is
re-gated through `verifyModuleRoundtrip` (fail-closed `none` if it does not roundtrip).
-/

namespace LeanNative.Backend.ExtAttrs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower

/-- Whether the target's C ABI zero-extends narrow unsigned arguments and returns, matching
    `clang --target=<arch.triple>` on `uint8_t`/`uint16_t`/`_Bool`; `false` for `.hostUnknown`. -/
def extendsNarrowArgs : TargetArch → Bool
  | .x86_64 | .riscv64 | .macosArm64 | .macosX86_64 => true
  | .arm64 | .hostUnknown => false

/-- On an extending target, every narrow parameter or return of a `declare`/`define` without an
    explicit extension attribute gets `zeroext`; on `.arm64` the module is returned unchanged. -/
def annotateExtAttrs (arch : TargetArch) (m : LLVMModule) : LLVMModule :=
  if !extendsNarrowArgs arch then m else
  let widenFn (fn : LLVMFn) : LLVMFn :=
    { fn with
      retExtAttr := fn.retExtAttr <|> PP.extAttrOfTy fn.retTy
      params := fn.params.map fun p =>
        if p.attrs.isEmpty then { p with attrs := (PP.extAttrOfTy p.ty).toList } else p }
  let widenExt (e : LLVMExtern) : LLVMExtern :=
    let pa :=
      (e.paramTys.zip (e.paramExtAttrs ++ List.replicate e.paramTys.length none)).map
        fun (ty, a) => a <|> PP.extAttrOfTy ty
    { e with
      retExtAttr := e.retExtAttr <|> PP.extAttrOfTy e.retTy
      paramExtAttrs := if pa.all (fun a => a.isNone) then [] else pa }
  { m with externs := m.externs.map widenExt, fns := m.fns.map widenFn }

/-- Verified LLVM text for an LNIR0 module, with the target's extension attributes applied and the
    annotated module re-verified by `verifyModuleRoundtrip`. -/
def emitModuleLLVMExtAttr? (m : LNIR0.Module)
    (arch : TargetArch := TargetArch.hostDefault) : Option String :=
  ((lowerModuleChecked m arch).bind fun ll => verifyModuleRoundtrip (annotateExtAttrs arch ll)).map
    PP.ppModule

end LeanNative.Backend.ExtAttrs
