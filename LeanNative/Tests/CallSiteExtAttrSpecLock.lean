import LeanNative.Proofs.Continuity.AttrContinuity
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T3 (`CallSiteExtAttrSpecLock`)

SHA-256-locked by coordinator before OpenCode delegation.
Verifies at compile time that:
1. `LLVMInstr.call` carries `(retExtAttr : Option ParamAttr := none)` and
   `(argExtAttrs : List (Option ParamAttr) := [])`.
2. `ExtAttrs.annotateExtAttrs` annotates non-intrinsic call sites on extending targets so
   `callSiteExtAttrSafe arch (annotateExtAttrs arch m) = true` holds universally for ALL `arch` and `m`.
3. Two-sided non-vacuity: an unannotated narrow `i8` direct call is STILL rejected (`= false`) by
   `callSiteExtAttrSafe .x86_64` before `annotateExtAttrs`, while `annotateExtAttrs .x86_64`
   emits `zeroext` on both return and parameter of the `call` instruction in `PP.ppModule` and
   roundtrips identically through `LLVMAst.parseModule` (`verifyAnnotatedExtAttrs?`).
-/

namespace LeanNative.Tests.CallSiteExtAttrSpecLock

open LeanNative.IR LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Backend.ExtAttrs LeanNative.Proofs.Continuity

private def specNarrowFn : LLVMFn :=
  { name := "byteid", retTy := .int .i8
    params := [{ name := "v", ty := .int .i8 }]
    blocks := [{ label := "entry", term := .ret (some (.int .i8, .reg "v")) }] }

private def specNarrowCaller : LLVMFn :=
  { name := "bytecaller", retTy := .int .i8
    params := [{ name := "v", ty := .int .i8 }]
    blocks := [{ label := "entry"
                 body := [.call (some "r") (.int .i8) "byteid" [(.int .i8, .reg "v")]]
                 term := .ret (some (.int .i8, .reg "r")) }] }

private def specNarrowMod : LLVMModule := { fns := [specNarrowFn, specNarrowCaller] }

/-- Explicit check that `LLVMInstr.call` accepts `retExtAttr` and `argExtAttrs` fields. -/
private def explicitAnnotatedCall : LLVMInstr :=
  .call (some "r") (.int .i8) "byteid" [(.int .i8, .reg "v")] .ccc (some .zeroext) [some .zeroext]

private theorem lock_universal_callsite_safe :
    ∀ (arch : TargetArch) (m : LLVMModule),
      callSiteExtAttrSafe arch (annotateExtAttrs arch m) = true :=
  @LeanNative.Proofs.Continuity.callSiteExtAttrSafe_annotateExtAttrs

/-- Two-sided compile-time check:
    - Raw unannotated `i8` call is rejected (`= false`) on `.x86_64` (prevents trivializing `callSiteExtAttrSafe`).
    - Annotated `.x86_64` module passes `callSiteExtAttrSafe`, annotates the `call` instruction with
      `retExtAttr := some .zeroext` and `argExtAttrs := [some .zeroext]`, prints
      `"%r = call zeroext i8 @byteid(i8 zeroext %v)"`, and roundtrips through `parseModule` (`verifyAnnotatedExtAttrs?`).
    - `.arm64` leaves `specNarrowMod` unannotated and roundtrips cleanly. -/
private theorem lock_two_sided_narrow_call :
    callSiteExtAttrSafe .x86_64 specNarrowMod = false ∧
    callSiteExtAttrSafe .x86_64 (annotateExtAttrs .x86_64 specNarrowMod) = true ∧
    verifyAnnotatedExtAttrs? .x86_64 specNarrowMod = some (annotateExtAttrs .x86_64 specNarrowMod) ∧
    verifyAnnotatedExtAttrs? .arm64 specNarrowMod = some specNarrowMod ∧
    ((annotateExtAttrs .x86_64 specNarrowMod).fns.map (fun f => f.blocks.map (·.body))) =
      [[[]], [[explicitAnnotatedCall]]] ∧
    PP.ppInstr explicitAnnotatedCall = "%r = call zeroext i8 @byteid(i8 zeroext %v)" := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

/-- Explicit `signext` narrow call used to lock that `annotateCallInstr` preserves explicit
    `some .signext` on both return and arguments rather than clobbering them with `zeroext`. -/
private def explicitSignextCall : LLVMInstr :=
  .call (some "r") (.int .i8) "sbyteid" [(.int .i8, .reg "v")] .ccc (some .signext) [some .signext]

private theorem lock_preserves_signext :
    ∀ (dst? : Option RegName) (retTy : LLVMType) (callee : GlobalSym)
      (args : List (LLVMType × Operand)) (cc : CallingConv)
      (argExtAttrs : List (Option ParamAttr)),
      isIntrinsicCallee callee = false →
      (PP.extAttrOfTy retTy).isSome = true →
      args.all (fun p => (PP.extAttrOfTy p.1).isSome) = true →
      argExtAttrs.length = args.length →
      argExtAttrs.all (fun a => a == some .signext) = true →
      annotateCallInstr (.call dst? retTy callee args cc (some .signext) argExtAttrs) =
        .call dst? retTy callee args cc (some .signext) argExtAttrs :=
  @LeanNative.Proofs.Continuity.annotateCallInstr_preserves_signext

private theorem lock_signext_concrete :
    annotateCallInstr explicitSignextCall = explicitSignextCall ∧
    instrCallExtAttrSafe explicitSignextCall = true ∧
    PP.ppInstr explicitSignextCall = "%r = call signext i8 @sbyteid(i8 signext %v)" := by
  refine ⟨rfl, rfl, by decide +kernel⟩

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.Proofs.Continuity.emitExtAttr_continuity,
    ``LeanNative.Proofs.Continuity.callSiteExtAttrSafe_annotateExtAttrs,
    ``LeanNative.Proofs.Continuity.annotateCallInstr_preserves_signext
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[CallSiteExtAttrSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[CallSiteExtAttrSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[CallSiteExtAttrSpecLock] OK: call-site narrow-int extension attributes verified pure-kernel"

end LeanNative.Tests.CallSiteExtAttrSpecLock
