import Lean
import LeanNative.Proofs.LLVMAst.RoundtripProofs
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs
import LeanNative.Proofs.LLVMAst.SemanticsProofs
import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.WP
import LeanNative.Proofs.IngestAndLoweringProofs
import LeanNative.Proofs.Equivalence.CutpointSim
import LeanNative.Proofs.Equivalence.DisposableSpec
import LeanNative.Proofs.Passes.PassProofsAndMutants
import LeanNative.Proofs.VeIRValidatorProofs

/-!
# In-Kernel Transitive Axiom Audit (`LeanNative.Proofs.AxiomAudit`)

Runs `Lean.collectAxioms` at compile time across all Wave 1B & Wave 2B soundness, equivalence,
and two-sided mutant theorems, enforcing:
- `0 sorryAx`
- `0 native_decide` (`Lean.ofReduceBool`, `Lean.ofReduceNat`, `._native.native_decide.*`)
- `0 Lean.trustCompiler`
- Disjoint accounting between pure-kernel theorems (`only [propext, Classical.choice, Quot.sound]`)
  and `bv_decide` LRAT-certificate theorems (`._native.bv_decide.ax_*`, line-locked in `TRUSTED.md`).
-/

namespace LeanNative.Proofs

open Lean Elab Command

/-- Theorems required to depend ONLY on `[propext, Classical.choice, Quot.sound]` (0 `bv_decide`). -/
def pureKernelTheorems : List Name :=
  [ ``LeanNative.Semantics.ExternSerial.empty
  , ``LeanNative.Semantics.ExternDet.empty
  , ``LeanNative.Semantics.OmniEval.mono
  , ``LeanNative.Semantics.OmniEval.nonempty
  , ``LeanNative.Semantics.OmniEval.conj
  , ``LeanNative.Semantics.RefinesOn.refl
  , ``LeanNative.Semantics.RefinesOn.trans
  , ``LeanNative.Semantics.RefinesOn.guard_intro
  , ``LeanNative.Semantics.RefinesOn.guard_intro_general
  , ``LeanNative.Backend.LLVMAst.ppModule_roundtrip
  , ``LeanNative.Proofs.lowerModuleChecked_parse_pp
  , ``LeanNative.Proofs.lowerDeclChecked_parse_pp
  , ``LeanNative.Proofs.absDiffSampleDecl_lowered_nonvacuous
  , ``LeanNative.Proofs.allRuntimeShimAbis_noDup
  , ``LeanNative.Proofs.validateRuntimeShimCall_sound
  , ``LeanNative.Proofs.validateRuntimeShimCall_rejects_bad_arity_and_ret
  , ``LeanNative.Proofs.safeShift64_shl_eq_lnir
  , ``LeanNative.Proofs.safeShift64_lshr_eq_lnir
  , ``LeanNative.Proofs.safeDiv64_udiv_eq_lnir
  , ``LeanNative.Proofs.safeDiv64_urem_eq_lnir
  , ``LeanNative.Proofs.safeSDiv64_eq_evalPrimOp
  , ``LeanNative.Proofs.safeSRem64_eq_evalPrimOp
  , ``LeanNative.Proofs.emitSafeDivRem_i1_no_sdiv_srem
  , ``LeanNative.Proofs.lexicalJpShadowCode_returns_outer
  , ``LeanNative.Proofs.sampleImpureAddOneLCNF_lowers_1to1
  , ``LeanNative.Proofs.forcedTrueGuardMutant_not_refines
  , ``LeanNative.Proofs.Equivalence.refines_of_disposable_spec
  , ``LeanNative.Proofs.Equivalence.equiv_of_disposable_spec
  , ``LeanNative.Proofs.Equivalence.cutpoint_extern_call_step
  , ``LeanNative.Proofs.Equivalence.cutpoint_inline_internal_step
  , ``LeanNative.Proofs.Passes.inlineAndCasesCtor_refines
  , ``LeanNative.Proofs.Passes.unbox_box_roundtrip_i64
  , ``LeanNative.Proofs.Passes.unboxExec_i64_refines
  , ``LeanNative.Proofs.Passes.unbox_box_roundtrip_i32
  , ``LeanNative.Proofs.Passes.rcBorrowCancel_refines
  , ``LeanNative.Proofs.Passes.perceusSafeUpdate_refines
  , ``LeanNative.Proofs.Passes.perceusInPlaceExec_refines
  , ``LeanNative.Proofs.Passes.aliasedReuseMutant_not_refines
  , ``LeanNative.Proofs.veir64_add_agrees_llvmAst
  , ``LeanNative.Proofs.veir64_xor_agrees_llvmAst
  , ``LeanNative.Proofs.veir64_shl_inrange_agrees_llvmAst
  , ``LeanNative.Proofs.veir64_shl_overshift_agrees_llvmAst
  , ``LeanNative.Proofs.veir64_shl_poison_lhs_agrees_llvmAst
  , ``LeanNative.Proofs.veir_unmaskedShiftMutant_not_refines
  ]

/-- Theorems allowed to use standard axioms plus `bv_decide` LRAT certificate axioms (`._native.bv_decide.*`). -/
def bvDecideTheorems : List Name :=
  [ ``LeanNative.Proofs.xorSwapFirstCode_correct
  , ``LeanNative.Proofs.safeSDiv1_eq_evalPrimOp
  , ``LeanNative.Proofs.safeSRem1_eq_evalPrimOp
  , ``LeanNative.Proofs.loweredInc64_omni_sound
  , ``LeanNative.Proofs.divOneFastGuardCode_refines
  , ``LeanNative.Proofs.Equivalence.diffSquares_equiv_via_phi
  , ``LeanNative.Proofs.Equivalence.hashConeOpt_refines_parametric
  , ``LeanNative.Proofs.Passes.peephole_mul8_eq_shl3
  , ``LeanNative.Proofs.Passes.peephole_udiv8_eq_lshr3
  , ``LeanNative.Proofs.Passes.peephole_urem8_eq_band7
  , ``LeanNative.Proofs.Passes.peephole_xor_cancel_right
  , ``LeanNative.Proofs.Passes.peephole_not_not_neg_neg
  , ``LeanNative.Proofs.Passes.callerCtorCasesOpt_to_peephole
  , ``LeanNative.Proofs.Passes.multiPassPipeline_refines
  , ``LeanNative.Proofs.Passes.optimizeModule_fourPass_exec_refines
  , ``LeanNative.Proofs.veir_xorDirect_refines_xorViaArith
  ]

def allowedPureAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def isAllowedBvDecideAxiom (ax : Name) : Bool :=
  allowedPureAxioms.contains ax ||
  ((ax.toString.splitOn "._native.bv_decide.").length > 1)

elab "#verify_lean_native_axioms" : command => do
  let env ← getEnv
  let mut seen : List Name := []
  for thm in pureKernelTheorems do
    if seen.contains thm then
      throwError "[AxiomAudit] duplicate theorem {thm}"
    seen := thm :: seen
    if !env.contains thm then
      throwError "[AxiomAudit] missing theorem {thm}"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      if !allowedPureAxioms.contains ax then
        throwError "[AxiomAudit] pure-kernel theorem {thm} depends on non-standard axiom {ax}"
  for thm in bvDecideTheorems do
    if seen.contains thm then
      throwError "[AxiomAudit] duplicate theorem {thm}"
    seen := thm :: seen
    if !env.contains thm then
      throwError "[AxiomAudit] missing theorem {thm}"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      if !isAllowedBvDecideAxiom ax then
        throwError "[AxiomAudit] bv_decide theorem {thm} depends on forbidden axiom {ax}"
  logInfo m!"[AxiomAudit] Verified {pureKernelTheorems.length} pure-kernel theorems + {bvDecideTheorems.length} bv_decide-LRAT theorems (0 sorryAx, 0 native_decide, 0 trustCompiler)"

#verify_lean_native_axioms

end LeanNative.Proofs
