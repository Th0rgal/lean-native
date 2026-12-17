import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T0 + T2 (`ZeroBvSpecLock`)

SHA-256-locked by coordinator before OpenCode delegation.
Verifies at compile time that:
1. All 16 former `bvDecideTheorems` retain their exact original Lean types (zero specification weakening).
2. `bvDecideTheorems` has been completely removed from `LeanNative.Proofs.AxiomAudit`.
3. Every one of the 16 theorems is registered in `LeanNative.Proofs.pureKernelTheorems` and depends
   transitively ONLY on `{propext, Classical.choice, Quot.sound}` (`0` `._native.bv_decide.*` axioms).
-/

namespace LeanNative.Tests.ZeroBvSpecLock

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Transform

private theorem lock01 :
    ∀ (prog : ProgEnv) (a b : BitVec 64) (h : Heap),
      OmniEval prog [(0, .word .i64 a), (1, .word .i64 b)] [] h LeanNative.Proofs.xorSwapFirstCode
        (fun v h' => v = .word .i64 b ∧ h' = h) :=
  @LeanNative.Proofs.xorSwapFirstCode_correct

private theorem lock02 :
    ∀ (a b : BitVec 64) (h : Heap),
      evalPrimOp (.sdiv .i1) [.word .i1 a, .word .i1 b] h =
        some (.word .i1 ((a &&& 1#64) &&& (b &&& 1#64))) :=
  @LeanNative.Proofs.safeSDiv1_eq_evalPrimOp

private theorem lock03 :
    ∀ (a b : BitVec 64) (h : Heap),
      evalPrimOp (.srem .i1) [.word .i1 a, .word .i1 b] h =
        some (.word .i1 ((a &&& 1#64) &&& ((b &&& 1#64) ^^^ 1#64))) :=
  @LeanNative.Proofs.safeSRem1_eq_evalPrimOp

private theorem lock04 :
    ∀ (prog : ProgEnv) (x : BitVec 64) (h : Heap),
      OmniEval prog [(0, .word .i64 x)] [] h LeanNative.Proofs.loweredInc64Expected.body
        (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = h) :=
  @LeanNative.Proofs.loweredInc64_omni_sound

private theorem lock05 :
    ∀ (prog : ProgEnv),
      RefinesOn prog prog LeanNative.Proofs.AdmittedTwoWords
        LeanNative.Proofs.divRefCode LeanNative.Proofs.divOneFastGuardCode :=
  @LeanNative.Proofs.divOneFastGuardCode_refines

private theorem lock06 :
    EquivOn {} {} LeanNative.Proofs.Equivalence.AdmittedPair64
      LeanNative.Proofs.Equivalence.diffSquaresRefCode
      LeanNative.Proofs.Equivalence.diffSquaresOptCode :=
  @LeanNative.Proofs.Equivalence.diffSquares_equiv_via_phi

private theorem lock07 :
    ∀ (prog : ProgEnv),
      prog.decls.find? (·.name == "ext_hash_u64") = none →
      RefinesOn prog prog LeanNative.Proofs.Equivalence.AdmittedHashCone
        LeanNative.Proofs.Equivalence.hashConeRef LeanNative.Proofs.Equivalence.hashConeOpt :=
  @LeanNative.Proofs.Equivalence.hashConeOpt_refines_parametric

private theorem lock08 : ∀ (x : BitVec 64), x * 8#64 = x <<< (3#64 &&& 63#64) :=
  @LeanNative.Proofs.Passes.peephole_mul8_eq_shl3

private theorem lock09 :
    ∀ (x : BitVec 64), (if (8#64 == 0#64) = true then 0#64 else x / 8#64) = x >>> (3#64 &&& 63#64) :=
  @LeanNative.Proofs.Passes.peephole_udiv8_eq_lshr3

private theorem lock10 :
    ∀ (x : BitVec 64), (if (8#64 == 0#64) = true then x else x % 8#64) = x &&& 7#64 :=
  @LeanNative.Proofs.Passes.peephole_urem8_eq_band7

private theorem lock11 : ∀ (x y : BitVec 64), (x ^^^ y) ^^^ y = x :=
  @LeanNative.Proofs.Passes.peephole_xor_cancel_right

private theorem lock12 : ∀ (x : BitVec 64), ~~~(~~~x) = x ∧ -(-x) = x :=
  @LeanNative.Proofs.Passes.peephole_not_not_neg_neg

private theorem lock13 :
    let prog : ProgEnv := { decls := [LeanNative.Proofs.Passes.calleeDoubleDecl] }
    RefinesOn prog prog LeanNative.Proofs.Passes.AdmittedSingleWord64
      LeanNative.Proofs.Passes.callerCtorCasesOpt LeanNative.Proofs.Passes.callerCtorCasesPeepholeOpt :=
  @LeanNative.Proofs.Passes.callerCtorCasesOpt_to_peephole

private theorem lock14 :
    let prog : ProgEnv := { decls := [LeanNative.Proofs.Passes.calleeDoubleDecl] }
    RefinesOn prog prog LeanNative.Proofs.Passes.AdmittedSingleWord64
      LeanNative.Proofs.Passes.callerCtorCasesRef LeanNative.Proofs.Passes.callerCtorCasesPeepholeOpt :=
  @LeanNative.Proofs.Passes.multiPassPipeline_refines

private theorem lock15 :
    let prog : ProgEnv := { decls := [LeanNative.Proofs.Passes.calleeMul8Decl] }
    RefinesOn prog prog LeanNative.Proofs.Passes.AdmittedSingleWord64
      LeanNative.Proofs.Passes.callerMul8Decl.body
      (((optimizeModule LeanNative.Proofs.Passes.pipelineMul8Mod).1.decls.drop 1).headD
        LeanNative.Proofs.Passes.callerMul8Decl).body :=
  @LeanNative.Proofs.Passes.optimizeModule_fourPass_exec_refines

private theorem lock16 :
    LeanNative.Proofs.VeIRLeafRefines2
      LeanNative.Proofs.llvmXorViaArithFn LeanNative.Proofs.llvmXorDirectFn :=
  @LeanNative.Proofs.veir_xorDirect_refines_xorViaArith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  if env.contains `LeanNative.Proofs.bvDecideTheorems then
    throwError "[ZeroBvSpecLock] bvDecideTheorems still exists in LeanNative.Proofs; delete it completely"
  let formerBv := [
    ``LeanNative.Proofs.xorSwapFirstCode_correct,
    ``LeanNative.Proofs.safeSDiv1_eq_evalPrimOp,
    ``LeanNative.Proofs.safeSRem1_eq_evalPrimOp,
    ``LeanNative.Proofs.loweredInc64_omni_sound,
    ``LeanNative.Proofs.divOneFastGuardCode_refines,
    ``LeanNative.Proofs.Equivalence.diffSquares_equiv_via_phi,
    ``LeanNative.Proofs.Equivalence.hashConeOpt_refines_parametric,
    ``LeanNative.Proofs.Passes.peephole_mul8_eq_shl3,
    ``LeanNative.Proofs.Passes.peephole_udiv8_eq_lshr3,
    ``LeanNative.Proofs.Passes.peephole_urem8_eq_band7,
    ``LeanNative.Proofs.Passes.peephole_xor_cancel_right,
    ``LeanNative.Proofs.Passes.peephole_not_not_neg_neg,
    ``LeanNative.Proofs.Passes.callerCtorCasesOpt_to_peephole,
    ``LeanNative.Proofs.Passes.multiPassPipeline_refines,
    ``LeanNative.Proofs.Passes.optimizeModule_fourPass_exec_refines,
    ``LeanNative.Proofs.veir_xorDirect_refines_xorViaArith
  ]
  for thm in formerBv do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[ZeroBvSpecLock] {thm} is missing from pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[ZeroBvSpecLock] {thm} still depends on non-pure axiom {ax}"
  logInfo "[ZeroBvSpecLock] OK: all 16 former bv_decide theorems are 100% pure-kernel with exact locked types"

end LeanNative.Tests.ZeroBvSpecLock
