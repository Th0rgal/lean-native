import LeanNative.Semantics.ExprDenote
import LeanNative.Proofs.Continuity.ExprToLCNFContinuity
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T6 (`ExprLCNFSpecLock`)

SHA-256-locked by coordinator before OpenCode delegation.
Verifies at compile time that:
1. `rotl64SipKernelExpr`, `sipRoundV0KernelExpr`, `sipRoundV1KernelExpr`, and
   `rotl32ChachaKernelExpr` are byte-for-byte / structurally identical (`==`) to the live
   elaborated `ConstantInfo.defnInfo.value` `Lean.Expr` bodies stored in the Lean 4 kernel
   `Environment` (`← getEnv`) — preventing any simplified or parallel AST model.
2. `LeanNative.Semantics.ExprDenote.evalPureExpr2` evaluates all four real kernel `Lean.Expr`
   definitions (including nested `lam`, `letE`, de Bruijn `bvar`, typeclass `HAdd`/`HXor`/`HAnd`/
   `HOr`/`HSub`/`HShiftLeft`/`HShiftRight`/`BEq`/`OfNat`, `ite` + `instDecidableEqBool`, and
   interprocedural `rotl64SipSpec` calls) to their exact Lean specifications across ALL `2^128`
   64-bit / `2^64` 32-bit inputs in the pure Lean 4 kernel.
3. `sipRoundV1_kernel_expr_to_x86_bytes_end_to_end` composes live Lean kernel `Expr` denotation ->
   `LNIR0.OmniEval` -> `optimizeModule` + `closeNativeCone` + `emitModuleLLVMExtAttr?` ->
   `LLVMAst.parseModule` + `LLVMAst.execFn` -> decoded `x86SipRoundV1Bytes` in one pure-kernel theorem.
4. Wrong de Bruijn binder indexing and unbound constants are refuted (`expr_swapped_bvar_mutant_refuted`,
   `expr_wrong_const_mutant_refuted`).
-/

namespace LeanNative.Tests.ExprLCNFSpecLock

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.ExtAttrs
open LeanNative.Semantics
open LeanNative.Semantics.ExprDenote
open LeanNative.Proofs.Continuity

private theorem lock_rotl64Sip_kernel_expr :
    ∀ (x r : UInt64),
      evalPureExpr2 sipRoundKernelExprEnv 16 rotl64SipKernelExpr (.u64 x) (.u64 r) =
        some (.u64 (rotl64SipSpec x r)) :=
  @LeanNative.Proofs.Continuity.rotl64Sip_kernel_expr_correct

private theorem lock_sipRoundV0_kernel_expr :
    ∀ (v0 v1 : UInt64),
      evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV0KernelExpr (.u64 v0) (.u64 v1) =
        some (.u64 (sipRoundV0Spec v0 v1)) :=
  @LeanNative.Proofs.Continuity.sipRoundV0_kernel_expr_correct

private theorem lock_sipRoundV1_kernel_expr :
    ∀ (v0 v1 : UInt64),
      evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV1KernelExpr (.u64 v0) (.u64 v1) =
        some (.u64 (sipRoundV1Spec v0 v1)) :=
  @LeanNative.Proofs.Continuity.sipRoundV1_kernel_expr_correct

private theorem lock_rotl32Chacha_kernel_expr :
    ∀ (x r : UInt32),
      evalPureExpr2 sipRoundKernelExprEnv 16 rotl32ChachaKernelExpr (.u32 x) (.u32 r) =
        some (.u32 (rotl32ChachaSpec x r)) :=
  @LeanNative.Proofs.Continuity.rotl32Chacha_kernel_expr_correct

private theorem lock_end_to_end_expr_to_x86 :
    ∀ (v0 v1 : UInt64),
      evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV1KernelExpr (.u64 v0) (.u64 v1) =
        some (.u64 (sipRoundV1Spec v0 v1)) ∧
      OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
        (twoWordEnv 0 1 v0.toBitVec v1.toBitVec) [] ({} : Heap) sipRoundV1Decl.body
        (fun v _ => v = .word .i64 (sipRoundV1Spec v0 v1).toBitVec) ∧
      (∃ (llText : String) (llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat),
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 = some llText ∧
        parseModule llText = some llEmit ∧
        llEmit.fns.find? (·.name == "l_sipRoundV1") = some fnEmit ∧
        ∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec] (k + 1) =
            .returned (some (.bits .i64 (sipRoundV1Spec v0 v1).toBitVec))) ∧
      decodeX86SipRoundV1? x86SipRoundV1Bytes = some x86SipRoundV1 ∧
      x86SipRoundV1 v0.toBitVec v1.toBitVec = (sipRoundV1Spec v0 v1).toBitVec :=
  @LeanNative.Proofs.Continuity.sipRoundV1_kernel_expr_to_x86_bytes_end_to_end

private theorem lock_swapped_bvar_mutant :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app (.app (.const `UInt64.sub []) (.bvar 0)) (.bvar 1))
          .default)
        .default)
      (.u64 1) (.u64 2) ≠ some (.u64 ((1 : UInt64) - (2 : UInt64))) :=
  @LeanNative.Proofs.Continuity.expr_swapped_bvar_mutant_refuted

private theorem lock_wrong_const_mutant :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app (.app (.const `NonExistentKernelFn []) (.bvar 1)) (.bvar 0))
          .default)
        .default)
      (.u64 1) (.u64 2) = none :=
  @LeanNative.Proofs.Continuity.expr_wrong_const_mutant_refuted

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pairs : List (Name × Lean.Expr) := [
    (``LeanNative.Proofs.Continuity.rotl64SipSpec, rotl64SipKernelExpr),
    (``LeanNative.Proofs.Continuity.sipRoundV0Spec, sipRoundV0KernelExpr),
    (``LeanNative.Proofs.Continuity.sipRoundV1Spec, sipRoundV1KernelExpr),
    (``LeanNative.Proofs.Continuity.rotl32ChachaSpec, rotl32ChachaKernelExpr)
  ]
  for (nm, pinnedExpr) in pairs do
    let some (.defnInfo di) := env.find? nm
      | throwError "[ExprLCNFSpecLock] missing kernel defnInfo for {nm}"
    unless di.value == pinnedExpr do
      throwError "[ExprLCNFSpecLock] pinned Lean.Expr for {nm} does NOT match live kernel ConstantInfo.defnInfo.value!"
  let req := [
    ``LeanNative.Proofs.Continuity.rotl64Sip_kernel_expr_correct,
    ``LeanNative.Proofs.Continuity.sipRoundV0_kernel_expr_correct,
    ``LeanNative.Proofs.Continuity.sipRoundV1_kernel_expr_correct,
    ``LeanNative.Proofs.Continuity.rotl32Chacha_kernel_expr_correct,
    ``LeanNative.Proofs.Continuity.sipRoundV1_kernel_expr_to_x86_bytes_end_to_end,
    ``LeanNative.Proofs.Continuity.expr_swapped_bvar_mutant_refuted,
    ``LeanNative.Proofs.Continuity.expr_wrong_const_mutant_refuted
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[ExprLCNFSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[ExprLCNFSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[ExprLCNFSpecLock] OK: live Lean kernel Expr -> LNIR0 -> emitted LLVM -> x86-64 bytes verified pure-kernel"

end LeanNative.Tests.ExprLCNFSpecLock
