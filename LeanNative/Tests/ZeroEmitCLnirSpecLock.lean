import LeanNative.Driver.BackendMode
import LeanNative.Driver.BuildExe
import LeanNative.Proofs.Continuity.ZeroEmitCDispatch
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T4c (`ZeroEmitCLnirSpecLock`)

SHA-256-locked by coordinator before OpenCode delegation.
Verifies at compile time that:
1. `lnir_zero_emitc_dispatch_closed` proves that whenever `planBackendDispatch .lnir` succeeds on a
   non-empty declaration summary list, `fallbackDecls = []`, `unexplainedFallbacks = []`,
   `fullyProvedClosure = true` (when `proved == compiledNative`), and every declaration is compiled
   natively without `EmitC` fallback.
2. `lnir_rejects_any_fallback` proves that any `compiledNative = false` declaration causes
   `planBackendDispatch .lnir` to fail closed (`.isOk = false`).
3. Both theorems are registered in `AxiomAudit.pureKernelTheorems` (`0` non-standard axioms).
-/

namespace LeanNative.Tests.ZeroEmitCLnirSpecLock

open LeanNative.Driver LeanNative.Proofs.Continuity

private def lock_lnir_closed :
    ∀ (modName : String) (decls : List BackendDeclSummary) (ltoMode : String) (recp : BackendReceipt),
      decls ≠ [] →
      (∀ d ∈ decls, d.compiledNative = true → d.proved = true) →
      planBackendDispatch .lnir modName decls ltoMode = .ok recp →
      recp.mode = .lnir ∧
      recp.fallbackDecls = [] ∧
      recp.unexplainedFallbacks = [] ∧
      recp.fullyProvedClosure = true ∧
      ∀ d ∈ decls, d.compiledNative = true ∧ d.name ∈ recp.compiledDecls :=
  @LeanNative.Proofs.Continuity.lnir_zero_emitc_dispatch_closed

private def lock_lnir_fail_closed :
    ∀ (modName : String) (decls : List BackendDeclSummary) (ltoMode : String),
      (∃ d ∈ decls, d.compiledNative = false) →
      (planBackendDispatch .lnir modName decls ltoMode).isOk = false :=
  @LeanNative.Proofs.Continuity.lnir_rejects_any_fallback

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.Proofs.Continuity.lnir_zero_emitc_dispatch_closed,
    ``LeanNative.Proofs.Continuity.lnir_rejects_any_fallback
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[ZeroEmitCLnirSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[ZeroEmitCLnirSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[ZeroEmitCLnirSpecLock] OK: zero-EmitC --backend=lnir dispatch theorems verified pure-kernel"

end LeanNative.Tests.ZeroEmitCLnirSpecLock
