import LeanNative.Proofs.Continuity.RV32EmitSailBridge
import LeanNative.Proofs.RV32Scalar
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T5b (`WaveT5bRV32BridgeSpecLock`)

SHA-256-locked by coordinator before OpenCode delegation.
Verifies at compile time that:
1. `LeanNative.Proofs.Continuity.RV32EmitSailBridge` proves pure-kernel end-to-end continuity on the
   `RV32Kernels` cone (`mix`, `difference`, `maskedRotate`) connecting:
   `LNIR0.Module` -> `optimizeModule` -> `closeNativeCone` (`selected _ _ [] .riscv64`)
   -> `ExtAttrs.emitModuleLLVMExtAttr? _ .riscv64 = some llText`
   -> `LLVMAst.parseModule llText = some llEmit` (`callSiteExtAttrSafe .riscv64 llSel = true`)
   -> `LLVMAst.execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) = .returned ...`
   AND directly conjoins `LeanNative.RV32Scalar.FirstExit` on the linked static RV32IMAC ELF `.text`
   bytes (`mixPC`/`mixBytes`, `differencePC`/`differenceBytes`, `maskedRotatePC`/`maskedRotateBytes`),
   which refine directly to official Sail RV32IMAC in `verification/rv32-sail`.
2. Binary-mutation negative control refutes `FirstExit` when the RV32 conditional branch byte in
   `differenceBytes` is flipped (`0x66 -> 0x76`, `bltu -> bgeu`).
-/

namespace LeanNative.Tests.WaveT5bRV32BridgeSpecLock

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.ExtAttrs
open LeanNative.Proofs.Continuity

private theorem lock_rv32_mix_lnir_to_elf :
    ∀ (x y : UInt32),
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat),
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        LeanNative.Backend.LLVMLower.lowerModuleChecked
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_mix") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 (LeanNative.RV32Kernels.mix x y).toBitVec))) ∧
        LeanNative.RV32Scalar.FirstExit LeanNative.RV32Kernels.imageUsesRVC
          LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes
          LeanNative.RV32Kernels.mix :=
  @LeanNative.Proofs.Continuity.rv32_mix_lnir_to_elf_firstExit

private theorem lock_rv32_difference_lnir_to_elf :
    ∀ (x y : UInt32),
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat),
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        LeanNative.Backend.LLVMLower.lowerModuleChecked
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_difference") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 (LeanNative.RV32Kernels.difference x y).toBitVec))) ∧
        LeanNative.RV32Scalar.FirstExit LeanNative.RV32Kernels.imageUsesRVC
          LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes
          LeanNative.RV32Kernels.difference :=
  @LeanNative.Proofs.Continuity.rv32_difference_lnir_to_elf_firstExit

private theorem lock_rv32_maskedRotate_lnir_to_elf :
    ∀ (x y : UInt32),
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat),
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        LeanNative.Backend.LLVMLower.lowerModuleChecked
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_maskedRotate") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 (LeanNative.RV32Kernels.maskedRotate x y).toBitVec))) ∧
        LeanNative.RV32Scalar.FirstExit LeanNative.RV32Kernels.imageUsesRVC
          LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes
          LeanNative.RV32Kernels.maskedRotate :=
  @LeanNative.Proofs.Continuity.rv32_maskedRotate_lnir_to_elf_firstExit

private theorem lock_rv32_difference_branch_mutant :
    ¬ LeanNative.RV32Scalar.FirstExit false
        LeanNative.RV32Kernels.differencePC
        (LeanNative.RV32Kernels.differenceBytes.set 1 0x76)
        LeanNative.RV32Kernels.difference :=
  @LeanNative.Proofs.Continuity.rv32_difference_branch_mutant_refuted

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.Proofs.Continuity.rv32_mix_lnir_to_elf_firstExit,
    ``LeanNative.Proofs.Continuity.rv32_difference_lnir_to_elf_firstExit,
    ``LeanNative.Proofs.Continuity.rv32_maskedRotate_lnir_to_elf_firstExit,
    ``LeanNative.Proofs.Continuity.rv32_difference_branch_mutant_refuted
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[WaveT5bRV32BridgeSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[WaveT5bRV32BridgeSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[WaveT5bRV32BridgeSpecLock] OK: pure-kernel LNIR0 -> LLVMAst -> RV32IMAC ELF FirstExit bridge verified"

end LeanNative.Tests.WaveT5bRV32BridgeSpecLock
