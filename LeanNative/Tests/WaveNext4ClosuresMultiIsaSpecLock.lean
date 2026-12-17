import LeanNative.Semantics.Wave4ClosureSpecs
import LeanNative.Proofs.Lowering.ClosureApplyProofs
import LeanNative.Semantics.MultiIsaReloc
import LeanNative.Proofs.Continuity.MultiIsaCFGTV
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave 4 (`WaveNext4ClosuresMultiIsaSpecLock`)

Verifies at compile time that:
1. Part 4A: tag-245 closure apply (`lean_native_rt_apply_1..16`) under/exact/over-application
   agrees with `Wave1Specs.ClosureApplySpec` (`closure_apply_omni_correct`), rejects `> 16`
   arguments fail-closed (`wave4ApplyShim_rejects_over_cap`), and all three positive witnesses
   plus all three mutant refutations (arity off-by-one, dropped capture, over-apply tail drop)
   are pure-kernel.
2. Part 4C: the symbolic relocation applicator (`RelocKind` for `x86_plt32`, `x86_pc32`,
   `aarch64_call26`, `aarch64_condbr19`, `riscv_jal`, `riscv_branch`) and the multi-block
   conditional CFG + direct-call link-and-execute translation-validation witnesses hold
   pure-kernel across `X86Machine`, the A64 stepper, and `RV32Scalar`, with off-by-delta
   relocation and inverted-branch mutant refutations for all three ISAs.
-/

namespace LeanNative.Tests.WaveNext4ClosuresMultiIsaSpecLock

open LeanNative.Semantics.Wave4Specs
open LeanNative.Proofs.Lowering.ClosureApply
open LeanNative.Semantics.MultiIsaReloc
open LeanNative.Proofs.Continuity.MultiIsaCFGTV
open LeanNative.Semantics.X86Machine

/-- The oracle and the LCNF fvar path share the ABI cap. -/
private theorem lock_apply_cap :
    maxApplyArgs = 16 ∧ maxApplyArgs = IR.LCNFIngest.maxApplyArity := by
  decide +kernel

open LeanNative.Semantics LeanNative.Semantics.Wave1Specs in
/-- Part 4A contract: agreement with `Wave1Specs.ClosureApplySpec` and fail-closed cap. -/
private theorem lock_closure_contract_under
    (prog : Semantics.ProgEnv) (clVal : Semantics.Val) (supplied : List Semantics.Val)
    (h : Semantics.Heap) (Q : Semantics.Val → Semantics.Heap → Prop)
    (hcap : supplied.length ≤ maxApplyArgs) :
    wave4ApplyShim prog clVal supplied h Q ↔
      LeanNative.Semantics.Wave1Specs.ClosureApplySpec prog clVal supplied h Q :=
  (wave4ApplyShim_contract.1) prog clVal supplied h Q hcap

open LeanNative.Semantics in
private theorem lock_closure_contract_over
    (prog : Semantics.ProgEnv) (clVal : Semantics.Val) (supplied : List Semantics.Val)
    (h : Semantics.Heap) (Q : Semantics.Val → Semantics.Heap → Prop)
    (hover : maxApplyArgs < supplied.length) :
    ¬ wave4ApplyShim prog clVal supplied h Q :=
  (wave4ApplyShim_contract.2) prog clVal supplied h Q hover

open LeanNative.Semantics LeanNative.Semantics.Wave1Specs in
private theorem lock_closure_omni_correct (prog : Semantics.ProgEnv) (clVal : Semantics.Val)
    (supplied : List Semantics.Val) (h : Semantics.Heap)
    (Q : Semantics.Val → Semantics.Heap → Prop) (hcap : supplied.length ≤ maxApplyArgs) :
    wave4ApplyShim prog clVal supplied h Q ↔ ClosureApplySpec prog clVal supplied h Q :=
  closure_apply_omni_correct prog clVal supplied h Q hcap

/-- Part 4C relocation applicator pins: every one of the six `RelocKind` classes is
    load-bearing (off-by-delta changes the relocated bytes). -/
private theorem lock_reloc_delta_0 : RelocKind.delta .x86_plt32 0 6 = 1 := by decide
private theorem lock_reloc_delta_1 : RelocKind.delta .x86_pc32 0 6 = 1 := by decide
private theorem lock_reloc_delta_2 : RelocKind.delta .aarch64_call26 0 8 = 2 := by decide
private theorem lock_reloc_delta_3 : RelocKind.delta .aarch64_condbr19 4 16 = 3 := by decide
private theorem lock_reloc_delta_4 : RelocKind.delta .riscv_jal 0 12 = 12 := by decide
private theorem lock_reloc_delta_5 : RelocKind.delta .riscv_branch 0 16 = 16 := by decide

/-- Exact pins for the three ISA images (no whole-function pattern matching). -/
private theorem lock_image_byte_pins :
    x86CallImg = [0xE8, 0x01, 0x00, 0x00, 0x00, 0xC3, 0x48, 0x89, 0xF8, 0xC3] ∧
    x86BranchImg = [0x48, 0x39, 0xF7, 0x74, 0x03, 0x48, 0x89, 0xF8, 0xC3] ∧
    x86InvBranchImg = [0x48, 0x39, 0xF7, 0x75, 0x03, 0x48, 0x89, 0xF8, 0xC3] ∧
    a64DiamondImg =
      wordBytes (encodeCmp 1 2) ++ applyReloc .aarch64_condbr19 [] [] 4 16
        ++ wordBytes (encodeMovz 0 3) ++ wordBytes encodeRet
        ++ wordBytes (encodeMovz 0 7) ++ wordBytes encodeRet ∧
    a64CbzImg =
      wordBytes (encodeCbz 1 0 16) ++ wordBytes (encodeCbnz 2 4 16)
        ++ wordBytes (encodeMovz 0 3) ++ wordBytes encodeRet
        ++ wordBytes (encodeMovz 0 7) ++ wordBytes encodeRet ∧
    rvImg =
      wordBytes (encodeBranch 1 10 11 16) ++ wordBytes (encodeLi 12 2)
        ++ wordBytes (encodeBranch 0 10 11 16) ++ wordBytes (encodeJal 0 16)
        ++ wordBytes (encodeLi 10 3) ++ wordBytes (encodeJal 0 8)
        ++ wordBytes (encodeAddi 10 12 0)
        ++ wordBytes (encodeJalr 0 1 0) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lock_rv_result (x y ra : UInt32) :
    rvResult rvImg (if x = y then 5 else 4) x y ra =
      some (ra &&& 0xfffffffe, if x = y then 2 else 3) := rv_img_exec x y ra

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyFuel_length,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyFuel_sound,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyFuel_complete,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyFuel_iff,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyShim_iff,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyShim_rejects_over_cap,
    ``LeanNative.Proofs.Lowering.ClosureApply.closure_apply_omni_correct,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyShim_contract,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyShim_underPosWitness,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyShim_exactPosWitness,
    ``LeanNative.Proofs.Lowering.ClosureApply.wave4ApplyShim_overPosWitness,
    ``LeanNative.Proofs.Lowering.ClosureApply.arityOffByOneApplyMutant_refuted,
    ``LeanNative.Proofs.Lowering.ClosureApply.droppedCaptureApplyMutant_refuted,
    ``LeanNative.Proofs.Lowering.ClosureApply.overApplyTailDropMutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.reloc_applicator_off_by_delta,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.reloc_backward_images,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.reloc_backward_mutants_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.a64_leaf_boundaries,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.rv_img_exec,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.rv_call_decodes,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.rv_inv_branch_exec_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.rv_bad_jal_exec_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.x86_call_witness,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.x86_branch_witness,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.x86_inv_branch_witness,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.x86_bad_branch_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.x86_bad_call_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.x86_inv_branch_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.a64_diamond_witness,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.a64_call_witness,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.a64_cbz_cbnz_witness,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.a64_bad_branch_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.a64_bad_call_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.a64_inv_branch_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.rv_cfg_decodes,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.rv_bad_branch_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.rv_bad_jal_mutant_refuted,
    ``LeanNative.Proofs.Continuity.MultiIsaCFGTV.rv_inv_branch_mutant_refuted
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[WaveNext4ClosuresMultiIsaSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[WaveNext4ClosuresMultiIsaSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[WaveNext4ClosuresMultiIsaSpecLock] OK: Wave 4 closure-apply + multi-ISA CFG/relocation TV verified"

end LeanNative.Tests.WaveNext4ClosuresMultiIsaSpecLock
