import LeanNative.Semantics.X86Machine
import LeanNative.Proofs.Continuity.X86TranslationValidation
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T5a (`WaveT5aX86TVSpecLock`)

SHA-256-locked by coordinator before OpenCode delegation.
Verifies at compile time that:
1. `LeanNative.Semantics.X86Machine` provides a genuine instruction-by-instruction variable-length
   x86-64 byte decoder (`decodeX86At`) and a fuel-bounded multi-function CFG + direct-call (`0xe8 rel32`)
   relocation machine evaluator (`execX86TwoArg64`, `execX86TwoArg32`).
2. `decodeX86At` genuinely decodes individual x86-64 instructions at arbitrary byte offsets
   (advancing `pc` by exact instruction length `3`, `1`, `5`, `2`) and rejects invalid opcodes (`ud2` = `none`),
   ruling out whole-function byte-list pattern matching.
3. Pure-kernel universal translation-validation theorems hold across all 4 scalar `SipRound.lean`
   `.text` functions (`x86_rotl64Sip_tv_correct`, `x86_sipRoundV0_tv_correct`,
   `x86_sipRoundV1_tv_correct`, `x86_rotl32Chacha_tv_correct`), composed with parsed `.lnir.ll`
   `LLVMAst.execFn` (`x86_sipRoundV1_llvm_to_elf_bytes_correct`), AND across an interprocedural
   linked `.text` image containing both a conditional branch (`je rel8`) and a resolved direct
   `call rel32` relocation (`x86_linked_call_and_branch_tv_correct`).
4. Binary-mutation negative controls refute both an off-by-4 `call rel32` relocation displacement
   (`x86_bad_reloc_mutant_refuted`) and a flipped `cmove -> cmovne` opcode (`x86_flip_cmov_mutant_refuted`).
-/

namespace LeanNative.Tests.WaveT5aX86TVSpecLock

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.ExtAttrs
open LeanNative.Semantics.X86Machine
open LeanNative.Proofs.Continuity

/-- Pin exact Clang `-O3` (`--lto=off`) `.text` bytes of `<l_sipRoundV0>` (19 bytes) and
    `<l_rotl32Chacha>` (13 bytes), plus the 44-byte 2-function linked image (`cmp; je; call rel32; ret`). -/
private theorem lock_exact_x86_byte_pins :
    x86SipRoundV0Bytes =
      [0x48, 0x8d, 0x04, 0x37,
       0x48, 0xc1, 0xc6, 0x0d,
       0x48, 0x31, 0xc6,
       0x48, 0xc1, 0xc0, 0x20,
       0x48, 0x01, 0xf0,
       0xc3] ∧
    x86Rotl32ChachaBytes =
      [0x89, 0xf1,
       0x89, 0xf8,
       0xd3, 0xc0,
       0xf6, 0xc1, 0x1f,
       0x0f, 0x44, 0xc7,
       0xc3] ∧
    x86LinkedCallerAndSipRoundV1Bytes =
      ([0x48, 0x39, 0xf7,
        0x74, 0x06,
        0xe8, 0x05, 0x00, 0x00, 0x00,
        0xc3,
        0x48, 0x89, 0xf8,
        0xc3] ++ x86SipRoundV1Bytes) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Anti-template check: `decodeX86At` must decode standalone individual instructions at `pc = 0`
    with exact next-PC lengths (`3`, `1`, `5`, `2`) and reject `ud2` (`[0x0f, 0x0b]`). -/
private theorem lock_per_instruction_decoder :
    (decodeX86At [0x48, 0x89, 0xf1] 0).map Prod.snd = some 3 ∧
    (decodeX86At [0xc3] 0).map Prod.snd = some 1 ∧
    (decodeX86At [0xe8, 0x05, 0x00, 0x00, 0x00] 0).map Prod.snd = some 5 ∧
    (decodeX86At [0x74, 0x06] 0).map Prod.snd = some 2 ∧
    decodeX86At [0x0f, 0x0b] 0 = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem lock_rotl64Sip_tv :
    ∀ (x r : UInt64),
      execX86TwoArg64 x86Rotl64SipBytes 16 0 x.toBitVec r.toBitVec =
        some (rotl64SipSpec x r).toBitVec :=
  @LeanNative.Proofs.Continuity.x86_rotl64Sip_tv_correct

private theorem lock_sipRoundV0_tv :
    ∀ (v0 v1 : UInt64),
      execX86TwoArg64 x86SipRoundV0Bytes 16 0 v0.toBitVec v1.toBitVec =
        some (sipRoundV0Spec v0 v1).toBitVec :=
  @LeanNative.Proofs.Continuity.x86_sipRoundV0_tv_correct

private theorem lock_sipRoundV1_tv :
    ∀ (v0 v1 : UInt64),
      execX86TwoArg64 x86SipRoundV1Bytes 16 0 v0.toBitVec v1.toBitVec =
        some (sipRoundV1Spec v0 v1).toBitVec :=
  @LeanNative.Proofs.Continuity.x86_sipRoundV1_tv_correct

private theorem lock_rotl32Chacha_tv :
    ∀ (x r : UInt32),
      execX86TwoArg32 x86Rotl32ChachaBytes 16 0 x.toBitVec r.toBitVec =
        some (rotl32ChachaSpec x r).toBitVec :=
  @LeanNative.Proofs.Continuity.x86_rotl32Chacha_tv_correct

private theorem lock_llvm_to_elf_bytes :
    ∀ (v0 v1 : UInt64),
      ∃ (llText : String) (llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat),
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 = some llText ∧
        parseModule llText = some llEmit ∧
        llEmit.fns.find? (·.name == "l_sipRoundV1") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec] (k + 1) =
            .returned (some (.bits .i64 (sipRoundV1Spec v0 v1).toBitVec))) ∧
        execX86TwoArg64 x86SipRoundV1Bytes 16 0 v0.toBitVec v1.toBitVec =
          some (sipRoundV1Spec v0 v1).toBitVec :=
  @LeanNative.Proofs.Continuity.x86_sipRoundV1_llvm_to_elf_bytes_correct

private theorem lock_linked_call_and_branch_tv :
    ∀ (v0 v1 : UInt64),
      execX86TwoArg64 x86LinkedCallerAndSipRoundV1Bytes 32 0 v0.toBitVec v1.toBitVec =
        some (if v0 == v1 then v0.toBitVec else (sipRoundV1Spec v0 v1).toBitVec) :=
  @LeanNative.Proofs.Continuity.x86_linked_call_and_branch_tv_correct

private theorem lock_bad_reloc_mutant :
    execX86TwoArg64 (x86LinkedCallerAndSipRoundV1Bytes.set 6 0x09) 32 0
      (1 : UInt64).toBitVec (2 : UInt64).toBitVec ≠
      some (sipRoundV1Spec 1 2).toBitVec :=
  @LeanNative.Proofs.Continuity.x86_bad_reloc_mutant_refuted

private theorem lock_flip_cmov_mutant :
    execX86TwoArg32 (x86Rotl32ChachaBytes.set 10 0x45) 16 0
      (1 : UInt32).toBitVec (1 : UInt32).toBitVec ≠
      some (rotl32ChachaSpec 1 1).toBitVec :=
  @LeanNative.Proofs.Continuity.x86_flip_cmov_mutant_refuted

private theorem lock_backward_call_and_branch_tv :
    ∀ (v0 v1 : UInt64),
      execX86TwoArg64 x86BackwardCallAndBranchBytes 32 35 v0.toBitVec v1.toBitVec =
        some (if v0 == v1 then v0.toBitVec else (sipRoundV1Spec v0 v1).toBitVec) :=
  @LeanNative.Proofs.Continuity.x86_backward_call_and_branch_tv_correct

private theorem lock_underflow_target_pc_faults :
    ∀ (v0 v1 : UInt64),
      execX86TwoArg64 x86UnderflowCallBytes 16 0 v0.toBitVec v1.toBitVec = none ∧
      execX86TwoArg64 x86UnderflowJneBytes 16 0 v0.toBitVec v1.toBitVec = none :=
  @LeanNative.Proofs.Continuity.x86_underflow_target_pc_faults

/-- Decoder strictness checks: reject non-register ModRM (`mod != 3`) on `0xc1`/`0xd3`/`0xf6`,
    reject SIB `base == 5` and `index == 4` on `0x8d`, reject non-REX `0xf6` high-byte regs
    (`AH..BH`), and verify `addRM`/`xorRM` update `zf`. -/
private theorem lock_decoder_and_zf_strictness :
    decodeX86At [0xc1, 0x00, 0x0d] 0 = none ∧
    decodeX86At [0xd3, 0x00] 0 = none ∧
    decodeX86At [0xf6, 0x01, 0x3f] 0 = none ∧
    decodeX86At [0xf6, 0xc4, 0x3f] 0 = none ∧
    decodeX86At [0x48, 0x8d, 0x04, 0x35] 0 = none ∧
    decodeX86At [0x48, 0x8d, 0x04, 0x27] 0 = none ∧
    (stepInstr (initState 0 5#64 5#64) (X86Instr.xorRM true .rdi .rsi)).zf = true ∧
    (stepInstr (initState 0 0#64 0#64) (X86Instr.addRM true .rdi .rsi)).zf = true ∧
    (stepInstr (initState 0 1#64 2#64) (X86Instr.addRM true .rdi .rsi)).zf = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.Proofs.Continuity.x86_rotl64Sip_tv_correct,
    ``LeanNative.Proofs.Continuity.x86_sipRoundV0_tv_correct,
    ``LeanNative.Proofs.Continuity.x86_sipRoundV1_tv_correct,
    ``LeanNative.Proofs.Continuity.x86_rotl32Chacha_tv_correct,
    ``LeanNative.Proofs.Continuity.x86_sipRoundV1_llvm_to_elf_bytes_correct,
    ``LeanNative.Proofs.Continuity.x86_linked_call_and_branch_tv_correct,
    ``LeanNative.Proofs.Continuity.x86_bad_reloc_mutant_refuted,
    ``LeanNative.Proofs.Continuity.x86_flip_cmov_mutant_refuted,
    ``LeanNative.Proofs.Continuity.x86_backward_call_and_branch_tv_correct,
    ``LeanNative.Proofs.Continuity.x86_underflow_target_pc_faults
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[WaveT5aX86TVSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[WaveT5aX86TVSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[WaveT5aX86TVSpecLock] OK: pure-kernel x86-64 CFG + call-rel32 translation validator verified"

end LeanNative.Tests.WaveT5aX86TVSpecLock
