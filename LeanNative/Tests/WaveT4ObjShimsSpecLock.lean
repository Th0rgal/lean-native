import LeanNative.Proofs.Continuity.SipRoundSlice
import LeanNative.Proofs.Continuity.ObjInterproc
import LeanNative.Proofs.Continuity.RuntimeShimLLVMProofs
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T4a+b (`WaveT4ObjShimsSpecLock`)

SHA-256-locked by coordinator before OpenCode delegation.
Verifies at compile time that:
1. `sipRoundV1Boxed_emitted_llvm_bytemem_correct` upgrades `l_sipRoundV1___boxed` from `L2` (`OmniEval`)
   to `L3` (`ExtAttrs.emitModuleLLVMExtAttr?` -> `LLVMAst.parseModule` -> `execBlockBy` over `ByteMem`
   `HeapMemS` across its internal DAG scalar calls `l_sipRoundV1___boxed -> l_sipRoundV1 -> l_rotl64Sip`)
   for all `2^128` `(v0, v1 : UInt64)` pairs under any `ObjShims oracle`, backed by the general
   interprocedural `ObjPipe` theorem `pipeline_lower_sim_fn_obj_calls_mem`.
2. `RuntimeShimLLVMProofs` parses the compiled Clang `-O2 -DNDEBUG` LLVM IR of `<lean/lean.h>`'s core
   box/unbox, exclusivity, tag, and constructor field shims via `LLVMAst.parseModule` and proves in
   the pure Lean kernel:
   - `rt_llvm_box_unbox_uint32_roundtrip`,
   - `rt_llvm_is_exclusive_obj_tagged_scalar_safe` (odd tagged scalar returns `0#8` without mutating memory),
   - `rt_llvm_ctor_set_get_uint64_roundtrip` (8-byte `<lean/lean.h>` header + scalar payload roundtrip),
   - `rt_llvm_is_exclusive_unmasked_mutant_refuted` (negative mutant control).
3. All headline theorems are registered in `AxiomAudit.pureKernelTheorems` (`0` non-standard axioms).
-/

namespace LeanNative.Tests.WaveT4ObjShimsSpecLock

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Continuity

private def lock_boxed_bytemem_l3 :
    ∃ llText llEmit fnBoxed,
      emitModuleLLVMExtAttr? sipRoundRawModule .x86_64 = some llText ∧
      parseModule llText = some llEmit ∧
      llEmit.fns.find? (·.name == "l_sipRoundV1___boxed") = some fnBoxed ∧
      ∀ {oracle : Oracle}, ObjShims oracle →
        ∀ (v0 v1 : UInt64) (φ : AddrMap) (mem : ByteMem)
          (globals : List (GlobalSym × BitVec 64)) (p0 p1 : LLVMVal),
          let h0 := twoBoxedHeap v0.toBitVec v1.toBitVec
          VRel φ .obj (.ptr 0) p0 →
          VRel φ .obj (.ptr 1) p1 →
          HeapMemS φ h0 mem →
          HInv h0 →
          mem.nextAlloc + 4096 < 2 ^ 63 →
          ∀ (k : Nat), 16384 ≤ k →
            ∃ entry σ lv mem' v' h' φ',
              fnBoxed.blocks = [entry] ∧
              bindArgs { mem := mem, globals := globals } fnBoxed.params [p0, p1] = some σ ∧
              (∀ j, execBlockBy (RC oracle llEmit k) fnBoxed (j + 1) σ entry =
                .returned (some lv) mem') ∧
              denote h' v' = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)]) ∧
              VRel φ' .obj v' lv ∧
              HeapMemS φ' h' mem' :=
  @LeanNative.Proofs.Continuity.sipRoundV1Boxed_emitted_llvm_bytemem_correct

private def lock_rt_parse_ok :
    ∃ m : LLVMModule, parseModule coreRuntimeShimsLL = some m :=
  @LeanNative.Proofs.Continuity.coreRuntimeShimsLL_parses

private def lock_rt_box32 :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnBox fnUnbox fnIsScalar,
        m.fns.find? (·.name == "lean_native_rt_box_uint32") = some fnBox ∧
        m.fns.find? (·.name == "lean_native_rt_unbox_uint32") = some fnUnbox ∧
        m.fns.find? (·.name == "lean_native_rt_is_scalar") = some fnIsScalar ∧
        ∀ (w : BitVec 32),
          let tagged := (w.zeroExtend 64 <<< 1) ||| 1#64
          execFn m fnBox [.bits .i32 w] 4 = .returned (some (.ptr tagged)) ∧
          execFn m fnUnbox [.ptr tagged] 4 = .returned (some (.bits .i32 w)) ∧
          execFn m fnIsScalar [.ptr tagged] 4 = .returned (some (.bits .i8 1#8)) :=
  @LeanNative.Proofs.Continuity.rt_llvm_box_unbox_uint32_roundtrip

private def lock_rt_is_exclusive_tagged_safe :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnExcl,
        m.fns.find? (·.name == "lean_native_rt_is_exclusive_obj") = some fnExcl ∧
        ∀ (p : BitVec 64) (mem : ByteMem) (globals : List (GlobalSym × BitVec 64)),
          p &&& 1#64 = 1#64 →
          ∃ entry σ mem',
            fnExcl.blocks.head? = some entry ∧
            bindArgs { mem := mem, globals := globals } fnExcl.params [.ptr p] = some σ ∧
            execBlockBy (runCallWith m 8) fnExcl 8 σ entry =
              .returned (some (.bits .i8 0#8)) mem' ∧
            mem' = mem :=
  @LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_obj_tagged_scalar_safe

private def lock_rt_mutant_refuted :
    ¬ (∀ (p : BitVec 64),
        p &&& 1#64 = 1#64 →
        execFn unmaskedExclusiveMutantMod unmaskedExclusiveMutantFn [.ptr p] 8 =
          .returned (some (.bits .i8 0#8))) :=
  @LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_unmasked_mutant_refuted

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.Proofs.Continuity.pipeline_lower_sim_fn_obj_calls_mem,
    ``LeanNative.Proofs.Continuity.sipRoundV1Boxed_emitted_llvm_bytemem_correct,
    ``LeanNative.Proofs.Continuity.coreRuntimeShimsLL_parses,
    ``LeanNative.Proofs.Continuity.rt_llvm_box_unbox_uint32_roundtrip,
    ``LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_obj_tagged_scalar_safe,
    ``LeanNative.Proofs.Continuity.rt_llvm_ctor_set_get_uint64_roundtrip,
    ``LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_unmasked_mutant_refuted
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[WaveT4ObjShimsSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[WaveT4ObjShimsSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[WaveT4ObjShimsSpecLock] OK: interprocedural ObjPipe ByteMem L3 & parsed lean.h runtime shims verified pure-kernel"

end LeanNative.Tests.WaveT4ObjShimsSpecLock
