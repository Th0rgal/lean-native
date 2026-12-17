import LeanNative.Proofs.Continuity.SipRoundSlice
import LeanNative.Proofs.Continuity.ObjInterproc
import LeanNative.Proofs.Continuity.RuntimeShimLLVMProofs
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Spec Lock for Wave T4a+b (`WaveT4ObjShimsSpecLock`)

Verifies at compile time via definitional `private theorem lock_*` statement locks and
`AxiomAudit.pureKernelTheorems` checks that:
1. `pipeline_lower_sim_fn_obj_calls_mem` (parameterized over `arch : TargetArch := .x86_64`),
   `sipRoundV1Boxed_pipeline_bytemem_correct` (non-vacuous instantiation on `m0'`), and
   `sipRoundV1Boxed_emitted_llvm_bytemem_correct` prove interprocedural `ObjPipe` `ByteMem`
   (`HeapMemS`) simulation across internal scalar DAG calls under any `ObjShims oracle`.
2. `RuntimeShimLLVMProofs` parses explicit literal `.ll` text via `parseModule` (`decide +kernel`)
   for both `coreRuntimeShimsLL` and `unmaskedExclusiveMutantLL` and proves in the pure kernel:
   - `rt_llvm_box_unbox_uint32_roundtrip` & `rt_llvm_box_unbox_uint64_roundtrip`,
   - `rt_llvm_is_exclusive_obj_tagged_scalar_safe` & `rt_llvm_is_exclusive_obj_heap_rc`,
   - `rt_llvm_ctor_set_get_uint64_roundtrip` & `rt_llvm_ctor_set_get_uint64_offset_roundtrip`,
   - `rt_llvm_is_exclusive_unmasked_mutant_refuted`.
3. All headline theorems are registered in `AxiomAudit.pureKernelTheorems` (`0` non-standard axioms).
-/

namespace LeanNative.Tests.WaveT4ObjShimsSpecLock

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel
open LeanNative.Proofs.Continuity

private theorem lock_pipeline_lower_sim_fn_obj_calls_mem :
    ∀ {ext : ExtOracle} {extSig : Sig} {m : Module}
      (S : List String) (fn : String) (scNames : List String) (arch : TargetArch),
      (∀ n₀ m, ExtRename n₀ (progOf ext m)) →
      (∀ m, ExtNorm (progOf ext m)) →
      ExtOwnSig extSig ext →
      (∀ m, ExternDet (progOf ext m)) →
      pipeLowerFnObjCallsOK extSig m S fn scNames arch = true →
      ∀ {oracle : Oracle}, ObjShims oracle →
        ∃ ll, lowerModuleChecked (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1))
            arch = some ll ∧
        ∀ d roots env h Q vals args (φ : AddrMap), m.decls.find? (·.name == fn) = some d →
          pipeOwnAdm fn d.params roots env h → ObsClosed roots Q →
          bindParamList d.params vals [] = some env → TysO φ (d.params.map (·.ty)) vals args →
          ValsBelow vals h.nextAddr → OmniEval (progOf ext m) env [] h d.body Q →
          ∃ d' llfn, (optimizeModule m).1.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
            ll.fns.find? (·.name == fn) = some llfn ∧
            ∀ (k : Nat) mem globals,
              4097 * (topoJ (scSubMod (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1)) scNames)).length ≤ k →
              HeapMemS φ h mem → HInv h → mem.nextAlloc + allocBudget d'.body < 2 ^ 63 →
              ∃ entry σ lv mem' v ty h' φ', llfn.blocks = [entry] ∧
                bindArgs { mem := mem, globals := globals } llfn.params args = some σ ∧
                (∀ j, execBlockBy (RC oracle ll k) llfn (j + 1) σ entry = .returned (some lv) mem') ∧
                Q v h' ∧ VRel φ' ty v lv ∧ HeapMemS φ' h' mem' ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy :=
  @LeanNative.Proofs.Continuity.pipeline_lower_sim_fn_obj_calls_mem

private theorem lock_sipRoundV1Boxed_pipeline_bytemem_correct :
    ∀ {oracle : Oracle}, ObjShims oracle →
      ∃ ll fnBoxed,
        lowerModuleChecked (subOf (optimizeModule m0Pipe').1
          (closeOver "l_sipRoundV1___boxed" (optimizeModule m0Pipe').1)) .x86_64 = some ll ∧
        ll.fns.find? (·.name == "l_sipRoundV1___boxed") = some fnBoxed ∧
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
              (∀ j, execBlockBy (RC oracle ll k) fnBoxed (j + 1) σ entry =
                .returned (some lv) mem') ∧
              denote h' v' = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)]) ∧
              VRel φ' .obj v' lv ∧
              HeapMemS φ' h' mem' :=
  @LeanNative.Proofs.Continuity.sipRoundV1Boxed_pipeline_bytemem_correct

private theorem lock_boxed_bytemem_l3 :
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

private theorem lock_rt_parse_ok :
    parseModule coreRuntimeShimsLL = some coreRuntimeShimsMod :=
  @LeanNative.Proofs.Continuity.coreRuntimeShimsLL_parses

private theorem lock_unmaskedExclusiveMutantLL_parses :
    parseModule unmaskedExclusiveMutantLL = some unmaskedExclusiveMutantMod :=
  @LeanNative.Proofs.Continuity.unmaskedExclusiveMutantLL_parses

private theorem lock_rt_box32 :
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

private theorem lock_rt_box64 :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnBox fnUnbox fnIsScalar,
        m.fns.find? (·.name == "lean_native_rt_box") = some fnBox ∧
        m.fns.find? (·.name == "lean_native_rt_unbox") = some fnUnbox ∧
        m.fns.find? (·.name == "lean_native_rt_is_scalar") = some fnIsScalar ∧
        ∀ (w : BitVec 64), w >>> 63 = 0#64 →
          let tagged := (w <<< 1) ||| 1#64
          execFn m fnBox [.bits .i64 w] 4 = .returned (some (.ptr tagged)) ∧
          execFn m fnUnbox [.ptr tagged] 4 = .returned (some (.bits .i64 w)) ∧
          execFn m fnIsScalar [.ptr tagged] 4 = .returned (some (.bits .i8 1#8)) :=
  @LeanNative.Proofs.Continuity.rt_llvm_box_unbox_uint64_roundtrip

private theorem lock_rt_is_exclusive_tagged_safe :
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

private theorem lock_rt_is_exclusive_heap_rc :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnExcl,
        m.fns.find? (·.name == "lean_native_rt_is_exclusive_obj") = some fnExcl ∧
        ∀ (p : BitVec 64) (m_rc : BitVec 32) (mem : ByteMem) (globals : List (GlobalSym × BitVec 64)),
          p &&& 1#64 = 0#64 →
          p ≠ 0#64 →
          isAligned p 4 = true →
          mem.accessInAlloc p.toNat 4 false = true →
          loadVal mem p (.int .i32) = .bits .i32 m_rc →
          ∃ entry σ mem',
            fnExcl.blocks.head? = some entry ∧
            bindArgs { mem := mem, globals := globals } fnExcl.params [.ptr p] = some σ ∧
            execBlockBy (runCallWith m 8) fnExcl 8 σ entry =
              .returned (some (.bits .i8 (if m_rc == 1#32 then 1#8 else 0#8))) mem' ∧
            mem' = mem :=
  @LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_obj_heap_rc

private theorem lock_rt_ctor_set_get_uint64_roundtrip :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnSet fnGet entrySet entryGet base mem1,
        m.fns.find? (·.name == "lean_native_rt_ctor_set_uint64") = some fnSet ∧
        m.fns.find? (·.name == "lean_native_rt_ctor_get_uint64") = some fnGet ∧
        fnSet.blocks.head? = some entrySet ∧
        fnGet.blocks.head? = some entryGet ∧
        ({} : ByteMem).allocAligned 16 8 true = some (base, mem1) ∧
        ∀ (val : BitVec 64),
          ∃ σSet σGet mem2,
            bindArgs { mem := mem1, globals := [] } fnSet.params
              [.ptr base, .bits .i32 0#32, .bits .i64 val] = some σSet ∧
            execBlockBy (runCallWith m 4) fnSet 4 σSet entrySet = .returned none mem2 ∧
            bindArgs { mem := mem2, globals := [] } fnGet.params
              [.ptr base, .bits .i32 0#32] = some σGet ∧
            execBlockBy (runCallWith m 4) fnGet 4 σGet entryGet =
              .returned (some (.bits .i64 val)) mem2 :=
  @LeanNative.Proofs.Continuity.rt_llvm_ctor_set_get_uint64_roundtrip

private theorem lock_rt_ctor_set_get_uint64_offset_roundtrip :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnSet fnGet entrySet entryGet,
        m.fns.find? (·.name == "lean_native_rt_ctor_set_uint64") = some fnSet ∧
        m.fns.find? (·.name == "lean_native_rt_ctor_get_uint64") = some fnGet ∧
        fnSet.blocks.head? = some entrySet ∧
        fnGet.blocks.head? = some entryGet ∧
        ∀ (mem0 mem1 : ByteMem) (sz : Nat) (base : BitVec 64) (off : BitVec 32)
          (globals : List (GlobalSym × BitVec 64)) (val : BitVec 64),
          mem0.allocAligned sz 8 true = some (base, mem1) →
          off.toNat % 8 = 0 →
          8 + off.toNat + 8 ≤ sz →
          ∃ σSet σGet mem2,
            bindArgs { mem := mem1, globals := globals } fnSet.params
              [.ptr base, .bits .i32 off, .bits .i64 val] = some σSet ∧
            execBlockBy (runCallWith m 4) fnSet 4 σSet entrySet = .returned none mem2 ∧
            bindArgs { mem := mem2, globals := globals } fnGet.params
              [.ptr base, .bits .i32 off] = some σGet ∧
            execBlockBy (runCallWith m 4) fnGet 4 σGet entryGet =
              .returned (some (.bits .i64 val)) mem2 :=
  @LeanNative.Proofs.Continuity.rt_llvm_ctor_set_get_uint64_offset_roundtrip

private theorem lock_rt_mutant_refuted :
    ¬ (∀ (p : BitVec 64),
        p &&& 1#64 = 1#64 →
        execFn unmaskedExclusiveMutantMod unmaskedExclusiveMutantFn [.ptr p] 8 =
          .returned (some (.bits .i8 0#8))) :=
  @LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_unmasked_mutant_refuted

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.Proofs.Continuity.pipeline_lower_sim_fn_obj_calls_mem,
    ``LeanNative.Proofs.Continuity.sipRoundV1Boxed_pipeline_bytemem_correct,
    ``LeanNative.Proofs.Continuity.sipRoundV1Boxed_emitted_llvm_bytemem_correct,
    ``LeanNative.Proofs.Continuity.coreRuntimeShimsLL_parses,
    ``LeanNative.Proofs.Continuity.unmaskedExclusiveMutantLL_parses,
    ``LeanNative.Proofs.Continuity.rt_llvm_box_unbox_uint32_roundtrip,
    ``LeanNative.Proofs.Continuity.rt_llvm_box_unbox_uint64_roundtrip,
    ``LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_obj_tagged_scalar_safe,
    ``LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_obj_heap_rc,
    ``LeanNative.Proofs.Continuity.rt_llvm_ctor_set_get_uint64_roundtrip,
    ``LeanNative.Proofs.Continuity.rt_llvm_ctor_set_get_uint64_offset_roundtrip,
    ``LeanNative.Proofs.Continuity.rt_llvm_is_exclusive_unmasked_mutant_refuted
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[WaveT4ObjShimsSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[WaveT4ObjShimsSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[WaveT4ObjShimsSpecLock] OK: interprocedural ObjPipe ByteMem & parsed lean.h runtime shims verified pure-kernel"

end LeanNative.Tests.WaveT4ObjShimsSpecLock
