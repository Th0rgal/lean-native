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
import LeanNative.Semantics.Wave1Specs
import LeanNative.Proofs.Wave1ClosureLoweringProofs
import LeanNative.Proofs.Wave1MutationLoweringProofs
import LeanNative.Proofs.Wave1SliceWorldLoweringProofs
import LeanNative.Semantics.Wave2Specs
import LeanNative.Proofs.Passes.CongruenceDagProofs
import LeanNative.Proofs.Passes.FirewallProofs
import LeanNative.Proofs.Passes.AiPccProofs
import LeanNative.Proofs.SimdLoweringProofs
import LeanNative.Proofs.Passes.DagEmbedProofs
import LeanNative.Proofs.Passes.AiPccJoinProofs
import LeanNative.Proofs.Passes.DagLandProofs
import LeanNative.Proofs.Passes.GuardVectorProofs

/-!
# In-Kernel Transitive Axiom Audit (`LeanNative.Proofs.AxiomAudit`)

Runs `Lean.collectAxioms` at compile time across all Wave 1B, Wave 2B, Wave 1, and Wave 2 spec-lock soundness, equivalence,
and two-sided mutant theorems, enforcing:
- `0 sorryAx`
- `0 native_decide` (`Lean.ofReduceBool`, `Lean.ofReduceNat`, `._native.native_decide.*`)
- `0 Lean.trustCompiler`
- Disjoint accounting between pure-kernel theorems (`only [propext, Classical.choice, Quot.sound]`)
  and `bv_decide` LRAT-certificate theorems (`._native.bv_decide.ax_*`, line-locked in `TRUSTED.md`).
- A direct `ConstantInfo` cone walk from the registered theorems, as defence in depth. It is
  redundant with `Lean.collectAxioms`: in v4.36 `CollectAxioms.collect` already enters definition,
  theorem and opaque values and the axiom summaries of imported modules. The collector loops stay
  authoritative and must not be removed on the strength of the cone walk. The walk follows each
  constant's type, its value (`ConstantInfo.value?` with `allowOpaque := true`), the constructor
  list of an inductive and the `all` list of a recursor, matching the edges of
  `ConstantInfo.getUsedConstantsAsSet`. It does not walk recursor rule right-hand sides.
  Axiom-grade declarations are screened against the registered allowlists wherever they are
  reached, and u-flagged or p-flagged declarations outside the toolchain boundary
  (`sysrootRoots`) are rejected; the walk fails closed on budget exhaustion.
- The toolchain boundary is decided by the root of the defining module's *name*
  (`Init`/`Lean`/`Std`/`Lake`), not by provenance: a module named under one of those roots is
  trusted and not entered.
- `@[implemented_by]` and `@[extern]` attributes are not inspected. They are runtime (compiler)
  dependencies, not kernel ones, and do not affect what the kernel checked.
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
  , ``LeanNative.Semantics.Wave1Specs.closureObj_header_unique
  , ``LeanNative.Semantics.Wave1Specs.closureApply_branches_disjoint
  , ``LeanNative.Semantics.Wave1Specs.closureApply_posContract
  , ``LeanNative.Semantics.Wave1Specs.baseIO_err_uninhabited
  , ``LeanNative.Semantics.Wave1Specs.omniEval_ret_inv
  , ``LeanNative.Semantics.Wave1Specs.omniEval_letLit_inv
  , ``LeanNative.Semantics.Wave1Specs.omniEval_cases_inv
  , ``LeanNative.Semantics.Wave1Specs.omniEval_allocNil_inv
  , ``LeanNative.Semantics.Wave1Specs.omniEval_alloc_inv
  , ``LeanNative.Semantics.Wave1Specs.closure_under_steps
  , ``LeanNative.Semantics.Wave1Specs.closureApply_underPosWitness
  , ``LeanNative.Semantics.Wave1Specs.closure_shared_inc
  , ``LeanNative.Semantics.Wave1Specs.closure_shared_dec
  , ``LeanNative.Semantics.Wave1Specs.closure_shared_alloc
  , ``LeanNative.Semantics.Wave1Specs.closureApply_sharedPosWitness
  , ``LeanNative.Semantics.Wave1Specs.closure_sat_steps
  , ``LeanNative.Semantics.Wave1Specs.sat_objs
  , ``LeanNative.Semantics.Wave1Specs.sat_scalars
  , ``LeanNative.Semantics.Wave1Specs.sat_alloc
  , ``LeanNative.Semantics.Wave1Specs.sat_ret_lookup
  , ``LeanNative.Semantics.Wave1Specs.closureApply_satPosWitness
  , ``LeanNative.Semantics.Wave1Specs.closure_chain_steps
  , ``LeanNative.Semantics.Wave1Specs.closureApply_chainPosWitness
  , ``LeanNative.Semantics.Wave1Specs.closure_over_chain
  , ``LeanNative.Semantics.Wave1Specs.closureApply_overPosWitness
  , ``LeanNative.Semantics.Wave1Specs.droppedCaptureMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.discardedPartialArgMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.satResult_closure
  , ``LeanNative.Semantics.Wave1Specs.wrongBodyClosureMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.unincrementedSharedCaptureMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.find_filter_other
  , ``LeanNative.Semantics.Wave1Specs.lookup_writeCell_other
  , ``LeanNative.Semantics.Wave1Specs.exclusiveWrite_writeCell
  , ``LeanNative.Semantics.Wave1Specs.heapObjSet_posWitness
  , ``LeanNative.Semantics.Wave1Specs.exclusiveObjSet_posWitness
  , ``LeanNative.Semantics.Wave1Specs.heapScalarSet_posWitness
  , ``LeanNative.Semantics.Wave1Specs.exclusiveScalarSet_posWitness
  , ``LeanNative.Semantics.Wave1Specs.heapTagSet_posWitness
  , ``LeanNative.Semantics.Wave1Specs.exclusiveTagSet_posWitness
  , ``LeanNative.Semantics.Wave1Specs.expandResetReuse_deepPosWitness
  , ``LeanNative.Semantics.Wave1Specs.expandResetReuse_sharedChildPosWitness
  , ``LeanNative.Semantics.Wave1Specs.expandResetReuseStep_posWitness
  , ``LeanNative.Semantics.Wave1Specs.map_fst_clampScalars
  , ``LeanNative.Semantics.Wave1Specs.scalarTys_beq_self
  , ``LeanNative.Semantics.Wave1Specs.expandResetReuseStep_eq_heapReuse
  , ``LeanNative.Semantics.Wave1Specs.expandResetReuse_refines_decAlloc
  , ``LeanNative.Semantics.Wave1Specs.aliasedInPlaceSetMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.aliasedInPlaceSetMutant_corrupts_observe
  , ``LeanNative.Semantics.Wave1Specs.doubleDecObjSetMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.preDecUafReuseMutant_dangles
  , ``LeanNative.Semantics.Wave1Specs.preDecUafReuseMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.aliasedScalarSetMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.aliasedTagSetMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.byteSlice_posWitness
  , ``LeanNative.Semantics.Wave1Specs.byteSlice_emptyPosWitness
  , ``LeanNative.Semantics.Wave1Specs.byteSliceContract_posWitness
  , ``LeanNative.Semantics.Wave1Specs.arraySlice_posWitness
  , ``LeanNative.Semantics.Wave1Specs.arraySlice_emptyPosWitness
  , ``LeanNative.Semantics.Wave1Specs.arraySliceContract_posWitness
  , ``LeanNative.Semantics.Wave1Specs.lookup_rc_pos
  , ``LeanNative.Semantics.Wave1Specs.arrayCowPushContract_posWitness
  , ``LeanNative.Semantics.Wave1Specs.arrayCowPush_sharedPtrPosWitness
  , ``LeanNative.Semantics.Wave1Specs.arrayCowPush_posWitness
  , ``LeanNative.Semantics.Wave1Specs.forgedSizeSliceMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.oobOffByOneSliceMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.danglingBaseSliceMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.aliasedArrayWriteMutant_corrupts_observe
  , ``LeanNative.Semantics.Wave1Specs.arrHeap_cowSteps
  , ``LeanNative.Semantics.Wave1Specs.aliasedArrayWriteMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.unincrementedCowPushMutant_corrupts_observe
  , ``LeanNative.Semantics.Wave1Specs.unincrementedCowPushMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.estBind_ok_allocates
  , ``LeanNative.Semantics.Wave1Specs.estBind_err_shortCircuits
  , ``LeanNative.Semantics.Wave1Specs.estErrObs_closed
  , ``LeanNative.Semantics.Wave1Specs.stripWorldAlt_idem
  , ``LeanNative.Semantics.Wave1Specs.stripWorldAltList_idem
  , ``LeanNative.Semantics.Wave1Specs.stripWorldCode_idem
  , ``LeanNative.Semantics.Wave1Specs.jpWorldIds_stripWorldAlt
  , ``LeanNative.Semantics.Wave1Specs.jpWorldIds_stripWorldAltList
  , ``LeanNative.Semantics.Wave1Specs.jpWorldIds_stripWorldCode
  , ``LeanNative.Semantics.Wave1Specs.jpWorldIds_eraseWorldCode
  , ``LeanNative.Semantics.Wave1Specs.eraseWorldDecl_posWitness
  , ``LeanNative.Semantics.Wave1Specs.ioCaller_disciplined
  , ``LeanNative.Semantics.Wave1Specs.ioJpDecl_disciplined
  , ``LeanNative.Semantics.Wave1Specs.ioProg_aligned
  , ``LeanNative.Semantics.Wave1Specs.ioJpProg_aligned
  , ``LeanNative.Semantics.Wave1Specs.misalignedCaller_not_aligned
  , ``LeanNative.Semantics.Wave1Specs.eraseWorldDecl_drops_token
  , ``LeanNative.Semantics.Wave1Specs.eraseWorld_refines
  , ``LeanNative.Semantics.Wave1Specs.eraseWorld_jp_refines
  , ``LeanNative.Semantics.Wave1Specs.unrewrittenCallErasureMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.nonUnitParamErasureMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.keptJpParamErasureMutant_not_contract
  , ``LeanNative.Semantics.Wave1Specs.estBind_decodesHeapResult
  , ``LeanNative.Semantics.Wave1Specs.swallowedErrorBindCode_not_refines
  , ``LeanNative.Semantics.Wave1Specs.replacedErrorBindCode_not_refines
  , ``LeanNative.Semantics.Wave2Specs.portableShapes_width
  , ``LeanNative.Semantics.Wave2Specs.toNat_lt_of_clamp
  , ``LeanNative.Semantics.Wave2Specs.unpackVec_packVec
  , ``LeanNative.Semantics.Wave2Specs.scalarTy_beq_self
  , ``LeanNative.Semantics.Wave2Specs.laneRef_laneFn
  , ``LeanNative.Semantics.Wave2Specs.laneRef_shiftFn
  , ``LeanNative.Semantics.Wave2Specs.zipWith_agrees
  , ``LeanNative.Semantics.Wave2Specs.simdLanewiseRef_contract
  , ``LeanNative.Semantics.Wave2Specs.simdShiftRef_contract
  , ``LeanNative.Semantics.Wave2Specs.extractInsertRef_contract
  , ``LeanNative.Semantics.Wave2Specs.shuffleRef_contract
  , ``LeanNative.Semantics.Wave2Specs.reduceRef_contract
  , ``LeanNative.Semantics.Wave2Specs.simdAdd_v4i32_posWitness
  , ``LeanNative.Semantics.Wave2Specs.simdShl_v16i8_maskedPosWitness
  , ``LeanNative.Semantics.Wave2Specs.simdExtractInsert_posWitness
  , ``LeanNative.Semantics.Wave2Specs.simdShuffle_posWitness
  , ``LeanNative.Semantics.Wave2Specs.simdReduce_posWitness
  , ``LeanNative.Semantics.Wave2Specs.packVec_v2i64_posWitness
  , ``LeanNative.Semantics.Wave2Specs.simdSplat_of_contracts
  , ``LeanNative.Semantics.Wave2Specs.crossLaneCarryAddMutant_not_contract
  , ``LeanNative.Semantics.Wave2Specs.unmaskedSimdShiftMutant_not_contract
  , ``LeanNative.Semantics.Wave2Specs.oobLaneExtractMutant_not_contract
  , ``LeanNative.Semantics.Wave2Specs.oobShuffleMaskMutant_not_contract
  , ``LeanNative.Semantics.Wave2Specs.droppedLaneReduceMutant_not_contract
  , ``LeanNative.Semantics.Wave2Specs.runLanes_perm
  , ``LeanNative.Semantics.Wave2Specs.writeCell_writeCell
  , ``LeanNative.Semantics.Wave2Specs.lookup_writeCell_self
  , ``LeanNative.Semantics.Wave2Specs.refLane_commute
  , ``LeanNative.Semantics.Wave2Specs.doubleBody_computes
  , ``LeanNative.Semantics.Wave2Specs.sumBody_computes
  , ``LeanNative.Semantics.Wave2Specs.gpuHeap_pre
  , ``LeanNative.Semantics.Wave2Specs.runLanes_anyOrder
  , ``LeanNative.Semantics.Wave2Specs.frameExcept_afterOut
  , ``LeanNative.Semantics.Wave2Specs.gpuMap_allOrdersPosWitness
  , ``LeanNative.Semantics.Wave2Specs.gpuStencil_allOrdersPosWitness
  , ``LeanNative.Semantics.Wave2Specs.oobGridThreadMutant_clobbersTail
  , ``LeanNative.Semantics.Wave2Specs.oobGridThreadMutant_not_contract
  , ``LeanNative.Semantics.Wave2Specs.aliasedInOutBufferMutant_corrupts_observe
  , ``LeanNative.Semantics.Wave2Specs.aliasedInOutBufferMutant_not_contract
  , ``LeanNative.Semantics.Wave2Specs.neighborExchange_barrier_contract
  , ``LeanNative.Semantics.Wave2Specs.neighborExchange_barrierPosWitness
  , ``LeanNative.Semantics.Wave2Specs.missingBarrierMutant_not_contract
  , ``LeanNative.Semantics.Wave2Specs.missingBarrierMutant_readsStale
  , ``LeanNative.Proofs.Wave1Closure.allocClosure_abi
  , ``LeanNative.Proofs.Wave1Closure.closureSet_abi
  , ``LeanNative.Proofs.Wave1Closure.applyShims_abi
  , ``LeanNative.Proofs.Wave1Closure.closureShims_reject_bad_abi
  , ``LeanNative.Proofs.Wave1Closure.alias_lowers_1to1
  , ``LeanNative.Proofs.Wave1Closure.pap_lowers_1to1
  , ``LeanNative.Proofs.Wave1Closure.apply_lowers_1to1
  , ``LeanNative.Proofs.Wave1Closure.closureModule_lowered
  , ``LeanNative.Proofs.Wave1Closure.closureModule_roundtrip
  , ``LeanNative.Proofs.Wave1Closure.closureModule_needs_target
  , ``LeanNative.Proofs.Wave1Closure.closureApplyStep_contract
  , ``LeanNative.Proofs.Wave1Closure.closureDecls_resolve
  , ``LeanNative.Proofs.Wave1Closure.under_lowers_1to1
  , ``LeanNative.Proofs.Wave1Closure.exact_lowers_1to1
  , ``LeanNative.Proofs.Wave1Closure.over_lowers_1to1
  , ``LeanNative.Proofs.Wave1Closure.exact_runs
  , ``LeanNative.Proofs.Wave1Closure.under_runs
  , ``LeanNative.Proofs.Wave1Closure.over_runs
  , ``LeanNative.Proofs.Wave1Closure.exactObs_closed
  , ``LeanNative.Proofs.Wave1Closure.omniEval_letOp_inv
  , ``LeanNative.Proofs.Wave1Closure.omniEval_callExtern_inv
  , ``LeanNative.Proofs.Wave1Closure.not_applyShim
  , ``LeanNative.Proofs.Wave1Closure.exactLowered_obs
  , ``LeanNative.Proofs.Wave1Closure.droppedSet_not_refines
  , ``LeanNative.Proofs.Wave1Closure.validIdent_of_check
  , ``LeanNative.Proofs.Wave1Closure.validHeaderStr_of_check
  , ``LeanNative.Proofs.Wave1Closure.verifyModuleRoundtrip_of_wf
  , ``LeanNative.Proofs.Wave1Closure.closureLLVM_wf
  , ``LeanNative.Proofs.Wave1Closure.closureModule_assembles
  , ``LeanNative.Proofs.Wave1Mutation.storeShims_abi
  , ``LeanNative.Proofs.Wave1Mutation.storeShims_reject_bad_abi
  , ``LeanNative.Proofs.Wave1Mutation.ssetShim_dispatch
  , ``LeanNative.Proofs.Wave1Mutation.ctorSetScalarShim_dispatch
  , ``LeanNative.Proofs.Wave1Mutation.byteSize_pos
  , ``LeanNative.Proofs.Wave1Mutation.scalarPaddingTys_bytes
  , ``LeanNative.Proofs.Wave1Mutation.ctorPaddingTys_bytes
  , ``LeanNative.Proofs.Wave1Mutation.ctorPaddingTys_bytes_rest
  , ``LeanNative.Proofs.Wave1Mutation.mut_lowers_1to1
  , ``LeanNative.Proofs.Wave1Mutation.mutLLVM_wf
  , ``LeanNative.Proofs.Wave1Mutation.mutModule_assembles
  , ``LeanNative.Proofs.Wave1Mutation.mutModule_lowered
  , ``LeanNative.Proofs.Wave1Mutation.mutModule_roundtrip
  , ``LeanNative.Proofs.Wave1Mutation.fooMk_reserves
  , ``LeanNative.Proofs.Wave1Mutation.slotAt_slotByteOff
  , ``LeanNative.Proofs.Wave1Mutation.slotByteOff_add_le
  , ``LeanNative.Proofs.Wave1Mutation.slotByteOff_of_ge
  , ``LeanNative.Proofs.Wave1Mutation.rtCtorSet_contract
  , ``LeanNative.Proofs.Wave1Mutation.scalarSetBySlot_contract
  , ``LeanNative.Proofs.Wave1Mutation.rtCtorSetTag_contract
  , ``LeanNative.Proofs.Wave1Mutation.mut_runs
  , ``LeanNative.Proofs.Wave1Mutation.mutObs_closed
  , ``LeanNative.Proofs.Wave1Mutation.scalarStoreShim_ne_usize
  , ``LeanNative.Proofs.Wave1Mutation.unreserved_not_refines
  , ``LeanNative.Proofs.Wave1Mutation.unguardedCtorSet_not_contract
  , ``LeanNative.Proofs.Wave1Mutation.unguardedCtorSet_corrupts_root
  , ``LeanNative.Transform.optimizeModuleCore_eq
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.externShimSym_byteArray_array_validated
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.byteArrayData_not_validated
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.byteUget_extCall_iff
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.arrayUget_extCall_iff
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.arrayPush_extCall_contract
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.byteUget_omniEval
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.arrayUget_omniEval
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.arrayPush_omniEval
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.classifyImpureType_lcVoid
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.keepArgs_length
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.stripWorldArgs_omits_unit
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.lowerImpureDecl_io_pair
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.lowerImpureDecl_io_jp
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.loweredIo_worldProgAligned
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.verifyModuleRoundtrip_of_wellFormed
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.sliceLL_wellFormed
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.sliceDecls_lowerDeclToFn
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.sliceLL_roundtrip
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.loweredIoLL_wellFormed
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.loweredIoDecls_lowerDeclToFn
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.loweredIoLL_roundtrip
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.unincrementedPush_lowered_not_post
  , ``LeanNative.Proofs.Wave1SliceWorldLoweringProofs.retainedWorld_not_aligned_and_rejected
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.evalGate_rejects_oversized
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.evalGate_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.withFallback_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.checkDagStep_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.runTrace_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.checkDagTrace_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.dagRewriteGate_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.demo_rewrite_certified
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.xor_self_needs_ctx
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.symm_refines_unsound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.cong_freeze_refines_unsound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.cong_freeze_split_rejected
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.oversized_witness_falls_back
  , ``LeanNative.Proofs.Passes.Firewall.iff
  , ``LeanNative.Proofs.Passes.Firewall.mono
  , ``LeanNative.Proofs.Passes.IndexedCut.chain_sound
  , ``LeanNative.Proofs.Passes.ite_elim_imp_sound
  , ``LeanNative.Proofs.Passes.bool_cond_elim_sound
  , ``LeanNative.Proofs.Passes.iterN_add
  , ``LeanNative.Proofs.Passes.iterNOpt_add
  , ``LeanNative.Proofs.Passes.runPow2_succ
  , ``LeanNative.Proofs.Passes.runPow2Opt_succ
  , ``LeanNative.Proofs.Passes.runPow2_eq_iterN
  , ``LeanNative.Proofs.Passes.runPow2Opt_eq_iterNOpt
  , ``LeanNative.Proofs.Passes.iterNOpt_fixed
  , ``LeanNative.Proofs.Passes.runPow2Opt_fixed
  , ``LeanNative.Proofs.Passes.iterN_succ_count
  , ``LeanNative.Proofs.Passes.runPow2_reaches_1024
  , ``LeanNative.Proofs.Passes.iterN_misses_1024
  , ``LeanNative.Proofs.Passes.postFixB_sound
  , ``LeanNative.Proofs.Passes.Reach_mem_of_postFix
  , ``LeanNative.Proofs.Passes.check_sound
  , ``LeanNative.Proofs.Passes.checkAll_sound
  , ``LeanNative.Proofs.Passes.witness_shiftMask
  , ``LeanNative.Proofs.Passes.shiftMask_witness
  , ``LeanNative.Proofs.SimdLowering.lanewiseCand_contract
  , ``LeanNative.Proofs.SimdLowering.extractInsertCand_contract
  , ``LeanNative.Proofs.SimdLowering.shuffleCand_contract
  , ``LeanNative.Proofs.SimdLowering.reduceCand_contract
  , ``LeanNative.Proofs.SimdLowering.shiftLane_facts
  , ``LeanNative.Proofs.SimdLowering.shiftCand_contract
  , ``LeanNative.Backend.SimdChoose.simdChoice_le_saturation
  , ``LeanNative.Backend.SimdChoose.simdPayoff_mono_ops
  , ``LeanNative.Proofs.SimdLowering.carryAddMutant_not_contract
  , ``LeanNative.Proofs.SimdLowering.unmaskedShiftMutant_not_contract
  , ``LeanNative.Proofs.SimdLowering.wrapExtractMutant_not_contract
  , ``LeanNative.Proofs.SimdLowering.wrapShuffleMutant_not_contract
  , ``LeanNative.Proofs.SimdLowering.dropLaneReduceMutant_not_contract
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.evalFrom_append
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.evalDag_append_lt
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.evalDag_push_size
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.embedOp_sound
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.embedBin_sound
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.embedCode_ext
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.embedCode_sound
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.embed_sound
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.embedded_ctx_holds
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.embed_gate_sound
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.xxhRound_embeds
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.xxhRound_rewrite_accepted
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.xxhRound_rewrite_sound
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.xxhRound_wrong_rewrite_rejected
  , ``LeanNative.Proofs.Passes.DagEmbedProofs.embed_rejects_unsupported
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.and_lowmask_eq
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.bitsUpper_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.dischargeCtx_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.ctxHolds_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.shift_bits
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.shift_mask_elim_discharged
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.freeze_shift_discharged
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.shift_mask_elim_needs_shiftLt
  , ``LeanNative.Proofs.Passes.checkAll_closed
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.ana_sound
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.certify_refines
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.certify_refines_top
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.gdA_sound
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.bind_sound
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.Abst.widen_sound
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.AEnv.widen_sound
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.Abst.widen_rank
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.witnessLoop_certified
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.witnessLoop_refines
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.mutant_mask127_guard_kept
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.mutant_forged_invariant_rejected
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.doublingLoop_certified
  , ``LeanNative.Proofs.Passes.guardOkB_sound
  , ``LeanNative.Proofs.Passes.AGuard.checkB_soundN
  , ``LeanNative.Proofs.Passes.Abst.reduce_sound
  , ``LeanNative.Proofs.Passes.Abst.join_sound
  , ``LeanNative.Proofs.Passes.mutant_and_bound_too_tight
  , ``LeanNative.Proofs.Passes.mutant_ofNat_unclamped
  , ``LeanNative.Proofs.Passes.mutant_wint_leB_swapped
  , ``LeanNative.Proofs.Passes.checkAll_guards_hold
  , ``LeanNative.Proofs.Passes.mutant_open_cfg_rejected
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.obsClosed_word
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.termWitnessLoop_evaluates
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.termMutantLoop_evaluates
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.termWitnessLoop_certified
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.termWitnessLoop_refines_evaluates
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.termMutantLoop_not_refines
  , ``LeanNative.Proofs.Passes.AiPccJoinProofs.termWitnessLoop_unreachable_not_refines
  , ``LeanNative.Proofs.Passes.DagLandProofs.withAdmission_sound
  , ``LeanNative.Proofs.Passes.DagLandProofs.withAdmission_false
  , ``LeanNative.Proofs.Passes.DagLandProofs.embedOp_binOp
  , ``LeanNative.Proofs.Passes.DagLandProofs.nodeVar_var
  , ``LeanNative.Proofs.Passes.DagLandProofs.nodeVar_nonVar
  , ``LeanNative.Proofs.Passes.DagLandProofs.shiftSrc_spec
  , ``LeanNative.Proofs.Passes.DagLandProofs.nodeAt_of_get
  , ``LeanNative.Proofs.Passes.DagLandProofs.BInv.skip
  , ``LeanNative.Proofs.Passes.DagLandProofs.BInv.bind
  , ``LeanNative.Proofs.Passes.DagLandProofs.backNode_sound
  , ``LeanNative.Proofs.Passes.DagLandProofs.backFrom_sound
  , ``LeanNative.Proofs.Passes.DagLandProofs.backMap_sound
  , ``LeanNative.Proofs.Passes.DagLandProofs.wordEnv_agree
  , ``LeanNative.Proofs.Passes.DagLandProofs.backMap_embed_roundtrip
  , ``LeanNative.Proofs.Passes.DagLandProofs.backMap_embed_equivOn
  , ``LeanNative.Proofs.Passes.DagLandProofs.landWith_sound
  , ``LeanNative.Proofs.Passes.DagLandProofs.landCodeWith_sound
  , ``LeanNative.Proofs.Passes.DagLandProofs.landWith_refused
  , ``LeanNative.Proofs.Passes.orConj_refuted
  , ``LeanNative.Proofs.Passes.laxUniqueGuard_refuted
  , ``LeanNative.Proofs.Passes.zextAsSext_refuted
  , ``LeanNative.Proofs.Passes.DagLandProofs.operand_inputs
  , ``LeanNative.Proofs.Passes.DagLandProofs.operand_binds_none
  , ``LeanNative.Proofs.Passes.DagLandProofs.embedBin_inputs
  , ``LeanNative.Proofs.Passes.DagLandProofs.embedBin_binds
  , ``LeanNative.Proofs.Passes.DagLandProofs.evalPrimOp_embedOp_words
  , ``LeanNative.Proofs.Passes.DagLandProofs.mapM_pair
  , ``LeanNative.Proofs.Passes.DagLandProofs.embedCode_typed
  , ``LeanNative.Proofs.Passes.DagLandProofs.embed_inputs_typed
  , ``LeanNative.Proofs.Passes.DagLandProofs.embedCode_jps_indep
  , ``LeanNative.Proofs.Passes.DagLandProofs.landOr_embedded_refines
  , ``LeanNative.Proofs.Passes.DagLandProofs.landOr_none
  , ``LeanNative.Proofs.Passes.DagLandProofs.landJps_nil
  , ``LeanNative.Proofs.Passes.DagLandProofs.landJps_cons
  , ``LeanNative.Proofs.Passes.DagLandProofs.landJps_filter
  , ``LeanNative.Proofs.Passes.DagLandProofs.landJps_find
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesAlts_fst
  , ``LeanNative.Proofs.Passes.DagLandProofs.matchCases_mapAlt
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesWith_cases_code
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesWith_sound_jps
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesWith_sound
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesWith_refinesOn
  , ``LeanNative.Proofs.Passes.DagLandProofs.landWith_refused_landed
  , ``LeanNative.Proofs.Passes.DagLandProofs.landOr_refused
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesWith_refused
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesAlts_refused
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesWith_not_admitted
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesWith_not_admitted_landed
  , ``LeanNative.Proofs.Passes.DagLandProofs.embedCode_prog_indep
  , ``LeanNative.Proofs.Passes.DagLandProofs.landOr_embedded_refines_prog
  , ``LeanNative.Proofs.Passes.DagLandProofs.landSubConesWith_sound_prog
  , ``LeanNative.Proofs.Passes.DagLandProofs.find?_landDagModule
  , ``LeanNative.Proofs.Passes.DagLandProofs.landDagModule_decl
  , ``LeanNative.Proofs.Passes.DagLandProofs.landDagModule_none
  , ``LeanNative.Proofs.Passes.DagLandProofs.landDagModule_sound
  , ``LeanNative.Proofs.Passes.DagLandProofs.landDagModule_refinesOn
  , ``LeanNative.Proofs.Passes.DagLandProofs.landDagModule_not_admitted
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

/-- Module roots shipped with the toolchain distribution. Constants defined in these modules are
accepted at the boundary and not traversed into; everything else (this repository's own modules,
and locally elaborated constants, whose module index is `none`) is walked and screened. The
exemption is based on the module name only, not on where the module came from. -/
def sysrootRoots : List Name := [`Init, `Lean, `Std, `Lake]

/-- The defining module of a constant, when it was imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx]?
  | none => none

/-- A constant sits inside the toolchain boundary when its defining module's name has one of
`sysrootRoots` as its root (a name check, not a provenance check). A locally elaborated constant
is outside the boundary. -/
def isSysrootConst (env : Environment) (n : Name) : Bool :=
  match moduleOf? env n with
  | some m => sysrootRoots.contains m.getRoot
  | none => false

/-- Flag screening for a constant outside the toolchain boundary: declarations the kernel admits
without a checked witness for their equations must not be reachable from a registered theorem. -/
def screenFlagged (ci : ConstantInfo) : Option String :=
  if ci.isUnsafe then some "u-flagged declaration"
  else if ci.isPartial then some "p-flagged declaration"
  else none

/-- Axiom-grade screening, applied wherever the cone walk reaches a constant, including inside
opaque and theorem values. This duplicates the collector's own traversal (defence in depth).
Only the registered pure axioms and the LRAT certificate pattern are admitted. -/
def screenAxiomGrade (ci : ConstantInfo) : Option String :=
  match ci with
  | .axiomInfo v =>
    if allowedPureAxioms.contains v.name || isAllowedBvDecideAxiom v.name then none
    else some "unregistered axiom-grade declaration"
  | _ => none

/-- Fueled worklist walk from the worklist through types, values (read with
`allowOpaque := true`, as the collector also does), inductive constructor lists and recursor
`all` lists; recursor rule right-hand sides are not walked. Toolchain-boundary constants are classified
and not entered; budget exhaustion is itself a reported violation. `implemented_by` and `extern`
targets are not followed (runtime, not kernel, dependencies). -/
def coneViolations (env : Environment) :
    Nat → List Name → NameSet → List (Name × String) → List (Name × String)
  | 0, worklist, _, acc =>
    if worklist.isEmpty then acc.reverse
    else ((`fuel, "walk budget exhausted with constants left to screen") :: acc).reverse
  | _ + 1, [], _, acc => acc.reverse
  | fuel + 1, n :: rest, visited, acc =>
    if visited.contains n then
      coneViolations env fuel rest visited acc
    else
      let visited := visited.insert n
      match env.find? n with
      | none => coneViolations env fuel rest visited ((n, "no declaration found") :: acc)
      | some ci =>
        match screenAxiomGrade ci with
        | some reason => coneViolations env fuel rest visited ((n, reason) :: acc)
        | none =>
          if isSysrootConst env n then
            coneViolations env fuel rest visited acc
          else
            match screenFlagged ci with
            | some reason => coneViolations env fuel rest visited ((n, reason) :: acc)
            | none =>
              let fromType := ci.type.getUsedConstants.toList
              let fromValue :=
                match ci.value? (allowOpaque := true) with
                | some v => v.getUsedConstants.toList
                | none => []
              let fromDecl :=
                match ci with
                | .inductInfo v => v.ctors
                | .recInfo v => v.all
                | _ => []
              coneViolations env fuel (fromType ++ fromValue ++ fromDecl ++ rest) visited acc

/-- Run the cone walk (type, value, constructor-list and recursor-`all` edges) from `roots`, sharing one visited set across roots. -/
def auditCone (env : Environment) (roots : List Name) : List (Name × String) :=
  coneViolations env 1000000 roots {} []

/-- Render cone violations for the audit error message. -/
def renderConeViolations (vs : List (Name × String)) : String :=
  String.intercalate ", " (vs.map fun p => s!"{p.1} ({p.2})")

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
  let coneVs := auditCone env (pureKernelTheorems ++ bvDecideTheorems)
  unless coneVs.isEmpty do
    throwError "[AxiomAudit] cone audit rejected {coneVs.length} reachable constant(s): {renderConeViolations coneVs}"
  logInfo m!"[AxiomAudit] Verified {pureKernelTheorems.length} pure-kernel theorems + {bvDecideTheorems.length} bv_decide-LRAT theorems (0 sorryAx, 0 native_decide, 0 trustCompiler) + cone audit (defence in depth) over type/value/ctor/rec edges"

#verify_lean_native_axioms

end LeanNative.Proofs
