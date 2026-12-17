import LeanNative.SPIRV.Proofs
import LeanNative.GPU.Tile.Proofs
import LeanNative.GPU.DSL
import LeanNative.GPU.LaunchProofs
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave 5 (`WaveNext5SPIRVTilesDSLSpecLock`)

Compile-time lock for the three Wave 5 parts:

* **5A - SPIR-V 1.5 compute backend** (`LeanNative.SPIRV.{Syntax,Binary,Eval,Proofs}`):
  a 40-opcode subset of the Khronos 899-instruction grammar
  (`SPIRV-Headers ce4f29cd5a7b810166292fcf2bb0f7fb9918c60e`), a binary codec with round-trip
  and mutant refutations, the header/entry-point predicates and the exact-integer `i32`
  vector-add evaluator.
* **5B - exact-integer tensor tile model** (`LeanNative.GPU.Tile.{Syntax,Eval,Proofs}`):
  Hopper `sm_90` / CDNA3 `gfx942` descriptors, the `m x n x k` exact-`Int` tile GEMM,
  TMA elementwise copy, `mbarrier` phase discipline, and cross-target agreement.
* **5C - unified `@[gpu_kernel]` host-launch DSL** (`LeanNative.GPU.{Ref,DSL,LaunchProofs}`):
  one typed `GPUKernelDecl` lowering to CUDA / Metal / SPIR-V / AMDGPU with a common
  `LaunchDesc`, `wellFormedLaunch` admission and the cross-backend agreement theorems.

Every locked theorem is registered in `AxiomAudit.pureKernelTheorems` and checked to depend
only on `{propext, Classical.choice, Quot.sound}`.
-/

namespace LeanNative.Tests.WaveNext5SPIRVTilesDSLSpecLock

open LeanNative.SPIRV LeanNative.GPU LeanNative.GPU.Tile LeanNative.GPU.DSL

/-! ## 5A - SPIR-V opcodes, codec and entry point -/

/-- The modelled opcode set has exactly 40 distinct constructors with distinct opcode words. -/
private theorem lock_spirv_opcode_count :
    SPIRVOpcode.all.length = 40 ∧
    SPIRVOpcode.all.Pairwise (fun a b => a ≠ b) ∧
    SPIRVOpcode.word .opExtension = 10 ∧
    SPIRVOpcode.word .opMemoryModel = 14 ∧
    SPIRVOpcode.word .opEntryPoint = 15 ∧
    SPIRVOpcode.word .opExecutionMode = 16 ∧
    SPIRVOpcode.word .opDecorate = 71 ∧
    SPIRVOpcode.word .opIAdd = 128 ∧
    SPIRVOpcode.word .opFunctionEnd = 56 := by
  refine ⟨codecDistinctOpcodes.1, codecDistinctOpcodes.2, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- The canonical `vecAdd` SPIR-V module is a well-formed 1.5 preamble whose entry point is
    the `OpFunction` with result id `6`. -/
private theorem lock_spirv_vecadd_module :
    checkSPIRVModule spvVecAddModule = true ∧
    entryPointId? spvVecAddModule = some 6 :=
  ⟨spvVecAddModule_checked, spvVecAddModule_entryPoint⟩

/-- The codec rejects a mutated magic number and a duplicate result id. -/
private theorem lock_spirv_mutants :
    (∀ m : SPIRVModule, checkSPIRVModule (badMagicModule m) = false) ∧
    checkSPIRVModule { exampleModule with instrs := duplicateResultIdInstrs } = false :=
  ⟨fun m => badMagicModule_rejected m, duplicateResultId_module_rejected⟩

/-! ## 5B - exact-integer tile primitives -/

/-- Hopper and CDNA3 tile descriptors are distinct shapes and agree on every tile output. -/
private theorem lock_tile_shapes_and_cross_target :
    hopperShape.m = 64 ∧ hopperShape.n = 16 ∧ hopperShape.k = 16 ∧
    cdna3Shape.m = 16 ∧ cdna3Shape.n = 16 ∧ cdna3Shape.k = 16 ∧
    hopperDescriptor.matches hopperShape = true ∧
    cdna3Descriptor.matches cdna3Shape = true ∧
    (∀ (K : Nat) (a b c : IntMat) (i j : Nat), i < 16 → j < 16 →
      evalWgmma K 64 16 a b c i j = evalMfma K 16 16 a b c i j) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    hopperDescriptor_matches, cdna3Descriptor_matches, ?_⟩
  intro K a b c i j hi hj
  rw [wgmma_eq_tileGemm K 64 16 a b c i j (by omega) hj,
    mfma_eq_tileGemm K 16 16 a b c i j hi hj]

/-- The exact-integer `2 x 2 x 2` witness: `A * B = [[19, 22], [43, 50]]`. -/
private theorem lock_tile_witness :
    evalWgmma 2 2 2 witnessA witnessB witnessC 0 0 = 19 ∧
    evalWgmma 2 2 2 witnessA witnessB witnessC 0 1 = 22 ∧
    evalWgmma 2 2 2 witnessA witnessB witnessC 1 0 = 43 ∧
    evalWgmma 2 2 2 witnessA witnessB witnessC 1 1 = 50 ∧
    evalMfma 2 2 2 witnessA witnessB witnessC 1 1 = 50 := wgmma_mfma_witness

/-- A single arrival on a two-arrival `mbarrier` still refuses the shared-tile read; a consumer
    that reads before the wait is refuted. -/
private theorem lock_mbarrier_discipline (smem : SharedMem) (sharedBase i n j : Nat) :
    readSharedTileAfterBarrier (mbarrierArrive (mbarrierInit 2)) false smem sharedBase i n j =
      .raceError "shared tile read before mbarrier phase completion" ∧
    readSharedTileBeforeWaitMutant smem sharedBase i n j ≠
      readSharedTileAfterBarrier (mbarrierInit 2) false smem sharedBase i n j :=
  ⟨mbarrier_one_arrival_not_ready smem sharedBase i n j,
    readSharedTileBeforeWaitMutant_disagrees 1 smem sharedBase i n j⟩

/-! ## 5C - `@[gpu_kernel]` DSL, lowering and cross-backend agreement -/

/-- The canonical kernels are well-formed `i32` declarations. -/
private theorem lock_canonical_kernels :
    vecAddKernel.wellFormed ∧ axpyKernel.wellFormed :=
  ⟨vecAddKernel_wellFormed, axpyKernel_wellFormed⟩

/-- Parametric: the Metal artifact of the vector-add kernel equals the host reference on every
    launch and every `alpha`. -/
private theorem lock_dsl_metal_symbolic (l : LaunchDesc) (alpha : Int) :
    evalMetalBackend vecAddKernel l alpha = launchRef vecAddKernel l alpha ∧
    evalMetalBackend axpyKernel l alpha = launchRef axpyKernel l alpha :=
  ⟨evalMetalBackend_vecAdd_eq_ref l alpha, evalMetalBackend_axpy_eq_ref l alpha⟩

/-- Parametric: the lowered SPIR-V word streams decode back to the lowered modules. -/
private theorem lock_dsl_spirv_decode (alpha : Int) :
    decodeSPV (lowerToSPVWords vecAddKernel) =
      some { header := { bound := 64 }, entryName := ""
             instrs := (lowerToSPIRV vecAddKernel).instrs } ∧
    decodeSPV (lowerToSPVWords axpyKernel alpha) =
      some { header := { bound := 64 }, entryName := ""
             instrs := (lowerToSPIRV axpyKernel alpha).instrs } :=
  ⟨dec_vecAdd, dec_axpy alpha⟩

/-- Kernel-certified concrete launch: all four backends agree with the host reference for the
    canonical vector-add kernel on the closed well-formed launch `canonLaunch`, whose heap
    includes negative `i32` inputs (`[40, -8]`). -/
private theorem lock_dsl_cross_backend :
    wellFormedLaunch vecAddKernel canonLaunch ∧
    evalCudaBackend vecAddKernel canonLaunch (-3) = launchRef vecAddKernel canonLaunch (-3) ∧
    evalMetalBackend vecAddKernel canonLaunch (-3) = launchRef vecAddKernel canonLaunch (-3) ∧
    evalSpirvBackend vecAddKernel canonLaunch (-3) = launchRef vecAddKernel canonLaunch (-3) ∧
    evalAmdgpuBackend vecAddKernel canonLaunch (-3) = launchRef vecAddKernel canonLaunch (-3) :=
  vecAdd_crossBackend_agrees

/-- Kernel-certified concrete launch: all four backends agree with the host reference for the
    canonical axpy kernel on `canonLaunch` with the negative `alpha = -3` (`[-12, 12]`). -/
private theorem lock_dsl_axpy :
    wellFormedLaunch axpyKernel canonLaunch ∧
    evalCudaBackend axpyKernel canonLaunch (-3) = launchRef axpyKernel canonLaunch (-3) ∧
    evalMetalBackend axpyKernel canonLaunch (-3) = launchRef axpyKernel canonLaunch (-3) ∧
    evalSpirvBackend axpyKernel canonLaunch (-3) = launchRef axpyKernel canonLaunch (-3) ∧
    evalAmdgpuBackend axpyKernel canonLaunch (-3) = launchRef axpyKernel canonLaunch (-3) :=
  axpy_i32_crossBackend_agrees

/-- The `add`→`sub` CUDA / Metal / SPIR-V artifacts and the AMDGPU entry symbol mutant are
    all refuted against the reference behavior. -/
private theorem lock_dsl_mutants :
    evalCudaSubMutant cudaSubMutantKernel canonLaunch (-3) = some [14, 2] ∧
    evalCudaSubMutant cudaSubMutantKernel canonLaunch (-3) ≠
      evalCudaArtifact vecAddKernel canonLaunch (-3) ∧
    evalMetalSubMutant vecAddKernel metalSubMutantKernel.body canonLaunch (-3) = some [-14, -2] ∧
    evalMetalSubMutant vecAddKernel metalSubMutantKernel.body canonLaunch (-3) ≠
      evalMetalArtifact vecAddKernel canonLaunch (-3) ∧
    evalSpirvSubMutant canonLaunch = some [-14, -2] ∧
    evalSpirvSubMutant canonLaunch ≠ evalSpirvArtifact vecAddKernel canonLaunch (-3) ∧
    isAmdgpuKernel vecAddKernel (amdgpuBadEntryMutant vecAddKernel) = false :=
  ⟨cudaSubMutant_disagrees.1, cudaSubMutant_disagrees.2,
   metalSubMutant_disagrees.1, metalSubMutant_disagrees.2,
   spirvSubMutant_disagrees.1, spirvSubMutant_disagrees.2,
   amdgpuBadEntryMutant_rejected.1⟩

/-- The aliased and out-of-bounds launch mutants are rejected by `wellFormedLaunch`. -/
private theorem lock_launch_mutants :
    ¬ wellFormedLaunch vecAddKernel
      (aliasedOutLaunch ⟨"a", 0, 4, fun _ => 0⟩ ⟨"b", 4, 4, fun _ => 0⟩) ∧
    ¬ wellFormedLaunch vecAddKernel shapeMismatchLaunch :=
  ⟨aliasedOutLaunch_not_wellFormed, oobLaunch_not_wellFormed⟩

-- The `#gpu_kernel` command elaborates a `GPUKernelDecl`-valued definition with the expected
-- operation.
#gpu_kernel specLockVecAdd : vecAdd (a, b, out)
#gpu_kernel specLockAxpy : axpy (a, b, out)

private theorem lock_command_syntax :
    specLockVecAdd.op = .vecAdd ∧ specLockAxpy.op = .axpy ∧
    specLockVecAdd.name = "specLockVecAdd" ∧ specLockAxpy.name = "specLockAxpy" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Axiom registration lock -/

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.SPIRV.decodeHeader_encodeHeader,
    ``LeanNative.SPIRV.UInt32_shiftLeft16,
    ``LeanNative.SPIRV.uint32_0xffff_toNat,
    ``LeanNative.SPIRV.instrHeaderWord_eq_add,
    ``LeanNative.SPIRV.instrHeaderWord_high,
    ``LeanNative.SPIRV.instrHeaderWord_low,
    ``LeanNative.SPIRV.decodeInstr_nil,
    ``LeanNative.SPIRV.decodeInstr_cons,
    ``LeanNative.SPIRV.decodeInstr_encodeInstr,
    ``LeanNative.SPIRV.decodeInstr_zeroWordCount_rejected,
    ``LeanNative.SPIRV.badMagic_refuted,
    ``LeanNative.SPIRV.zeroWordCount_refuted,
    ``LeanNative.SPIRV.zeroWordCountModule_decode_none,
    ``LeanNative.SPIRV.duplicateResultId_refuted,
    ``LeanNative.SPIRV.duplicateResultId_rejected,
    ``LeanNative.SPIRV.decodeSPV_encodeSPV_example,
    ``LeanNative.SPIRV.decodeInstrNonEmpty_append,
    ``LeanNative.SPIRV.decodeInstr_append_of_decodeInstr,
    ``LeanNative.SPIRV.decodeInstrs_encodeInstrs_aux,
    ``LeanNative.SPIRV.decodeInstrsAll_encodeInstrs,
    ``LeanNative.SPIRV.evalSPIRVKernel_badHeader,
    ``LeanNative.SPIRV.evalSPIRVKernel_noEntryPoint,
    ``LeanNative.SPIRV.badMagicModule_rejected,
    ``LeanNative.SPIRV.zeroWordCountModule_decodeSPV_none,
    ``LeanNative.SPIRV.constant_overwrites_seed,
    ``LeanNative.SPIRV.duplicateResultId_module_rejected,
    ``LeanNative.SPIRV.codecDistinctOpcodes,
    ``LeanNative.SPIRV.spvVecAddModule_header,
    ``LeanNative.SPIRV.spvVecAddModule_checked,
    ``LeanNative.SPIRV.spvVecAddModule_entryPoint,
    ``LeanNative.SPIRV.decodeSPV_encodeSPV_vecAddModule,
    ``LeanNative.SPIRV.evalSPIRVKernel_decodeSPV_vecAdd_witness,
    ``LeanNative.SPIRV.spvVecAddSubMutant_disagrees,
    ``LeanNative.SPIRV.opFunctionEnd_code_eq,
    ``LeanNative.SPIRV.opTypeVoid_code_eq,
    ``LeanNative.SPIRV.opTypeInt_code_eq,
    ``LeanNative.SPIRV.opTypeVector_code_eq,
    ``LeanNative.SPIRV.opTypeRuntimeArray_code_eq,
    ``LeanNative.SPIRV.opTypePointer_code_eq,
    ``LeanNative.SPIRV.opTypeFunction_code_eq,
    ``LeanNative.SPIRV.opConstant_code_eq,
    ``LeanNative.SPIRV.opVariable_code_eq,
    ``LeanNative.SPIRV.opFunction_code_eq,
    ``LeanNative.SPIRV.opLabel_code_eq,
    ``LeanNative.SPIRV.opIAdd_code_eq,
    ``LeanNative.SPIRV.opISub_code_eq,
    ``LeanNative.SPIRV.opIMul_code_eq,
    ``LeanNative.SPIRV.opBitwiseAnd_code_eq,
    ``LeanNative.SPIRV.opBitwiseOr_code_eq,
    ``LeanNative.SPIRV.opBitwiseXor_code_eq,
    ``LeanNative.SPIRV.opULessThan_code_eq,
    ``LeanNative.SPIRV.opControlBarrier_code_eq,
    ``LeanNative.SPIRV.opBranch_code_eq,
    ``LeanNative.SPIRV.opBranchConditional_code_eq,
    ``LeanNative.SPIRV.opSelectionMerge_code_eq,
    ``LeanNative.SPIRV.opReturn_code_eq,
    ``LeanNative.SPIRV.opMemoryModel_code_eq,
    ``LeanNative.SPIRV.opEntryPoint_code_eq,
    ``LeanNative.SPIRV.opExecutionMode_code_eq,
    ``LeanNative.SPIRV.opDecorate_code_eq,
    ``LeanNative.SPIRV.opExtension_code_eq,
    ``LeanNative.SPIRV.opExtInstImport_code_eq,
    ``LeanNative.GPU.DSL.vecAddKernel_wellFormed,
    ``LeanNative.GPU.DSL.axpyKernel_wellFormed,
    ``LeanNative.GPU.bmod32,
    ``LeanNative.GPU.i32Signed_i32Bits_bmod,
    ``LeanNative.GPU.i32Signed_i32Bits,
    ``LeanNative.GPU.decodeHeader_append,
    ``LeanNative.GPU.decodeSPV_roundtrip,
    ``LeanNative.GPU.decodeSPV_lower,
    ``LeanNative.GPU.lowerToSPIRV_vecAdd_checked,
    ``LeanNative.GPU.lowerToSPIRV_axpy_checked,
    ``LeanNative.GPU.dec_vecAdd,
    ``LeanNative.GPU.dec_axpy,
    ``LeanNative.GPU.mapM_some_map,
    ``LeanNative.GPU.mapM_eq_of_pointwise,
    ``LeanNative.GPU.metal_vecAdd_idx,
    ``LeanNative.GPU.metal_axpy_idx,
    ``LeanNative.GPU.evalMetalArtifact_vecAdd_eq,
    ``LeanNative.GPU.evalMetalArtifact_axpy_eq,
    ``LeanNative.GPU.evalMetalBackend_vecAdd_eq_ref,
    ``LeanNative.GPU.evalMetalBackend_axpy_eq_ref,
    ``LeanNative.GPU.canonLaunch_wellFormed,
    ``LeanNative.GPU.canonLaunch_wellFormed_axpy,
    ``LeanNative.GPU.overflowLaunch_agrees,
    ``LeanNative.GPU.metalMissingParam_rejected,
    ``LeanNative.GPU.canonLaunch_launchRef_vecAdd,
    ``LeanNative.GPU.canonLaunch_launchRef_axpy,
    ``LeanNative.GPU.canonLaunch_cuda_vecAdd,
    ``LeanNative.GPU.canonLaunch_metal_vecAdd,
    ``LeanNative.GPU.canonLaunch_spirv_vecAdd,
    ``LeanNative.GPU.canonLaunch_amdgpu_vecAdd,
    ``LeanNative.GPU.canonLaunch_cuda_axpy,
    ``LeanNative.GPU.canonLaunch_metal_axpy,
    ``LeanNative.GPU.canonLaunch_spirv_axpy,
    ``LeanNative.GPU.canonLaunch_amdgpu_axpy,
    ``LeanNative.GPU.vecAdd_crossBackend_agrees,
    ``LeanNative.GPU.axpy_i32_crossBackend_agrees,
    ``LeanNative.GPU.cudaSubMutant_disagrees,
    ``LeanNative.GPU.metalSubMutant_disagrees,
    ``LeanNative.GPU.spirvSubMutant_disagrees,
    ``LeanNative.GPU.amdgpuBadEntryMutant_rejected,
    ``LeanNative.GPU.aliasedOutLaunch_not_wellFormed,
    ``LeanNative.GPU.oobLaunch_not_wellFormed,
    ``LeanNative.GPU.aliased_launch_rejected,
    ``LeanNative.GPU.oob_launch_rejected,
    ``LeanNative.GPU.launchResultHeap_at,
    ``LeanNative.GPU.Tile.evalTileInstr_target_irrel,
    ``LeanNative.GPU.Tile.evalTileInstr_hopper,
    ``LeanNative.GPU.Tile.evalTileInstr_cdna3,
    ``LeanNative.GPU.Tile.evalTileProgram_nil,
    ``LeanNative.GPU.Tile.evalTileProgram_single_hopper,
    ``LeanNative.GPU.Tile.mbarrier_one_arrival_not_ready,
    ``LeanNative.GPU.Tile.evalTileInstr_crossTarget_agrees,
    ``LeanNative.GPU.Tile.wgmma_mfma_witness,
    ``LeanNative.GPU.Tile.hopperShape_k,
    ``LeanNative.GPU.Tile.cdna3Shape_k,
    ``LeanNative.GPU.Tile.hopperShape_mn,
    ``LeanNative.GPU.Tile.cdna3Shape_mn,
    ``LeanNative.GPU.Tile.hopperDescriptor_matches,
    ``LeanNative.GPU.Tile.cdna3Descriptor_matches,
    ``LeanNative.GPU.Tile.hopperDescriptor_lanes,
    ``LeanNative.GPU.Tile.cdna3Descriptor_lanes,
    ``LeanNative.GPU.Tile.tmaCopyTile_eq_elementwise,
    ``LeanNative.GPU.Tile.tmaCopyTile_below,
    ``LeanNative.GPU.Tile.tmaCopyTile_above,
    ``LeanNative.GPU.Tile.mbarrierInit_arrived,
    ``LeanNative.GPU.Tile.mbarrierInit_expected,
    ``LeanNative.GPU.Tile.mbarrier_arrive_count_ready,
    ``LeanNative.GPU.Tile.mbarrier_phase_ready_iff,
    ``LeanNative.GPU.Tile.mbarrierTryWait_not_ready,
    ``LeanNative.GPU.Tile.mbarrierTryWait_success,
    ``LeanNative.GPU.Tile.mbarrier_phase_prevents_read_before_arrive,
    ``LeanNative.GPU.Tile.mbarrierInit_read_refused,
    ``LeanNative.GPU.Tile.mbarrier_after_wait_read_ok,
    ``LeanNative.GPU.Tile.wgmma_eq_tileGemm,
    ``LeanNative.GPU.Tile.mfma_eq_tileGemm,
    ``LeanNative.GPU.Tile.wgmma_agrees_with_cdna3_mfma,
    ``LeanNative.GPU.Tile.tileGemmRef_succ,
    ``LeanNative.GPU.Tile.tileGemmRef_shift,
    ``LeanNative.GPU.Tile.tileGemmRef_zero,
    ``LeanNative.GPU.Tile.wgmma_witness_00,
    ``LeanNative.GPU.Tile.wgmma_witness_01,
    ``LeanNative.GPU.Tile.wgmma_witness_10,
    ``LeanNative.GPU.Tile.wgmma_witness_11,
    ``LeanNative.GPU.Tile.mfma_witness_11,
    ``LeanNative.GPU.Tile.witness_crossTarget_11_value,
    ``LeanNative.GPU.Tile.readSharedTileBeforeWaitMutant_disagrees,
    ``LeanNative.GPU.Tile.readSharedTileBeforeWaitMutant_refuted,
    ``LeanNative.GPU.Tile.wgmmaBeforeWaitMutant_refuted,
    ``LeanNative.GPU.Tile.staleTile_disagrees,
    ``LeanNative.GPU.Tile.wgmmaBeforeWaitMutant_witness,
    ``LeanNative.GPU.Tile.mbarrier_two_arrivals_phase
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[WaveNext5SpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[WaveNext5SpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[WaveNext5SpecLock] OK: SPIR-V + Tile + @[gpu_kernel] DSL theorems verified pure-kernel"

end LeanNative.Tests.WaveNext5SPIRVTilesDSLSpecLock
