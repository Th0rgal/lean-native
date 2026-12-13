import Lean
import LeanNative.Proofs.RV32Leaf
import LeanNative.Proofs.RV32Memory
import LeanNative.Proofs.RV32Block
import LeanNative.Proofs.RV32Scalar
import LeanNative.Proofs.RV32ByteCopy
import LeanNative.Proofs.RV32BufferMutants
import LeanNative.Proofs.RV32ChecksumMutants
import LeanNative.Proofs.RV32XorMutants
import LeanNative.Proofs.RV32FoldBytesMutants
import LeanNative.Proofs.RV32CounterCopies
import LeanNative.Proofs.RV32WriteSource
import LeanNative.Semantics.RV32WriteSetup
import LeanNative.Proofs.RV32WriteLoopMutants
import LeanNative.Proofs.RV32CallStack
import LeanNative.Proofs.RV32NestedStack
import LeanNative.Proofs.RV32Spill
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
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.ValNormPost
import LeanNative.Proofs.Passes.WordPeepholeRules2
import LeanNative.Proofs.Passes.WordPeepholeFacts
import LeanNative.Proofs.Passes.PerceusRC
import LeanNative.Proofs.Passes.WordPeepholePass
import LeanNative.Proofs.Passes.UnboxDeadTupleReject
import LeanNative.Proofs.Passes.HeapRename
import LeanNative.Proofs.Passes.HeapRenameEnv
import LeanNative.Proofs.Passes.HeapRenameOps
import LeanNative.Proofs.Passes.HeapRenameRc
import LeanNative.Proofs.Passes.HeapRcFuel
import LeanNative.Proofs.Passes.OmniEvalRename
import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Proofs.Passes.UnboxElim
import LeanNative.Proofs.Passes.UnboxElimSound
import LeanNative.Proofs.Passes.UnboxFacts
import LeanNative.Proofs.Passes.UnboxLookup
import LeanNative.Proofs.Passes.UnboxCases
import LeanNative.Proofs.Passes.UnboxSimJP
import LeanNative.Proofs.Passes.UnboxSimOps
import LeanNative.Proofs.Passes.UnboxSimAlloc
import LeanNative.Proofs.Passes.UnboxSim
import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.PerceusReuseReject
import LeanNative.Proofs.Passes.PerceusFrag
import LeanNative.Proofs.Passes.PerceusAliasReject
import LeanNative.Proofs.Passes.PerceusCancel
import LeanNative.Proofs.Passes.PerceusSimJP
import LeanNative.Proofs.Passes.PerceusSim
import LeanNative.Proofs.Passes.PerceusPass
import LeanNative.Proofs.Passes.InlineDanglingReject
import LeanNative.Proofs.Passes.InlineShiftEnv
import LeanNative.Proofs.Passes.InlineShift
import LeanNative.Proofs.Passes.InlComp
import LeanNative.Proofs.Lowering.LowerCallMod
import LeanNative.Proofs.Lowering.PipeLower
import LeanNative.Proofs.Lowering.PipeLowerDecl
import LeanNative.Proofs.Ingest.IngestCert
import LeanNative.Proofs.Lowering.ObjDec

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
  [ ``LeanNative.RV32Leaf.alu_return
  , ``LeanNative.RV32Block.validate
  , ``LeanNative.RV32Scalar.compile_correct
  , ``LeanNative.RV32Scalar.infer_correct
  , ``LeanNative.RV32Scalar.source_correct
  , ``LeanNative.RV32Scalar.Refines.loaded
  , ``LeanNative.RV32Scalar.loaded_iff_bytes
  , ``LeanNative.RV32Scalar.image_loaded
  , ``LeanNative.RV32Scalar.aligned_mask
  , ``LeanNative.RV32Scalar.BoundedImplements.abi
  , ``LeanNative.RV32Scalar.BoundedImplements.place
  , ``LeanNative.RV32Scalar.prefix_loaded
  , ``LeanNative.RV32Scalar.Placed.firstExit
  , ``LeanNative.RV32Scalar.FirstExit.unique
  , ``LeanNative.RV32Kernels.reversed_minimum
  , ``LeanNative.RV32Kernels.loop_extent
  , ``LeanNative.RV32Kernels.rerouted_correct
  , ``LeanNative.RV32Kernels.rejects_mutations
  , ``LeanNative.RV32Scalar.Implements.loaded
  , ``LeanNative.RV32Scalar.fetch_loaded
  , ``LeanNative.RV32Scalar.Refines.bounded
  , ``LeanNative.RV32Scalar.Implements.toBounded
  , ``LeanNative.RV32Scalar.branch_correct
  , ``LeanNative.RV32Scalar.branch_source_correct
  , ``LeanNative.RV32Scalar.scalar_block
  , ``LeanNative.RV32Scalar.run_loaded
  , ``LeanNative.RV32Scalar.Bounded.loaded
  , ``LeanNative.RV32Scalar.Bounded.prepend
  , ``LeanNative.RV32Scalar.decision_correct
  , ``LeanNative.RV32Scalar.prefix_source_correct
  , ``LeanNative.RV32Kernels.cappedSum_correct
  , ``LeanNative.RV32Kernels.mixedMax_correct
  , ``LeanNative.RV32Kernels.rotate_correct
  , ``LeanNative.RV32Kernels.maskedRotate_correct
  , ``LeanNative.RV32Kernels.reorder_correct
  , ``LeanNative.RV32Scalar.return_run
  , ``LeanNative.RV32Scalar.counted_run
  , ``LeanNative.RV32Scalar.decrements_correct
  , ``LeanNative.RV32Scalar.counted_source_correct
  , ``LeanNative.RV32Scalar.counted_bounded
  , ``LeanNative.RV32Scalar.prefixed_counted_correct
  , ``LeanNative.RV32Kernels.seededFold_correct
  , ``LeanNative.RV32Kernels.boundedHash_correct
  , ``LeanNative.RV32Kernels.wrong_seed
  , ``LeanNative.RV32Kernels.foldDown_correct
  , ``LeanNative.RV32Kernels.hashDown_correct
  , ``LeanNative.RV32Kernels.foldDown_placed
  , ``LeanNative.RV32Kernels.foldDown_firstExit
  , ``LeanNative.RV32Kernels.stub_wrong_result
  , ``LeanNative.RV32Kernels.alignment_boundary
  , ``LeanNative.RV32ByteCopy.destination_eq
  , ``LeanNative.RV32ByteCopy.frame
  , ``LeanNative.RV32ByteCopy.reg_frame
  , ``LeanNative.RV32ByteCopy.validate
  , ``LeanNative.RV32ByteCopy.infer_correct
  , ``LeanNative.RV32ByteCopy.decode_pair
  , ``LeanNative.RV32ByteCopy.reject_pair
  , ``LeanNative.RV32ByteCopy.alias_pair
  , ``LeanNative.RV32ByteCopy.asymmetric_access
  , ``LeanNative.RV32Permissions.step_same
  , ``LeanNative.RV32Permissions.run_same
  , ``LeanNative.RV32Permissions.copy_exact
  , ``LeanNative.RV32Permissions.copy_failure
  , ``LeanNative.RV32CopyRange.copy_separate
  , ``LeanNative.RV32CopyRange.Prefix.protected_byte
  , ``LeanNative.RV32CopyRange.code_preserved
  , ``LeanNative.RV32CopyRange.run_prefix
  , ``LeanNative.RV32CopyRange.copy_correct
  , ``LeanNative.RV32CopyRange.copy_two_checked
  , ``LeanNative.RV32CopyRange.copy_mutants
  , ``LeanNative.RV32CopyRange.range_edges
  , ``LeanNative.RV32CopyRange.checkCopy_loaded
  , ``LeanNative.RV32CopyDenied.first_denied
  , ``LeanNative.RV32CopyDenied.copy_failure
  , ``LeanNative.RV32Permissions.run_frame
  , ``LeanNative.RV32Permissions.run_widen
  , ``LeanNative.RV32Permissions.code_preserved
  , ``LeanNative.RV32Buffers.second_store_denied
  , ``LeanNative.RV32ReadLoaded.step_loaded
  , ``LeanNative.RV32WriteLoaded.step_loaded
  , ``LeanNative.RV32Permissions.step_loaded
  , ``LeanNative.RV32Permissions.run_loaded
  , ``LeanNative.RV32Permissions.firstExit
  , ``LeanNative.RV32Permissions.FirstExit.earliest
  , ``LeanNative.RV32Permissions.FirstExit.unique
  , ``LeanNative.RV32Call.prologue
  , ``LeanNative.RV32Call.slot_bounds
  , ``LeanNative.RV32Call.epilogue
  , ``LeanNative.RV32Call.epilogue_loaded
  , ``LeanNative.RV32Call.frame_push
  , ``LeanNative.RV32Call.covers_mapped
  , ``LeanNative.RV32Call.Chain.runs
  , ``LeanNative.RV32Call.nested_correct
  , ``LeanNative.RV32Call.Mapped.extends_overlay
  , ``LeanNative.RV32Call.Nested.firstExit
  , ``LeanNative.RV32Call.Nested.unique
  , ``LeanNative.RV32Call.access_all
  , ``LeanNative.RV32Permissions.step_extends
  , ``LeanNative.RV32Permissions.run_extends
  , ``LeanNative.RV32Permissions.Within.earliest
  , ``LeanNative.RV32NestedImages.wrong_source
  , ``LeanNative.RV32Call.Chain.length
  , ``LeanNative.RV32Call.Chain.entry
  , ``LeanNative.RV32Call.slotByte_nat
  , ``LeanNative.RV32Call.slotByte_eq_iff
  , ``LeanNative.RV32Call.access_iff_bytes
  , ``LeanNative.RV32Call.access_iff_split
  , ``LeanNative.RV32NestedImages.padded_sections
  , ``LeanNative.RV32NestedImages.wrong_entry
  , ``LeanNative.RV32NestedImages.wrong_inner_spill
  , ``LeanNative.RV32NestedImages.tagged_correct
  , ``LeanNative.RV32NestedImages.adjusted_correct
  , ``LeanNative.RV32NestedImages.tagged_wrong_result
  , ``LeanNative.RV32NestedImages.adjusted_wrong_result
  , ``LeanNative.RV32NestedImages.bumped_wrong_result
  , ``LeanNative.RV32NestedImages.lowered_wrong_result
  , ``LeanNative.RV32NestedImages.bumped_correct
  , ``LeanNative.RV32NestedImages.lowered_correct
  , ``LeanNative.RV32NestedImages.protected_nested
  , ``LeanNative.RV32NestedImages.inner_spill_denied
  , ``LeanNative.RV32NestedImages.misdirected_call
  , ``LeanNative.RV32Permissions.failed_more
  , ``LeanNative.RV32Call.contains_loaded
  , ``LeanNative.RV32Call.source_correct
  , ``LeanNative.RV32Call.validate
  , ``LeanNative.RV32CallImages.mix_placed
  , ``LeanNative.RV32CallImages.mix2_placed
  , ``LeanNative.RV32CallImages.adjusted_correct
  , ``LeanNative.RV32CallImages.tagged_correct
  , ``LeanNative.RV32CallImages.adjusted_wrong_result
  , ``LeanNative.RV32CallImages.tagged_wrong_result
  , ``LeanNative.RV32CallImages.protected_call
  , ``LeanNative.RV32CallImages.wrong_spill_not_implements
  , ``LeanNative.RV32CallImages.wrapping_callee_not_implements
  , ``LeanNative.RV32Checksum.internal_link
  , ``LeanNative.RV32Checksum.Placed.firstExit
  , ``LeanNative.RV32FoldBytes.source_correct
  , ``LeanNative.RV32FoldBytes.prefixRep_iff
  , ``LeanNative.RV32FoldBytes.prefix_of_represents
  , ``LeanNative.RV32FoldBytes.mapped_reads
  , ``LeanNative.RV32FoldBytes.mapped_denied
  , ``LeanNative.RV32FoldBytes.mapped_prefix
  , ``LeanNative.RV32Kernels.reroutedMv_correct
  , ``LeanNative.RV32Kernels.preCopy_correct
  , ``LeanNative.RV32Kernels.counter_copy_checks
  , ``LeanNative.RV32WriteLoop.Recurrence.result
  , ``LeanNative.RV32WriteLoop.copy_recurrence
  , ``LeanNative.RV32WriteLoop.xor_recurrence
  , ``LeanNative.RV32WriteLoop.store_correct
  , ``LeanNative.RV32WriteLoop.stores_correct
  , ``LeanNative.RV32WriteLoop.stores_frame
  , ``LeanNative.RV32WriteLoop.zero_run
  , ``LeanNative.RV32WriteLoop.setup_run
  , ``LeanNative.RV32WriteLoop.finish_run
  , ``LeanNative.RV32WriteLoop.iteration
  , ``LeanNative.RV32WriteLoop.run_isolated
  , ``LeanNative.RV32WriteLoop.source_correct
  , ``LeanNative.RV32WriteLoop.copyBytes_placed
  , ``LeanNative.RV32WriteLoop.xorBytes_placed
  , ``LeanNative.RV32WriteLoop.copyBytes___redArg_placed
  , ``LeanNative.RV32WriteLoop.xorBytes___redArg_placed
  , ``LeanNative.RV32WriteLoop.xor_not_copy
  , ``LeanNative.RV32WriteLoop.zero_no_access
  , ``LeanNative.RV32WriteLoop.overlap_excluded
  , ``LeanNative.RV32FoldBytes.fold_failure
  , ``LeanNative.RV32FoldBytes.validate
  , ``LeanNative.RV32FoldBytes.Placed.unique
  , ``LeanNative.RV32FoldBytes.sumBytes_placed
  , ``LeanNative.RV32FoldBytes.xorBytes_placed
  , ``LeanNative.RV32FoldBytes.sumBytes___redArg_placed
  , ``LeanNative.RV32FoldBytes.xorBytes___redArg_placed
  , ``LeanNative.RV32FoldBytes.mulBytes_placed
  , ``LeanNative.RV32FoldBytes.mulBytes___redArg_placed
  , ``LeanNative.RV32FoldBytes.commutedSum_placed
  , ``LeanNative.RV32FoldBytes.commutedSum___redArg_placed
  , ``LeanNative.RV32FoldBytes.xor_not_sum
  , ``LeanNative.RV32FoldBytes.zero_no_read
  , ``LeanNative.RV32FoldBytes.denied_second_read
  , ``LeanNative.RV32Xor.Placed.firstExit
  , ``LeanNative.RV32Xor.xor_failure
  , ``LeanNative.RV32Xor.partial_write_before_denial
  , ``LeanNative.RV32CopyRange.MappedPrefix.extend
  , ``LeanNative.RV32Checksum.matches_correct
  , ``LeanNative.RV32Transform.load_step
  , ``LeanNative.RV32Transform.store_step
  , ``LeanNative.RV32Transform.scan_correct
  , ``LeanNative.RV32Xor.source_correct
  , ``LeanNative.RV32Xor.swapped_spec
  , ``LeanNative.RV32Xor.xorOne_placed
  , ``LeanNative.RV32Xor.xorTwo_placed
  , ``LeanNative.RV32Xor.xorFour_placed
  , ``LeanNative.RV32Xor.xorEight_placed
  , ``LeanNative.RV32Xor.xorOne___redArg_placed
  , ``LeanNative.RV32Xor.xorTwo___redArg_placed
  , ``LeanNative.RV32Xor.xorFour___redArg_placed
  , ``LeanNative.RV32Xor.xorEight___redArg_placed
  , ``LeanNative.RV32Xor.concrete
  , ``LeanNative.RV32Xor.one_runs
  , ``LeanNative.RV32Xor.protected_two
  , ``LeanNative.RV32Xor.stale_a1
  , ``LeanNative.RV32Xor.post_store_read
  , ``LeanNative.RV32Xor.or_not_xor
  , ``LeanNative.RV32Xor.wrong_source
  , ``LeanNative.RV32Checksum.eval_append
  , ``LeanNative.RV32Checksum.covers_correct
  , ``LeanNative.RV32Checksum.Tracks.write
  , ``LeanNative.RV32Checksum.xor_step
  , ``LeanNative.RV32Checksum.load_step
  , ``LeanNative.RV32Checksum.return_step
  , ``LeanNative.RV32Checksum.scan_correct
  , ``LeanNative.RV32Checksum.source_correct
  , ``LeanNative.RV32Checksum.Placed.execution
  , ``LeanNative.RV32Checksum.checksum_failure
  , ``LeanNative.RV32Checksum.missing_second
  , ``LeanNative.RV32Checksum.duplicate_wrong
  , ``LeanNative.RV32Checksum.different_suffix
  , ``LeanNative.RV32Checksum.balanced_placed
  , ``LeanNative.RV32Checksum.reversed_placed
  , ``LeanNative.RV32Checksum.shuffled_placed
  , ``LeanNative.RV32Checksum.balanced___redArg_placed
  , ``LeanNative.RV32Checksum.reversed___redArg_placed
  , ``LeanNative.RV32Checksum.shuffled___redArg_placed
  , ``LeanNative.RV32Checksum.coverage_order
  , ``LeanNative.RV32Checksum.checksumOne_placed
  , ``LeanNative.RV32Checksum.checksumTwo_placed
  , ``LeanNative.RV32Checksum.checksumFour_placed
  , ``LeanNative.RV32Checksum.checksumEight_placed
  , ``LeanNative.RV32Checksum.checksumOne___redArg_placed
  , ``LeanNative.RV32Checksum.checksumTwo___redArg_placed
  , ``LeanNative.RV32Checksum.checksumFour___redArg_placed
  , ``LeanNative.RV32Checksum.checksumEight___redArg_placed
  , ``LeanNative.RV32Checksum.two_runs
  , ``LeanNative.RV32Checksum.duplicate_read
  , ``LeanNative.RV32Checksum.rejected
  , ``LeanNative.RV32Buffers.source_correct
  , ``LeanNative.RV32Buffers.placed_correct
  , ``LeanNative.RV32Buffers.copyOne_placed
  , ``LeanNative.RV32Buffers.copyTwo_placed
  , ``LeanNative.RV32Buffers.copyFour_placed
  , ``LeanNative.RV32Buffers.copyOne___redArg_placed
  , ``LeanNative.RV32Buffers.copyTwo___redArg_placed
  , ``LeanNative.RV32Buffers.copyFour___redArg_placed
  , ``LeanNative.RV32Buffers.suffix_clobber
  , ``LeanNative.RV32Buffers.partial_prefix
  , ``LeanNative.RV32Buffers.invalid_placement
  , ``LeanNative.RV32Buffers.Implements.protected_run
  , ``LeanNative.RV32Buffers.protected_example
  , ``LeanNative.RV32Buffers.copyOne_correct
  , ``LeanNative.RV32Buffers.copyTwo_correct
  , ``LeanNative.RV32Buffers.copyFour_correct
  , ``LeanNative.RV32Buffers.wrong_source
  , ``LeanNative.RV32Buffers.wrong_store
  , ``LeanNative.RV32Buffers.wrong_definition
  , ``LeanNative.RV32Buffers.rejected_images
  , ``LeanNative.RV32Kernels.minimum_correct
  , ``LeanNative.RV32Kernels.maximum_correct
  , ``LeanNative.RV32Kernels.difference_correct
  , ``LeanNative.RV32Kernels.wrong_direction
  , ``LeanNative.RV32Kernels.rejected_branches
  , ``LeanNative.RV32Kernels.mix_correct
  , ``LeanNative.RV32Kernels.mix2_correct
  , ``LeanNative.RV32Kernels.product_correct
  , ``LeanNative.RV32Kernels.rejected_images
  , ``LeanNative.RV32Kernels.wrong_operand
  , ``LeanNative.RV32Spill.validate
  , ``LeanNative.RV32Spill.spill_witness
  , ``LeanNative.RV32Spill.spill_mutants
  , ``LeanNative.RV32Block.block_witness
  , ``LeanNative.RV32Block.shift_witness
  , ``LeanNative.RV32Block.block_mutants
  , ``LeanNative.RV32Block.mixed_reloads
  , ``LeanNative.RV32Block.reload_mutants
  , ``LeanNative.RV32Memory.lift_run
  , ``LeanNative.RV32Memory.load_next
  , ``LeanNative.RV32Memory.word_next
  , ``LeanNative.RV32Memory.word_roundtrip
  , ``LeanNative.RV32Memory.word_mutants
  , ``LeanNative.RV32Memory.load_witness
  , ``LeanNative.RV32Memory.load_x0_witness
  , ``LeanNative.RV32Memory.load_denied
  , ``LeanNative.RV32Memory.load_signed_opcode_mutant
  , ``LeanNative.RV32Word.load_store
  , ``LeanNative.RV32Word.store_other
  , ``LeanNative.RV32Word.load_congr
  , ``LeanNative.RV32Memory.stack_next
  , ``LeanNative.RV32Memory.stack_roundtrip
  , ``LeanNative.RV32Memory.stack_reject
  , ``LeanNative.RV32Memory.stack_offset_mutant
  , ``LeanNative.RV32Memory.reg_next
  , ``LeanNative.RV32Memory.store_next
  , ``LeanNative.RV32Memory.run_append
  , ``LeanNative.RV32Memory.lift_mapped
  , ``LeanNative.RV32Memory.mapped_append
  , ``LeanNative.RV32Memory.compact_next
  , ``LeanNative.RV32Memory.compact_jump
  , ``LeanNative.RV32Memory.compact_fields
  , ``LeanNative.RV32Memory.compact_mutants
  , ``LeanNative.RV32Memory.run_frame
  , ``LeanNative.RV32Memory.mappedRun_frame
  , ``LeanNative.RV32Memory.run_widen
  , ``LeanNative.RV32Memory.mappedRun_widen
  , ``LeanNative.RV32Memory.widen_store_witness
  , ``LeanNative.RV32Memory.mapped_widen_boundary
  , ``LeanNative.RV32Memory.write_frame
  , ``LeanNative.RV32Memory.store_witness
  , ``LeanNative.RV32Memory.store_denied
  , ``LeanNative.RV32Memory.store_mutant
  , ``LeanNative.RV32Leaf.run_next
  , ``LeanNative.RV32Leaf.advance
  , ``LeanNative.RV32Leaf.ori_witness
  , ``LeanNative.RV32Leaf.ori_mutants
  , ``LeanNative.RV32Leaf.signedBranch_witness
  , ``LeanNative.RV32Leaf.signedBranch_mutants
  , ``LeanNative.RV32Leaf.signedBranch_step
  , ``LeanNative.RV32Leaf.branch_step
  , ``LeanNative.RV32Leaf.equality_step
  , ``LeanNative.RV32Leaf.run_append
  , ``LeanNative.RV32Leaf.equality_fields
  , ``LeanNative.RV32Leaf.equality_mutant
  , ``LeanNative.RV32Leaf.cli_witness
  , ``LeanNative.RV32Leaf.cli_mutant
  , ``LeanNative.RV32Leaf.clui_witness
  , ``LeanNative.RV32Leaf.clui_mutant
  , ``LeanNative.RV32Leaf.cadd_witness
  , ``LeanNative.RV32Leaf.cadd_mutant
  , ``LeanNative.RV32Leaf.auipc_witness
  , ``LeanNative.RV32Leaf.srli_fields
  , ``LeanNative.RV32Leaf.srli_invalid
  , ``LeanNative.RV32Leaf.srli_witness
  , ``LeanNative.RV32Leaf.srli_mutant
  , ``LeanNative.RV32Leaf.shift_fields
  , ``LeanNative.RV32Leaf.shift_invalid
  , ``LeanNative.RV32Leaf.shift_witness
  , ``LeanNative.RV32Leaf.aluImm_witness
  , ``LeanNative.RV32Leaf.immediate_mutants
  , ``LeanNative.RV32Leaf.auipc_mutant
  , ``LeanNative.RV32Leaf.jal_step
  , ``LeanNative.RV32Leaf.jal_fields
  , ``LeanNative.RV32Leaf.jal_witness
  , ``LeanNative.RV32Leaf.jal_mutants
  , ``LeanNative.RV32Leaf.jal_zero
  , ``LeanNative.RV32Leaf.jalr_alias_witness
  , ``LeanNative.RV32Leaf.jalr_alias_mutant
  , ``LeanNative.RV32Leaf.leaf_reserved_fields
  , ``LeanNative.RV32Leaf.branch_taken
  , ``LeanNative.RV32Leaf.branch_fallthrough
  , ``LeanNative.RV32Leaf.inverted_branch
  , ``LeanNative.RV32Leaf.backwards_branch
  , ``LeanNative.RV32Leaf.immediate_fields
  , ``LeanNative.RV32Leaf.caddi16sp_boundaries
  , ``LeanNative.RV32Leaf.caddi16sp_fields
  , ``LeanNative.RV32Leaf.caddi16sp_reserved_zero
  , ``LeanNative.RV32Leaf.candi_witness
  , ``LeanNative.RV32Leaf.candi_mutants
  , ``LeanNative.RV32Leaf.arithmetic_witness
  , ``LeanNative.RV32Leaf.arithmetic_mutants
  , ``LeanNative.RV32Leaf.caddi16sp_field_mutants
  , ``LeanNative.RV32Leaf.caddi16sp_witness
  , ``LeanNative.RV32Leaf.caddi16sp_mutant
  , ``LeanNative.RV32Leaf.jump_mutant
  , ``LeanNative.RV32Leaf.validate
  , ``LeanNative.RV32Leaf.compare_witness
  , ``LeanNative.RV32Leaf.reversed_operands
  , ``LeanNative.RV32Leaf.invalid_return
  , ``LeanNative.RV32Leaf.missing_byte
  , ``LeanNative.Semantics.ExternSerial.empty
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
  -- Track A (Lean-Native Prover mission): ModRefines, ValNorm, WordPeephole rules/facts, PerceusRC
  , ``LeanNative.Proofs.Passes.ModRefines.ModRefines.refl
  , ``LeanNative.Proofs.Passes.ModRefines.ModRefines.trans
  , ``LeanNative.Proofs.Passes.ModRefines.ModRefines.foldl
  , ``LeanNative.Proofs.Passes.ModRefines.optimizeModuleCore_refines_of_passes
  , ``LeanNative.Proofs.Passes.ModRefines.retLitMutant_not_modRefines
  , ``LeanNative.Proofs.Passes.ValNorm.clamp_clamp
  , ``LeanNative.Proofs.Passes.ValNorm.valNorm_word_clamp
  , ``LeanNative.Proofs.Passes.ValNorm.valNorm_word_zero
  , ``LeanNative.Proofs.Passes.ValNorm.valNorm_bool
  , ``LeanNative.Proofs.Passes.ValNorm.clamp_intMin
  , ``LeanNative.Proofs.Passes.ValNorm.lookupScalarAtByte_clamp
  , ``LeanNative.Proofs.Passes.ValNorm.lookup_mem
  , ``LeanNative.Proofs.Passes.ValNorm.evalPrimOp_norm
  , ``LeanNative.Proofs.Passes.ValNorm.lookup_norm
  , ``LeanNative.Proofs.Passes.ValNorm.bind_norm
  , ``LeanNative.Proofs.Passes.ValNorm.mapM_norm
  , ``LeanNative.Proofs.Passes.ValNorm.bindParamList_norm
  , ``LeanNative.Proofs.Passes.ValNorm.foldl_bind_norm
  , ``LeanNative.Proofs.Passes.ValNorm.writeCell_norm
  , ``LeanNative.Proofs.Passes.ValNorm.eraseCell_norm
  , ``LeanNative.Proofs.Passes.ValNorm.lookup_objs_norm
  , ``LeanNative.Proofs.Passes.ValNorm.heapAlloc_norm
  , ``LeanNative.Proofs.Passes.ValNorm.heapRcInc_norm
  , ``LeanNative.Proofs.Passes.ValNorm.heapRcDec_norm_step
  , ``LeanNative.Proofs.Passes.ValNorm.heapRcDec_norm_aux
  , ``LeanNative.Proofs.Passes.ValNorm.heapRcDec_norm
  , ``LeanNative.Proofs.Passes.ValNorm.heapReuse_norm
  , ``LeanNative.Proofs.Passes.ValNorm.matchCases_norm
  , ``LeanNative.Proofs.Passes.ValNorm.jpsNorm_filter
  , ``LeanNative.Proofs.Passes.ValNorm.jpsNorm_find
  , ``LeanNative.Proofs.Passes.ValNorm.evalLit_norm
  , ``LeanNative.Proofs.Passes.ValNorm.extNorm_none
  , ``LeanNative.Proofs.Passes.ValNorm.OmniEval.norm_post
  , ``LeanNative.Proofs.Passes.ValNorm.addZeroCases_peephole
  , ``LeanNative.Proofs.Passes.ValNorm.addZeroCases_unnormalized_not_refines
  , ``LeanNative.Proofs.Passes.ValNorm.unnormalized_word
  , ``LeanNative.Proofs.Passes.WordClamp.mask64_toNat
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_toNat
  , ``LeanNative.Proofs.Passes.WordClamp.pow_dvd
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_eq_iff
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_add
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_mul
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_sub
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_neg
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_not
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_xor
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_and
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_or
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_idem
  , ``LeanNative.Proofs.Passes.WordClamp.shiftMask_and_mask
  , ``LeanNative.Proofs.Passes.WordClamp.one_shl_eq
  , ``LeanNative.Proofs.Passes.WordClamp.one_shl_toNat
  , ``LeanNative.Proofs.Passes.WordClamp.tmpShift_toNat
  , ``LeanNative.Proofs.Passes.WordClamp.pow2Search_spec
  , ``LeanNative.Proofs.Passes.WordClamp.exactPow2Shift_spec
  , ``LeanNative.Proofs.Passes.WordClamp.pow_lt_64
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_mul_pow2
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_udiv_pow2
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_urem_pow2
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_xor_left
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_xor_cancel_right
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_xor_cancel_left
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_not_not
  , ``LeanNative.Proofs.Passes.WordClamp.clamp_neg_neg
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.sty_beq
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.find_key
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.lookupFact_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.lookupConst_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.lookupAnyConst_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.mapM2
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.step_copy
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.step_lit
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.inv_word2
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.inv_word1
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.step_same
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.add_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.one_shl_ne_zero
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.sameVar
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.sub_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.mul_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.clamp_ite
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.clamp_zero
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.udiv_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.urem_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.clamp_or_mask
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.clamp_mask
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.mapM1
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.band_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.bor_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.bxor_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.shl_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.lshr_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.not_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.neg_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.select_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.rewriteOp_sound
  , ``LeanNative.Proofs.Passes.PerceusRC.writeCell_writeCell
  , ``LeanNative.Proofs.Passes.PerceusRC.lookup_writeCell_self
  , ``LeanNative.Proofs.Passes.PerceusRC.heapRcInc_zero
  , ``LeanNative.Proofs.Passes.PerceusRC.heapRcDec_zero
  , ``LeanNative.Proofs.Passes.PerceusRC.heapRcInc_add
  , ``LeanNative.Proofs.Passes.PerceusRC.OmniEval.rcInc_zero_elim
  , ``LeanNative.Proofs.Passes.PerceusRC.OmniEval.rcDec_zero_elim
  , ``LeanNative.Proofs.Passes.PerceusRC.OmniEval.rcInc_merge
  , ``LeanNative.Proofs.Passes.PerceusRC.rcInc_zero_refinesOn
  , ``LeanNative.Proofs.Passes.PerceusRC.rcDec_zero_refinesOn
  , ``LeanNative.Proofs.Passes.PerceusRC.rcInc_merge_refinesOn
  , ``LeanNative.Proofs.Passes.PerceusRC.perceus_elides_rcInc_zero
  , ``LeanNative.Proofs.Passes.PerceusRC.perceus_elides_rcDec_zero
  , ``LeanNative.Proofs.Passes.PerceusRC.perceus_merges_rcInc
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.lb_ne
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.lb_self
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.mem_eraseFact
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factHolds_bind_other
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factsSound_nil
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factsSound_erase
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factsSound_erase_same
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factsSound_bind
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factHolds_lit
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factHolds_word
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factHolds_copy
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factHolds_bxor
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factHolds_not
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.factHolds_neg
  -- Track A: WordPeephole simulation and PassSound, Unbox dead-tuple rejection
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.foldl_max_ge_init
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.le_foldl_max
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.foldl_maxf_ge_init
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.le_foldl_maxf
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.agree_bind
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.agree_bind_high
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.agree_foldl_bind
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.agree_bindParamList
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.mapM_congr
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.agree_mapM
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.agree_scalars
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.agree_evalGuard
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.frame_trans
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.frame_mono
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.frame_bind
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.frame_foldl_bind
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.frame_bindParamList
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.mem_foldl_erase
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.factHolds_frame
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.factsSound_foldl_erase_frame
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.frame_bind_same
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.copy_inv
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.rewriteOp_litThenOp
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.peepholeCode_mono
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.peepholeAlt_mono
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.peepholeAltList_mono
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.peepholeOpt_mono
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.jpFacts_eq
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.jpRel_id
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.jpsRel_filter
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.jpsRel_find
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.matchCases_sim
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.find_runDecl
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.find_runDecl_none
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.runDecl_body
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.runDecl_params
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.body_lt_maxVar
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.factHolds_litClamp
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.evalLit_clamp
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.opFacts_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.scalars_bound
  , ``LeanNative.Proofs.Passes.WordPeepholeSim.peepholeCode_sim
  , ``LeanNative.Proofs.Passes.WordPeepholePass.wordPeephole_passSound
  , ``LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
  , ``LeanNative.Proofs.Passes.WordPeepholePass.wordPeephole_passSound_witness
  , ``LeanNative.Proofs.Passes.WordPeepholePass.wordPeephole_not_passSound_unnormalized
  , ``LeanNative.Proofs.Passes.UnboxDeadTupleReject.addrExt_normalizing
  , ``LeanNative.Proofs.Passes.UnboxDeadTupleReject.unbox_deadTuple
  , ``LeanNative.Proofs.Passes.UnboxDeadTupleReject.unbox_not_passSound_addrExt
  -- Track A (Lean-Native Prover mission): HeapRename/OmniEvalRename, UnboxScalarTuple, PerceusReuse, InlineCases
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.bound
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.corr
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.fixes
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.inj
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.isLive_eq
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.liveO
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.liveR
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.n0O
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.n0R
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.nodupO
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.nodupR
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.posO
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.posR
  , ``LeanNative.Proofs.Passes.HeapRename.aext_refl
  , ``LeanNative.Proofs.Passes.HeapRename.aext_trans
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_mono
  , ``LeanNative.Proofs.Passes.HeapRename.evalPrimOp_long_noPtr
  , ``LeanNative.Proofs.Passes.HeapRename.evalPrimOp_noPtr_indep
  , ``LeanNative.Proofs.Passes.HeapRename.evalPrimOp_noPtr_res
  , ``LeanNative.Proofs.Passes.HeapRename.evalPrimOp_ptr_rel
  , ``LeanNative.Proofs.Passes.HeapRename.evalPrimOp_rel
  , ``LeanNative.Proofs.Passes.HeapRename.find_filter_ne
  , ``LeanNative.Proofs.Passes.HeapRename.lookup_eraseCell_ne
  , ``LeanNative.Proofs.Passes.HeapRename.lookup_eraseCell_self
  , ``LeanNative.Proofs.Passes.HeapRename.lookup_none_rel
  , ``LeanNative.Proofs.Passes.HeapRename.lookup_rel
  , ``LeanNative.Proofs.Passes.HeapRename.lookup_writeCell_ne
  , ``LeanNative.Proofs.Passes.HeapRename.lookup_writeCell_self
  , ``LeanNative.Proofs.Passes.HeapRename.optValRel_cases
  , ``LeanNative.Proofs.Passes.HeapRename.optValRel_mono
  , ``LeanNative.Proofs.Passes.HeapRename.valRel_cases
  , ``LeanNative.Proofs.Passes.HeapRename.valRel_mono
  , ``LeanNative.Proofs.Passes.HeapRename.valRel_nonptr
  , ``LeanNative.Proofs.Passes.HeapRename.valRel_refl_nonptr
  , ``LeanNative.Proofs.Passes.HeapRename.valWellFormed_rel
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_append
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_getElem?
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_length
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_mono
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_noPtr
  , ``LeanNative.Proofs.Passes.HeapRename.bindParamList_rel
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_bind
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_bind'
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_bind_dead
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_lookup
  , ``LeanNative.Proofs.Passes.HeapRename.evalGuard_rel
  , ``LeanNative.Proofs.Passes.HeapRename.evalLit_ne_ptr
  , ``LeanNative.Proofs.Passes.HeapRename.filter_nil_contains
  , ``LeanNative.Proofs.Passes.HeapRename.filter_true'
  , ``LeanNative.Proofs.Passes.HeapRename.foldl_bind_rel
  , ``LeanNative.Proofs.Passes.HeapRename.length_eq_of_beq
  , ``LeanNative.Proofs.Passes.HeapRename.lookup_map_rel
  , ``LeanNative.Proofs.Passes.HeapRename.mapM_rel
  , ``LeanNative.Proofs.Passes.HeapRename.mapM_some_mono
  , ``LeanNative.Proofs.Passes.HeapRename.matchCases_rel
  , ``LeanNative.Proofs.Passes.HeapRename.scalars_rel
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_refl_words
  , ``LeanNative.Proofs.Passes.HeapRename.HeapRel.length_eq
  , ``LeanNative.Proofs.Passes.HeapRename.all_wf_rel
  , ``LeanNative.Proofs.Passes.HeapRename.cellsPos_eraseCell
  , ``LeanNative.Proofs.Passes.HeapRename.cellsPos_writeCell
  , ``LeanNative.Proofs.Passes.HeapRename.heapAlloc_rel
  , ``LeanNative.Proofs.Passes.HeapRename.heapAlloc_rel'
  , ``LeanNative.Proofs.Passes.HeapRename.heapRel_erase
  , ``LeanNative.Proofs.Passes.HeapRename.heapRel_write
  , ``LeanNative.Proofs.Passes.HeapRename.keysNodup_eraseCell
  , ``LeanNative.Proofs.Passes.HeapRename.keysNodup_writeCell
  , ``LeanNative.Proofs.Passes.HeapRename.length_le_of_inj
  , ``LeanNative.Proofs.Passes.HeapRename.live_of_mem_keys
  , ``LeanNative.Proofs.Passes.HeapRename.mem_keys_of_live
  , ``LeanNative.Proofs.Passes.HeapRename.nodup_filter_keys
  , ``LeanNative.Proofs.Passes.HeapRename.objRel_mono
  , ``LeanNative.Proofs.Passes.HeapRename.optObjRel_mono
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecAux_rel
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecAux_rel_of
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecList_rel
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecList_rel_of
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDec_rel
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcInc_rel
  , ``LeanNative.Proofs.Passes.HeapRename.heapReuse_rel
  , ``LeanNative.Proofs.Passes.HeapRename.lookup_rc_pos
  , ``LeanNative.Proofs.Passes.HeapRename.eraseCell_length_lt
  , ``LeanNative.Proofs.Passes.HeapRename.filter_ne_length_lt
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecAux_fuel
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecAux_fuel_of
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecAux_length_le
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecAux_length_le_of
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecList_fuel
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecList_fuel_of
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecList_length_le
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDecList_length_le_of
  , ``LeanNative.Proofs.Passes.HeapRename.heapRcDec_of_aux
  , ``LeanNative.Proofs.Passes.HeapRename.mem_keys_of_lookup
  , ``LeanNative.Proofs.Passes.HeapRename.writeCell_length_le
  , ``LeanNative.Proofs.Passes.HeapRename.altsRel_of_mem
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_nil
  , ``LeanNative.Proofs.Passes.HeapRename.lift_mono
  , ``LeanNative.Proofs.Passes.HeapRename.omniEval_rename
  , ``LeanNative.Proofs.Passes.HeapRename.rjpRel_id
  , ``LeanNative.Proofs.Passes.HeapRename.rjpRel_mono
  , ``LeanNative.Proofs.Passes.HeapRename.rjpsRel_filter
  , ``LeanNative.Proofs.Passes.HeapRename.rjpsRel_find
  , ``LeanNative.Proofs.Passes.HeapRename.rjpsRel_mono
  , ``LeanNative.Proofs.Passes.HeapRename.samePat_refl
  , ``LeanNative.Proofs.Passes.HeapRename.usesVarAltList_mem
  , ``LeanNative.Proofs.Passes.HeapRename.usesVarAlt_body
  , ``LeanNative.Proofs.Passes.HeapRename.amapComp_of
  , ``LeanNative.Proofs.Passes.HeapRename.amapComp_some
  , ``LeanNative.Proofs.Passes.HeapRename.denoteAux_rel
  , ``LeanNative.Proofs.Passes.HeapRename.denoteListAux_rel
  , ``LeanNative.Proofs.Passes.HeapRename.denote_dead
  , ``LeanNative.Proofs.Passes.HeapRename.denote_rel
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_bound_self
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_init
  , ``LeanNative.Proofs.Passes.HeapRename.envRel_self
  , ``LeanNative.Proofs.Passes.HeapRename.heapRel_comp
  , ``LeanNative.Proofs.Passes.HeapRename.heapRel_init
  , ``LeanNative.Proofs.Passes.HeapRename.heapRel_self
  , ``LeanNative.Proofs.Passes.HeapRename.idBelow_of_lt
  , ``LeanNative.Proofs.Passes.HeapRename.idBelow_some
  , ``LeanNative.Proofs.Passes.HeapRename.lift_comp
  , ``LeanNative.Proofs.Passes.HeapRename.lift_obsClosed
  , ``LeanNative.Proofs.Passes.HeapRename.obsEquiv_of_heapRel
  , ``LeanNative.Proofs.Passes.HeapRename.rjpRel_self
  , ``LeanNative.Proofs.Passes.HeapRename.rjpsRel_self
  , ``LeanNative.Proofs.Passes.HeapRename.root_rel
  , ``LeanNative.Proofs.Passes.HeapRename.valRel_comp
  , ``LeanNative.Proofs.Passes.HeapRename.valRel_self
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_comp
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_id_of_bound
  , ``LeanNative.Proofs.Passes.HeapRename.valsRel_self
  , ``LeanNative.Proofs.Passes.UnboxElim.evalPrimOp_lookup
  , ``LeanNative.Proofs.Passes.UnboxElim.evalPrimOp_ptr_lookup
  , ``LeanNative.Proofs.Passes.UnboxElim.ghostRcDecAux
  , ``LeanNative.Proofs.Passes.UnboxElim.ghostRcDecAux_of
  , ``LeanNative.Proofs.Passes.UnboxElim.ghostRcDecList_of
  , ``LeanNative.Proofs.Passes.UnboxElim.ghost_erase
  , ``LeanNative.Proofs.Passes.UnboxElim.ghost_erase_rel
  , ``LeanNative.Proofs.Passes.UnboxElim.ghost_write
  , ``LeanNative.Proofs.Passes.UnboxElim.valRel_id_eq
  , ``LeanNative.Proofs.Passes.UnboxElim.valsRel_id_eq
  , ``LeanNative.Proofs.Passes.UnboxElim.valsRel_id_ptr
  , ``LeanNative.Proofs.Passes.UnboxElim.elim_sound
  , ``LeanNative.Proofs.Passes.UnboxElim.filter_cons_ne
  , ``LeanNative.Proofs.Passes.UnboxElim.foldr_rcDec_eval
  , ``LeanNative.Proofs.Passes.UnboxElim.idBelow_bound
  , ``LeanNative.Proofs.Passes.UnboxElim.mapM_bind_notin
  , ``LeanNative.Proofs.Passes.UnboxElim.usesVar_foldr_rcDec
  , ``LeanNative.Proofs.Passes.UnboxSim.boxFact_congr
  , ``LeanNative.Proofs.Passes.UnboxSim.heapAlloc_cell
  , ``LeanNative.Proofs.Passes.UnboxSim.heapAlloc_keep
  , ``LeanNative.Proofs.Passes.UnboxSim.mapM_bind_notin'
  , ``LeanNative.Proofs.Passes.UnboxSim.mapM_congr'
  , ``LeanNative.Proofs.Passes.UnboxSim.mem_erase_box
  , ``LeanNative.Proofs.Passes.UnboxSim.mem_erase_tuple
  , ``LeanNative.Proofs.Passes.UnboxSim.mem_foldl_erase_box
  , ``LeanNative.Proofs.Passes.UnboxSim.mem_foldl_erase_tuple
  , ``LeanNative.Proofs.Passes.UnboxSim.sty_beq_self
  , ``LeanNative.Proofs.Passes.UnboxSim.sty_eq_of_beq
  , ``LeanNative.Proofs.Passes.UnboxSim.tupleFact_congr
  , ``LeanNative.Proofs.Passes.UnboxSim.tupleFact_heap
  , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_bind
  , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_bindBox
  , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_bindTuple
  , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_clear
  , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_empty
  , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_erase
  , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_erase_list
  , ``LeanNative.Proofs.Passes.UnboxSim.ufacts_heap
  , ``LeanNative.Proofs.Passes.UnboxSim.valWellFormed_writeCell
  , ``LeanNative.Proofs.Passes.UnboxSim.find_tuple
  , ``LeanNative.Proofs.Passes.UnboxSim.heapRcInc_keep
  , ``LeanNative.Proofs.Passes.UnboxSim.heapReuse_cell
  , ``LeanNative.Proofs.Passes.UnboxSim.lookupBox_fact
  , ``LeanNative.Proofs.Passes.UnboxSim.lookupObjField_fact
  , ``LeanNative.Proofs.Passes.UnboxSim.lookupScalarField_fact
  , ``LeanNative.Proofs.Passes.UnboxSim.lookupScalarVar_mirror
  , ``LeanNative.Proofs.Passes.UnboxSim.mapM_getElem?
  , ``LeanNative.Proofs.Passes.UnboxSim.mapM_length'
  , ``LeanNative.Proofs.Passes.UnboxSim.scRead_some
  , ``LeanNative.Proofs.Passes.UnboxSim.altBody_unboxAlt
  , ``LeanNative.Proofs.Passes.UnboxSim.altsRel_unbox
  , ``LeanNative.Proofs.Passes.UnboxSim.bindParamList_lookup_notin
  , ``LeanNative.Proofs.Passes.UnboxSim.find_runDecl
  , ``LeanNative.Proofs.Passes.UnboxSim.find_runDecl_none
  , ``LeanNative.Proofs.Passes.UnboxSim.lookup_foldl_bind_notin
  , ``LeanNative.Proofs.Passes.UnboxSim.matchCases_rel_agree
  , ``LeanNative.Proofs.Passes.UnboxSim.samePat_unboxAlt
  , ``LeanNative.Proofs.Passes.UnboxSim.unboxAltList_eq
  , ``LeanNative.Proofs.Passes.UnboxSim.unboxCode_letOp
  , ``LeanNative.Proofs.Passes.UnboxSim.ujpRel_id
  , ``LeanNative.Proofs.Passes.UnboxSim.ujpRel_mono
  , ``LeanNative.Proofs.Passes.UnboxSim.ujpRel_self
  , ``LeanNative.Proofs.Passes.UnboxSim.ujpsRel_filter
  , ``LeanNative.Proofs.Passes.UnboxSim.ujpsRel_find
  , ``LeanNative.Proofs.Passes.UnboxSim.ujpsRel_mono
  , ``LeanNative.Proofs.Passes.UnboxSim.ujpsRel_self
  , ``LeanNative.Proofs.Passes.UnboxSim.clamp_ofNat_toNat
  , ``LeanNative.Proofs.Passes.UnboxSim.letOp_step
  , ``LeanNative.Proofs.Passes.UnboxSim.mapM_single
  , ``LeanNative.Proofs.Passes.UnboxSim.mapM_single'
  , ``LeanNative.Proofs.Passes.UnboxSim.notDead_of_args
  , ``LeanNative.Proofs.Passes.UnboxSim.sim_letOp
  , ``LeanNative.Proofs.Passes.UnboxSim.allocArgs_notDead
  , ``LeanNative.Proofs.Passes.UnboxSim.elim_uses_obj
  , ``LeanNative.Proofs.Passes.UnboxSim.filter_dst_usesVar
  , ``LeanNative.Proofs.Passes.UnboxSim.ghost_alloc
  , ``LeanNative.Proofs.Passes.UnboxSim.sim_alloc
  , ``LeanNative.Proofs.Passes.UnboxSim.usesVar_foldr_rcDec_mem
  , ``LeanNative.Proofs.Passes.UnboxSim.usesVar_of_elim
  , ``LeanNative.Proofs.Passes.UnboxSim.valsRel_bound
  , ``LeanNative.Proofs.Passes.UnboxSim.altBinders_unboxAlt
  , ``LeanNative.Proofs.Passes.UnboxSim.dst_filter
  , ``LeanNative.Proofs.Passes.UnboxSim.foldl_erase_params
  , ``LeanNative.Proofs.Passes.UnboxSim.unbox_sim
  , ``LeanNative.Proofs.Passes.UnboxSim.extRename_false
  , ``LeanNative.Proofs.Passes.UnboxSim.unbox_passSound
  , ``LeanNative.Proofs.Passes.UnboxSim.unbox_passSound_witness
  , ``LeanNative.Proofs.Passes.PerceusReuseReject.liveExt_extNorm
  , ``LeanNative.Proofs.Passes.PerceusReuseReject.liveExt_extRename
  , ``LeanNative.Proofs.Passes.PerceusReuseReject.perceus_not_passSound_liveExt
  , ``LeanNative.Proofs.Passes.PerceusReuseReject.perceus_reuse
  , ``LeanNative.Proofs.Passes.PerceusReuseReject.retZero_obsClosed
  , ``LeanNative.Proofs.Passes.PerceusReuseReject.strongAdm_heap0
  , ``LeanNative.Proofs.Passes.PerceusFrag.noFuse_unread
  , ``LeanNative.Proofs.Passes.PerceusFrag.perceusCode_rcDec_noFuse
  , ``LeanNative.Proofs.Passes.PerceusFrag.runDecl_body
  , ``LeanNative.Proofs.Passes.PerceusAliasReject.aliasModule_not_fusionFree
  , ``LeanNative.Proofs.Passes.PerceusAliasReject.aliasModule_slotUnread
  , ``LeanNative.Proofs.Passes.PerceusAliasReject.perceus_alias_reuse
  , ``LeanNative.Proofs.Passes.PerceusAliasReject.perceus_not_modRefines_slotUnread
  , ``LeanNative.Proofs.Passes.PerceusAliasReject.perceus_not_passSound_slotUnread
  , ``LeanNative.Proofs.Passes.PerceusAliasReject.strongAdm_alias
  , ``LeanNative.Proofs.Passes.PerceusSim.cancelOr_eval
  , ``LeanNative.Proofs.Passes.PerceusSim.cancel_eval
  , ``LeanNative.Proofs.Passes.PerceusSim.eraseCell_writeCell
  , ``LeanNative.Proofs.Passes.PerceusSim.evalPrimOp_ptr_lookup'
  , ``LeanNative.Proofs.Passes.PerceusSim.evalPrimOp_rcShift
  , ``LeanNative.Proofs.Passes.PerceusSim.heapRcDecAux_back
  , ``LeanNative.Proofs.Passes.PerceusSim.heapRcDecAux_nonptr
  , ``LeanNative.Proofs.Passes.PerceusSim.heapRcDecAux_shift
  , ``LeanNative.Proofs.Passes.PerceusSim.heapRcInc_nonptr
  , ``LeanNative.Proofs.Passes.PerceusSim.heapRcInc_ptr
  , ``LeanNative.Proofs.Passes.PerceusSim.heapRel_congr_left
  , ``LeanNative.Proofs.Passes.PerceusSim.heapRel_writeBack
  , ``LeanNative.Proofs.Passes.PerceusSim.incOut_eval
  , ``LeanNative.Proofs.Passes.PerceusSim.lookup_rcShift
  , ``LeanNative.Proofs.Passes.PerceusSim.orLift_mono
  , ``LeanNative.Proofs.Passes.PerceusSim.perceusCode_rcInc
  , ``LeanNative.Proofs.Passes.PerceusSim.altBody_perceusAlt
  , ``LeanNative.Proofs.Passes.PerceusSim.altsRel_perceus
  , ``LeanNative.Proofs.Passes.PerceusSim.find_runDecl
  , ``LeanNative.Proofs.Passes.PerceusSim.find_runDecl_none
  , ``LeanNative.Proofs.Passes.PerceusSim.perceusAltList_eq
  , ``LeanNative.Proofs.Passes.PerceusSim.pjpRel_id
  , ``LeanNative.Proofs.Passes.PerceusSim.pjpRel_mono
  , ``LeanNative.Proofs.Passes.PerceusSim.pjpRel_self
  , ``LeanNative.Proofs.Passes.PerceusSim.pjpsRel_filter
  , ``LeanNative.Proofs.Passes.PerceusSim.pjpsRel_find
  , ``LeanNative.Proofs.Passes.PerceusSim.pjpsRel_mono
  , ``LeanNative.Proofs.Passes.PerceusSim.pjpsRel_self
  , ``LeanNative.Proofs.Passes.PerceusSim.samePat_perceusAlt
  , ``LeanNative.Proofs.Passes.PerceusSim.siteAltList_mem
  , ``LeanNative.Proofs.Passes.PerceusSim.orLift_lift
  , ``LeanNative.Proofs.Passes.PerceusSim.perceus_sim
  , ``LeanNative.Proofs.Passes.PerceusSim.borrowModule_fusionFree
  , ``LeanNative.Proofs.Passes.PerceusSim.perceus_cancels_borrow
  , ``LeanNative.Proofs.Passes.PerceusSim.perceus_extRename_false
  , ``LeanNative.Proofs.Passes.PerceusSim.perceus_modRefines_of_fusionFree
  , ``LeanNative.Proofs.Passes.PerceusSim.perceus_modRefines_witness
  , ``LeanNative.Proofs.Passes.InlineDanglingReject.inline_f_body
  , ``LeanNative.Proofs.Passes.InlineDanglingReject.inline_not_passSound_dangling
  , ``LeanNative.Proofs.Passes.InlineShift.bindParamList_sub
  , ``LeanNative.Proofs.Passes.InlineShift.envSub_bind
  , ``LeanNative.Proofs.Passes.InlineShift.evalGuard_sub
  , ``LeanNative.Proofs.Passes.InlineShift.foldl_bind_sub
  , ``LeanNative.Proofs.Passes.InlineShift.mapM_pointwise
  , ``LeanNative.Proofs.Passes.InlineShift.mapM_sub
  , ``LeanNative.Proofs.Passes.InlineShift.map_fst_shift
  , ``LeanNative.Proofs.Passes.InlineShift.map_snd_shift
  , ``LeanNative.Proofs.Passes.InlineShift.matchCases_maxJp
  , ``LeanNative.Proofs.Passes.InlineShift.matchCases_sub
  , ``LeanNative.Proofs.Passes.InlineShift.scalars_sub
  , ``LeanNative.Proofs.Passes.InlineShift.copies_eval
  , ``LeanNative.Proofs.Passes.InlineShift.envSub_nil
  , ``LeanNative.Proofs.Passes.InlineShift.inline_body_eval
  , ``LeanNative.Proofs.Passes.InlineShift.inline_call_eval
  , ``LeanNative.Proofs.Passes.InlineShift.le_max_add_lt
  , ``LeanNative.Proofs.Passes.InlineShift.optMaxJp_eq
  , ``LeanNative.Proofs.Passes.InlineShift.sjpRel_id
  , ``LeanNative.Proofs.Passes.InlineShift.sjps_filter
  , ``LeanNative.Proofs.Passes.InlineShift.sjps_find
  , ``LeanNative.Proofs.Passes.InlineShift.sjps_find_none
  , ``LeanNative.Proofs.Passes.InlineShift.tail_filter
  , ``LeanNative.Proofs.Lowering.LowerSim.pipeline_lower_sim
  , ``LeanNative.Proofs.Lowering.LowerSim.pipeline_lower_sim_fn
  , ``LeanNative.Proofs.Lowering.LowerSim.pipeline_lower_sim_decl
  , ``LeanNative.Proofs.Lowering.LowerSim.callWit_end_to_end
  , ``LeanNative.Proofs.Lowering.LowerSim.declWit_end_to_end
  , ``LeanNative.Proofs.Passes.InlOwn.optimizeModule_modRefinesOn_own
  , ``LeanNative.Proofs.Lowering.LowerSim.lower_sim_call_closed
  , ``LeanNative.Proofs.Ingest.ingest_validated_unique
  , ``LeanNative.Proofs.Lowering.ObjRel.rtOracle_shimOwn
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
