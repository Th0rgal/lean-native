import LeanNative.Proofs.Ingest.IngestSoundFinal
import LeanNative.Proofs.Ingest.IngestSoundWitness
import LeanNative.Proofs.Continuity.EmitContinuity
import LeanNative.Proofs.Continuity.IngestEmitContinuity
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T1 (`IngestEmitSpecLock`)

SHA-256-locked by coordinator before OpenCode delegation (tightened after GLM-5.3 adversarial review).
Verifies at compile time that:
1. `lcnf_pipeline_emit_llvm_sim_fn` composes `.impure` `LCNFEval` (`ingest_sound_final`) directly
   with `EmitContinuity.pipeline_emit_llvm_sim_fn`.
2. `inc64_lcnf_emitted_end_to_end` genuinely instantiates `lcnf_pipeline_emit_llvm_sim_fn` (verified
   on the compiled proof term via `getUsedConstantsAsSet`, with explicit `ingestDecls` and
   `emitModuleLLVMExtAttr? (selected ...)` bindings) across all `2^64` `BitVec 64` inputs.
3. `del_lcnf_rejected_both` proves shallow deletion (`Code.del`) is rejected BOTH by
   `LCNFIngest.lowerImpureCode` AND by `LCNFImpure.inFragAux` (`#259` reconciliation).
4. All headline theorems are registered in `AxiomAudit.pureKernelTheorems` (`0` non-standard axioms).
-/

namespace LeanNative.Tests.IngestEmitSpecLock

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs
open LeanNative.Semantics.LCNFImpure LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower LeanNative.Backend.ExtAttrs LeanNative.Transform
open LeanNative.Proofs.Ingest LeanNative.Proofs.Continuity
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.InlOwn

private def lock_lcnf_pipeline_emit :
    ∀ {lp : LProg} {ext : ExtOracle} {extSig : Sig}
      (pkgPfx filePath : String) (raw : Module)
      (callees : List (Lean.Name × CalleeInfo))
      (fb : List (String × String)) (S : List String) (fn : String) (arch : TargetArch),
      ProgInFragment lp callees = true →
      progSimFrag lp callees = true →
      ExtResultsConform callees lp.extCall →
      OracleAgree callees lp.extCall (progOf ext raw).extCall →
      ShimAgree (progOf ext raw) →
      ingestDecls pkgPfx callees lp.decls = .ok raw.decls →
      MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true →
      (∀ n₀ m, ExtRename n₀ (progOf ext m)) →
      (∀ m, ExtNorm (progOf ext m)) →
      ExtOwnSig extSig ext →
      (∀ m, ExternDet (progOf ext m)) →
      pipeEmitFnOK extSig filePath raw fb S fn arch = true →
      arch ≠ .hostUnknown ∧
      ∃ llText llSel llEmit,
        emitModuleLLVMExtAttr? (selected filePath raw fb arch) arch = some llText ∧
        lowerModuleChecked (selected filePath raw fb arch) arch = some llSel ∧
        parseModule llText = some llEmit ∧
        llEmit = annotateExtAttrs arch llSel ∧
        ∀ (dL : Lean.Compiler.LCNF.Decl .impure) (d : LNIR0.Decl)
          (code : Lean.Compiler.LCNF.Code .impure)
          (roots : List VarId) (ρ : LEnv) (h : Heap) (Q : Val → Heap → Prop)
          (vals : List Val) (args : List LLVMVal),
          dL ∈ lp.decls →
          lowerImpureDecl dL pkgPfx 16384 callees = .ok d →
          raw.decls.find? (·.name == fn) = some d →
          dL.value = .code code →
          InputsConform dL vals h →
          bindL? dL.params.toList vals [] = some ρ →
          (∀ env, bindParamList d.params vals [] = some env → pipeOwnAdm fn d.params roots env h) →
          ObsClosed roots Q →
          ArgsLL d.params vals args →
          ArgsNorm vals →
          LCNFEval lp ρ [] h code Q →
          ∃ d' fnEmit,
            (selected filePath raw fb arch).findDecl? fn = some d' ∧
            (optimizeModule raw).1.findDecl? fn = some d' ∧
            d'.params = d.params ∧
            llEmit.fns.find? (·.name == fn) = some fnEmit ∧
            ∀ k, 4097 * (topoJ (subOf (optimizeModule raw).1
                (closeOver fn (optimizeModule raw).1))).length + 4096 ≤ k →
              ∃ lv v ty,
                execFn llEmit fnEmit args (k + 1) = .returned (some lv) ∧
                Q v h ∧ ValLL ty v lv ∧
                llvmTypeOfLNIR ty = llvmTypeOfLNIR d'.retTy :=
  @LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn

private def lock_positive_witness :
    ∃ (raw : Module) (llText : String) (llEmit : LLVMModule) (fnEmit : LLVMFn),
      ingestDecls "" IngestSoundWitness.callees [sampleImpureAddOneLCNF] = .ok raw.decls ∧
      emitModuleLLVMExtAttr? (selected "inc64_wit" raw [] .x86_64) .x86_64 = some llText ∧
      parseModule llText = some llEmit ∧
      llEmit.fns.find? (·.name == "l_inc64") = some fnEmit ∧
      ∀ (x : BitVec 64) (k : Nat), 8193 ≤ k →
        execFn llEmit fnEmit [.bits .i64 x] (k + 1) = .returned (some (.bits .i64 (x + 1#64))) :=
  @LeanNative.Proofs.Continuity.inc64_lcnf_emitted_end_to_end

private def lock_negative_del :
    ∀ (fv : Lean.FVarId) (k : Lean.Compiler.LCNF.Code .impure) (fuel : Nat)
      (ctx : IngestCtx) (live : List Lean.FVarId),
      (lowerImpureCode (fuel + 1) ctx (.del fv k)).isOk = false ∧
      inFragAux (fuel + 1) live (.del fv k) = false :=
  @LeanNative.Proofs.Continuity.del_lcnf_rejected_both

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some ci := env.find? ``LeanNative.Proofs.Continuity.inc64_lcnf_emitted_end_to_end
    | throwError "[IngestEmitSpecLock] missing inc64_lcnf_emitted_end_to_end"
  let used := ci.getUsedConstantsAsSet
  unless used.contains ``LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn do
    throwError "[IngestEmitSpecLock] inc64_lcnf_emitted_end_to_end must instantiate lcnf_pipeline_emit_llvm_sim_fn (not bypass it)"
  let req := [
    ``LeanNative.Proofs.Ingest.ingest_sound_final,
    ``LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn,
    ``LeanNative.Proofs.Continuity.inc64_lcnf_emitted_end_to_end,
    ``LeanNative.Proofs.Continuity.del_lcnf_rejected_both
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[IngestEmitSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[IngestEmitSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[IngestEmitSpecLock] OK: genuine LCNFEval -> lcnf_pipeline_emit_llvm_sim_fn composition & witnesses verified pure-kernel"

end LeanNative.Tests.IngestEmitSpecLock
