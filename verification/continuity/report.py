"""Executable proof-continuity inventory, AxiomAudit verifier, and L4 receipt gate."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
BASE = 'fbaf0e1bfd7b84af12dba6e1cbbe0b807f5af9b9'
SIP = 'verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean'
PROGRAM = '06158393b527f70bbbd00bc8e4f2a92d0294a541332b0c9795b89f76e4814891'
INPUTS = ['LeanNative', 'LeanNative.lean', 'LeanNativeCUDA.lean', 'LeanNativeEmbedded.lean',
          'LeanNativeMetal.lean', 'LeanNativeProofs.lean', 'LeanNativeTPU.lean', 'LeanNativeTests.lean',
          'runtime', 'TRUSTED.md', 'lean-toolchain',
          'lake-manifest.json', 'lakefile.lean', SIP]

HEX64_RE = re.compile(r'^[0-9a-f]{64}$')
X86_ROTL64_SIP_HEX = '4889f14889f848d3c0f6c13f480f44c7c3'
X86_SIP_ROUND_V1_HEX = '488d0c374889f048c1c00d4831c848c1c1204801c148c1c0114831c8c3'
X86_SIP_ROUND_V0_HEX = '488d043748c1c60d4831c648c1c0204801f0c3'
X86_ROTL32_CHACHA_HEX = '89f189f8d3c0f6c11f0f44c7c3'


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def compute_working_tree_digest() -> str:
    """Deterministic SHA-256 over working-tree regular files under INPUTS (for pre-commit self-tests)."""
    paths: list[Path] = []
    for item in INPUTS:
        p = ROOT / item
        if p.is_file():
            paths.append(p)
        elif p.is_dir():
            paths.extend(sorted(f for f in p.rglob('*') if f.is_file()))
    h = hashlib.sha256()
    for f in sorted(set(paths), key=lambda x: x.relative_to(ROOT).as_posix()):
        rel = f.relative_to(ROOT).as_posix()
        data = f.read_bytes()
        oid = hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
        h.update(f'{rel}\0{oid}\0'.encode())
    return h.hexdigest()


def inventory():
    # Pin a tree rather than line numbers. No access to history is needed in shallow CI.
    tree = git('ls-tree', '-r', '-z', 'HEAD', '--', *INPUTS)
    if hashlib.sha256(tree).hexdigest() != TREE:
        raise ValueError('review compiler, proof, trust or fixture changes before rebasing the map')
    if git('diff', '--name-only', 'HEAD', '--', *INPUTS) or git(
            'ls-files', '--others', '--', *INPUTS):
        raise ValueError('uncommitted coverage inputs')
    files = {entry.split(b'\t', 1)[1].decode(): entry.split()[2].decode()
             for entry in tree.split(b'\0') if entry}
    for path, oid in files.items():
        source = ROOT / path
        if source.resolve() != source or not source.is_file():
            raise ValueError(f'not a regular reviewed file: {path}')
        data = source.read_bytes()
        if hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() != oid:
            raise ValueError(f'working bytes differ from reviewed tree: {path}')
    return files


HARNESS = '''
def main : IO Unit := do
  let input ← IO.getStdin
  let some x := (← input.getLine).trimAscii.toString.toNat?
    | throw (IO.userError "expected x")
  let some y := (← input.getLine).trimAscii.toString.toNat?
    | throw (IO.userError "expected y")
  if x ≥ 2^64 ∨ y ≥ 2^64 then throw (IO.userError "out of range")
  IO.println (sipRoundV1 x.toUInt64 y.toUInt64)
'''.encode()


def program():
    data = (ROOT / SIP).read_bytes() + HARNESS
    if hashlib.sha256(data).hexdigest() != PROGRAM:
        raise ValueError('review changed harness before updating the program pin')
    return data


TREE = '7dee2c55b8329abcb460a8577fc2a005585f48409fc4bb0ff7fb085b5f7f6368'
DRIVER = 'Driver/BuildExe'
PIPE = 'Transform/Pipeline'
INGEST = 'IR/LCNFIngest'
LOWER = 'Backend/LLVMLower'
ATTRS = 'Backend/ExtAttrs'
PROOF = 'Proofs/Lowering/'
ROUND = 'Proofs/IngestAndLoweringProofs'
CONT = 'Proofs/Continuity/'

# General conditional / compositional contracts (must all be registered in AxiomAudit.pureKernelTheorems).
CONTRACTS = {
    'ingest': [('Proofs/Ingest/IngestCert', 'ingest_validated_unique'),
               ('Proofs/Ingest/IngestSoundFinal', 'ingest_sound_final'),
               (CONT + 'IngestEmitContinuity', 'lcnf_pipeline_emit_llvm_sim_fn')],
    'opt': [(PIPE, 'optimizeModuleCore_eq'),
            ('Proofs/Passes/InlComp', 'optimizeModule_modRefinesOn_own')],
    'cone': [(CONT + 'SelectionAndLookup', 'retained_lookup'),
             (CONT + 'SelectionAndLookup', 'guarded_lookup'),
             (CONT + 'SelectionAndLookup', 'reachable_refused'),
             (CONT + 'EmitContinuity', 'closeNativeCone_eq_fastCone')],
    'lower': [(PROOF + 'PipeLower', 'pipeline_lower_sim'),
              (PROOF + 'PipeLowerDecl', 'pipeline_lower_sim_fn'),
              (PROOF + 'LowerJPDag', 'lower_sim_callJ_closed'),
              (PROOF + 'PipeLowerJP', 'pipeline_lower_sim_fnJ'),
              (CONT + 'EmitContinuity', 'superset_execFn_eq')],
    'heap': [(PROOF + 'ObjPipe', 'pipeline_lower_sim_fn_obj_mem'),
             (CONT + 'ObjInterproc', 'pipeline_lower_sim_fn_obj_calls_mem'),
             (CONT + 'ObjInterproc', 'sipRoundV1Boxed_pipeline_bytemem_correct'),
             (CONT + 'ObjInterproc', 'sipRoundV1Boxed_emitted_llvm_bytemem_correct'),
             (CONT + 'RuntimeShimLLVMProofs', 'coreRuntimeShimsLL_parses'),
             (CONT + 'RuntimeShimLLVMProofs', 'unmaskedExclusiveMutantLL_parses'),
             (CONT + 'RuntimeShimLLVMProofs', 'rt_llvm_box_unbox_uint32_roundtrip'),
             (CONT + 'RuntimeShimLLVMProofs', 'rt_llvm_box_unbox_uint64_roundtrip'),
             (CONT + 'RuntimeShimLLVMProofs', 'rt_llvm_is_exclusive_obj_tagged_scalar_safe'),
             (CONT + 'RuntimeShimLLVMProofs', 'rt_llvm_is_exclusive_obj_heap_rc'),
             (CONT + 'RuntimeShimLLVMProofs', 'rt_llvm_ctor_set_get_uint64_roundtrip'),
             (CONT + 'RuntimeShimLLVMProofs', 'rt_llvm_ctor_set_get_uint64_offset_roundtrip'),
             (CONT + 'RuntimeShimLLVMProofs', 'rt_llvm_is_exclusive_unmasked_mutant_refuted'),
             (CONT + 'TwoWordAdmission', 'twoBoxedWordAdmission'),
             (CONT + 'TwoWordAdmission', 'boxedTwoI64Body_omni_distinct'),
             (CONT + 'TwoWordAdmission', 'twoBoxedAliasedRc1_rejected')],
    'attrs': [(CONT + 'AttrContinuity', 'execution_eq'),
              (CONT + 'AttrContinuity', 'emitExtAttr_continuity'),
              (CONT + 'AttrContinuity', 'callSiteExtAttrSafe_annotateExtAttrs'),
              (CONT + 'EmitContinuity', 'annotateExtAttrs_eq_of_wide')],
    'print': [(ROUND, 'verifyModuleRoundtrip_parse_pp'),
              ('Proofs/LLVMAst/ModuleRoundtripProofs', 'ppModule_roundtrip'),
              (CONT + 'EmitContinuity', 'pipeline_emit_llvm_sim_fn')],
    'object': [(CONT + 'SipRoundSlice', 'x86Rotl64SipBytes_decoded_correct'),
               (CONT + 'SipRoundSlice', 'x86SipRoundV1Bytes_decoded_correct'),
               (CONT + 'SipRoundSlice', 'x86SipRoundV1ByteMutant18_refuted'),
               (CONT + 'X86TranslationValidation', 'x86_rotl64Sip_tv_correct'),
               (CONT + 'X86TranslationValidation', 'x86_sipRoundV0_tv_correct'),
               (CONT + 'X86TranslationValidation', 'x86_sipRoundV1_tv_correct'),
               (CONT + 'X86TranslationValidation', 'x86_rotl32Chacha_tv_correct'),
               (CONT + 'X86TranslationValidation', 'x86_sipRoundV1_llvm_to_elf_bytes_correct'),
               (CONT + 'X86TranslationValidation', 'x86_linked_call_and_branch_tv_correct'),
               (CONT + 'X86TranslationValidation', 'x86_bad_reloc_mutant_refuted'),
               (CONT + 'X86TranslationValidation', 'x86_flip_cmov_mutant_refuted')],
    # First-order kernel Lean.Expr evaluation (ExprDenote) + elaboration-time SipRound.lean ->
    # LCNFIngest -> sipRoundRawModule lock (ExprLCNFSpecLock). Not a general Expr -> LCNF compiler
    # soundness proof; 'front' and 'lcnf' remain L0 globally.
    'front': [(CONT + 'ExprToLCNFContinuity', 'rotl64Sip_kernel_expr_correct'),
              (CONT + 'ExprToLCNFContinuity', 'sipRoundV0_kernel_expr_correct'),
              (CONT + 'ExprToLCNFContinuity', 'sipRoundV1_kernel_expr_correct'),
              (CONT + 'ExprToLCNFContinuity', 'rotl32Chacha_kernel_expr_correct'),
              (CONT + 'ExprToLCNFContinuity', 'sipRoundV1_kernel_expr_to_x86_bytes_end_to_end'),
              (CONT + 'ExprToLCNFContinuity', 'expr_swapped_bvar_mutant_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_wrong_const_mutant_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_overapplied_hadd_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_wrong_instance_hadd_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_bare_prop_eq_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_mismatched_binder_type_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_dec_eq_bool_on_u64_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_overapplied_beq_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_wrong_instance_beq_refuted'),
              (CONT + 'ExprToLCNFContinuity', 'expr_wrong_instance_ofnat_refuted')],
}

# Concrete discharged instance theorems & elaboration checks for the SipRound vertical slice.
# Front and LCNF remain L0 (explicit frontend TCB); ingest is L1 (syntactic translation validation);
# heap is L2 (OmniEval boxed wrapper ownership/aliasing); opt..print form the L3 LNIR0->.lnir.ll chain.
SLICE_INSTANCES = {
    'ingest': (
        'L1',
        [('Proofs/Ingest/IngestCert', 'ingest_validated_unique'),
         ('Proofs/Ingest/IngestSoundFinal', 'ingest_sound_final'),
         (CONT + 'IngestEmitContinuity', 'lcnf_pipeline_emit_llvm_sim_fn'),
         (CONT + 'IngestEmitContinuity', 'inc64_lcnf_emitted_end_to_end'),
         (CONT + 'IngestEmitContinuity', 'del_lcnf_rejected_both')],
        ['live Elab.process + ingestLocalImpureModule == sipRoundRawModule (ContinuitySliceTests)',
         'IngestCert.validateDecl = true across all 8 SipRound & SipMain declarations',
         'LCNFEval -> OmniEval simulation: inc64 lcnf_pipeline_emit_llvm_sim_fn / inc64_lcnf_emitted_end_to_end',
         'shallow Code.del rejected by lowerImpureCode (del_lcnf_rejected_both)'],
    ),
    'opt': (
        'L3',
        [(CONT + 'TwoWordAdmission', 'twoWordAdmission'),
         (CONT + 'SipRoundSlice', 'sipRound_scalar_ownOK'),
         (CONT + 'SipRoundSlice', 'rotl64Sip_omni'),
         (CONT + 'SipRoundSlice', 'sipRoundV1_omni')],
        ['ExtRename/ExtNorm/ExtOwnSig/ExternDet (empty external oracle)',
         'pipeOwnOK + pipeOwnAdm + ObsClosed for arbitrary 64-bit UInt64 pairs (v0, v1)'],
    ),
    'cone': (
        'L3',
        [(CONT + 'SipRoundSlice', 'sipRound_rotl64Sip_pipeEmitFnOK'),
         (CONT + 'SipRoundSlice', 'sipRound_sipRoundV1_pipeEmitFnOK'),
         (CONT + 'SipRoundSlice', 'sipRoundDroppedHelperMutant_rejected')],
        ['unique declaration names + retained first-match lookup in selected cone',
         'closed internal call cone (extern-only fallback helper rejected)',
         'live SipMain.lean selected cone equality (ContinuitySliceTests)'],
    ),
    'lower': (
        'L3',
        [(CONT + 'SipRoundSlice', 'rotl64Sip_emitted_llvm_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV0_emitted_llvm_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1_emitted_llvm_correct')],
        ['jCode + callModJOK + checkLowerModuleFragWF on optimized DAG/cases bodies',
         'ArgsLL + ArgsNorm + bindParamList + explicit topological fuel bound',
         'superset_execFn_eq from subOf to production selected module'],
    ),
    'heap': (
        'L2',
        [(CONT + 'ObjInterproc', 'sipRoundV1Boxed_pipeline_bytemem_correct'),
         (CONT + 'ObjInterproc', 'sipRoundV1Boxed_emitted_llvm_bytemem_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1Boxed_omni_distinct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1Boxed_aliased_rc1_rejected')],
        ['distinct rc=1 boxed UInt64 cells unboxed, freed, and freshly boxed across internal scalar DAG calls in ByteMem (abstract 16-byte HeapMemS ObjShims oracle)',
         'parsed literal Clang -O2 -DNDEBUG <lean/lean.h> 8-byte header box/unbox (32/64-bit), is_exclusive (scalar + heap m_rc), and ctor_set/get_uint64 shims verified in pure kernel',
         'aliased a0=a1=0 at rc=1 rejected both by pipeOwnAdm and OmniEval'],
    ),
    'attrs': (
        'L3',
        [(CONT + 'SipRoundSlice', 'sipRound_cone_wide'),
         (CONT + 'SipRoundSlice', 'callSiteExtAttrSafe_of_checkConeWide')],
        ['targetArch != hostUnknown (.x86_64)',
         'callSiteExtAttrSafe .x86_64 = true and wideLLVMSigs = true on selected cone'],
    ),
    'print': (
        'L3',
        [(CONT + 'SipRoundSlice', 'rotl64Sip_emitted_llvm_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1_emitted_llvm_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1Rot18Mutant_refuted'),
         (CONT + 'SipRoundSlice', 'rotl64SipUnguarded64ShiftMutant_refuted')],
        ['emitModuleLLVMExtAttr? = some llText and parseModule llText = some llEmit',
         'universal LLVMAst.execFn == (sipRoundV1Spec v0 v1).toBitVec for all 2^128 pairs'],
    ),
}

# id, parents, implementation, input/output observations, invariant or limitation,
# actual check, residual trust, severity and closure criterion. Edges are obligations.
EDGES = [
    ('front', [], DRIVER, 'withElaboratedFile', 'Lean source', 'elaborated environment',
     'Imports, options, initializers and source identity',
     'runFrontend / Elab.process elaboration + ExprDenote first-order kernel Lean.Expr eval & ExprLCNFSpecLock SipRound.lean -> LCNFIngest -> sipRoundRawModule lock (not general Expr -> LCNF soundness)',
     'frontend', 'critical', 'Prove general Lean source / Expr -> .impure LCNF compiler soundness beyond the locked SipRound slice.'),
    ('lcnf', ['front'], INGEST, 'ingestLocalImpureModule', 'elaborated environment', 'impureExt',
     'Local declarations including generated wrappers', 'impureExt lookup + ContinuitySliceTests pin',
     'frontend', 'critical', 'Formalize Lean source-to-.impure LCNF operational semantics.'),
    ('ingest', ['lcnf'], INGEST, 'lowerImpureDecl', 'impureExt', 'LNIR0 / OmniEval',
     'Mangling, erased arguments, signatures, layouts, closed constants and failed declarations',
     'IngestCert.validateDecl syntactic uniqueness check across all 8 SipRound decls; '
     'impure LCNF operational semantics (LCNFEval) with pure-kernel ingest_sound_final, '
     'lcnf_pipeline_emit_llvm_sim_fn, inc64_lcnf_emitted_end_to_end', 'frontend', 'critical',
     'Connect ingest_sound_final to production-ingested SipRound declarations and widen the conforming fragment.'),
    ('opt', ['ingest'], PIPE, 'optimizeModuleCore', 'LNIR0 / OmniEval', 'optimized LNIR0 / OmniEval',
     'ExtRename, ExtNorm, ExtOwnSig, ExternDet, pipeOwnOK, pipeOwnAdm and ObsClosed',
     'Pure-kernel optimizeModule_modRefinesOn_own instantiated on sipRoundRawModule', 'kernel', 'high',
     'Generalize automatic pipeOwnAdm discharge beyond scalar and 2-cell boxed entries.'),
    ('cone', ['opt'], DRIVER, 'closeNativeCone', 'optimized LNIR0 / OmniEval', 'selected LNIR0',
     'Root retained; resolution of local, runtime, constant, indirect and external calls',
     'Pure-kernel guarded_lookup + closeNativeCone_eq_fastCone + dropped-helper rejection', 'kernel', 'high',
     'Extend cone transport to modules reading nullary __lnir_const_* wrappers.'),
    ('lower', ['cone'], LOWER, 'lowerModuleChecked', 'selected LNIR0', 'LLVM AST / execFn',
     'DAG jp/jmp + default-cases scalar call-closed fragment, pipeEmitFnOK, ArgsLL, ArgsNorm, OmniEval',
     'Pure-kernel lower_sim_callJ_closed + pipeline_lower_sim_fnJ + superset_execFn_eq', 'kernel', 'high',
     'Extend lowering simulation to recursive functions, closures, and mixed scalar/object calls.'),
    ('heap', ['cone'], 'Backend/RuntimeAbi', 'lookupRuntimeShim?', 'LNIR0 heap', 'ByteMem / execBlockBy',
     'Boxed wrapper ByteMem HeapMemS (16B ObjShims oracle) across internal scalar DAG calls + parsed <lean/lean.h> (8B header) shim IR',
     'Pure-kernel sipRoundV1Boxed_pipeline_bytemem_correct + sipRoundV1Boxed_emitted_llvm_bytemem_correct + RuntimeShimLLVMProofs + aliased rc=1 refutation',
     'runtime', 'high',
     'Discharge abstract ObjShims (16-byte model header) against <lean/lean.h> 8-byte header and C alloc_ctor/inc/dec runtime implementations.'),
    ('attrs', ['lower'], ATTRS, 'annotateExtAttrs', 'LLVM AST / execFn', 'annotated LLVM AST',
     'x86-64 narrow return/parameter and call conventions; unknown host rejected',
     'Pure-kernel emitExtAttr_continuity + callSiteExtAttrSafe_annotateExtAttrs', 'abi', 'high',
     'Validate call-site extension attributes against live target C ABI lowering across non-x86-64 targets (arm64/riscv64/macos).'),
    ('print', ['attrs'], ATTRS, 'emitModuleLLVMExtAttr?', 'annotated LLVM AST', 'LLVM text / parseModule',
     'ppModule_roundtrip + verifyModuleRoundtrip; project parser vs Clang LLVM IR parser',
     'Pure-kernel pipeline_emit_llvm_sim_fn + sipRoundV1_emitted_llvm_correct', 'kernel', 'high',
     'Bridge LLVMAst.execFn to Vellvm / LeanMLIR LLVM IR operational semantics.'),
    ('stock', ['front', 'cone'], DRIVER, 'buildExecutableFromClassified', 'stock EmitC + partition', 'stock.o and optional driver_main.o',
     'Fallbacks, initialization, boxed adapters, constants, main provider and _lean_main -> l_sipRoundV1 call',
     'stripOverriddenCDefs + validate_artifact C prototype & _lean_main relocation verification', 'dispatch', 'critical',
     'Verify stock EmitC _lean_main stdin/stdout Nat-to-UInt64 marshaling beyond ELF relocation checks.'),
    ('object', ['print', 'heap'], DRIVER, 'buildExecutableFromClassified', 'LLVM text + shim bitcode', 'lnir.o',
     'Clang -O3 codegen, target triple, 0-relocation .text bytes vs pure-kernel x86-64 decoder',
     'Pure-kernel x86SipRoundV1Bytes_decoded_correct (29B) & x86Rotl64SipBytes_decoded_correct (17B) + objdump match',
     'toolchain', 'critical',
     'Generalize pure-kernel x86-64 machine-code translation validation beyond straight-line slice kernels.'),
    ('link', ['object', 'stock'], DRIVER, 'buildExecutableFromClassified', 'stock objects and optional lnir.o', 'ELF',
     'Runtime library, symbol resolution, disjoint global definitions and resolved call VMA',
     'validate_artifact nm partition + resolved <_lean_main> call <l_sipRoundV1> VMA check', 'toolchain', 'critical',
     'Extend ELF relocation & symbol-resolution validation to multi-object and dynamic-shim cones.'),
    ('run', ['link'], None, None, 'ELF', 'return, stdout, failure and termination',
     'Live process execution, differential/property vectors, and binary byte-24 rot18 live-dispatch mutation',
     'validate_artifact pinned + SipHash-IV + 32 PRNG vectors + live 0x11->0x12 ELF patch dispatch proof',
     'host', 'critical',
     'Pin container/kernel execution environment or formally model full ELF process startup.'),
]

TRUST = {
    'kernel': ('Lean kernel and model adequacy', 'proof can describe the wrong semantics', 'audit axioms and challenge contracts'),
    'frontend': ('Lean frontend and initializers', 'different bodies or effects', 'capture and relate actual impure declarations'),
    'dispatch': ('driver and EmitC', 'fallback or wrong symbol runs', 'validate partition and live call edges'),
    'runtime': ('lean.h, shim and libleanshared', 'layout or RC violation', 'check live layout and ownership against C'),
    'abi': ('platform extension conventions', 'mismatched high bits', 'validate call-site and entry attributes'),
    'toolchain': ('Clang, LLVM and linker', 'miscompilation or substitution', 'translation validation plus object binding'),
    'host': ('loader, OS and CPU', 'different provider or execution', 'pin loaded images and execution environment'),
}

PROOF_GAP_LEDGER = [
    {
        'id': 'gap-frontend-lcnf-semantics',
        'boundaries': ['front', 'lcnf', 'ingest'],
        'severity': 'critical',
        'current_level': 'L0/L1',
        'target_level': 'L3',
        'blocking_tcb': 'frontend',
        'summary': 'Lean source elaboration remains trusted; .impure LCNF now has a big-step semantics (LCNFEval) with ingest_sound_final proving lowering preserves evaluation into OmniEval for the conforming fragment (witnessed end-to-end on inc64, del rejected), but the universal SipRound ingest instance and non-conforming inputs remain open.',
        'closure_criteria': 'Close InputsConform for production-ingested SipRound declarations and connect source elaboration to the LCNF value/heap model.',
    },
    {
        'id': 'gap-boxed-shim-interproc-bytemem',
        'boundaries': ['heap'],
        'severity': 'high',
        'current_level': 'L2',
        'target_level': 'L3',
        'blocking_tcb': 'runtime',
        'summary': 'Interprocedural boxed->scalar ObjShims ByteMem simulation (ObjInterproc: pipeline_lower_sim_fn_obj_calls_mem, sipRoundV1Boxed_pipeline_bytemem_correct, sipRoundV1Boxed_emitted_llvm_bytemem_correct) and parsed literal <lean/lean.h> core box/unbox/is_exclusive_obj/ctor_set_get shims (RuntimeShimLLVMProofs) are proved in the pure Lean kernel, but ObjShims uses a 16-byte model header (p + 16 + off) while <lean/lean.h> uses an 8-byte { i32, i32 } header (p + 8 + off) and alloc_ctor/inc/dec remain in the C runtime TCB.',
        'closure_criteria': 'Unify HeapMemS with <lean/lean.h> 8-byte lean_object header layout and discharge ObjShims against parsed LLVM IR for alloc_ctor, inc, dec, and field accessors to promote heap from L2 to L3.',
    },
    {
        'id': 'gap-general-clang-x86-translation-validation',
        'boundaries': ['object', 'link'],
        'severity': 'critical',
        'current_level': 'L4 (slice) / L0 (general)',
        'target_level': 'L4 (general)',
        'blocking_tcb': 'toolchain',
        'summary': 'x86SipRoundV1Bytes (29B) and x86Rotl64SipBytes (17B) are decoded and proved equivalent for all 2^128 inputs in the Lean kernel and matched in lnir.o/ELF, but general Clang -O3 outputs are not yet decoded in-kernel.',
        'closure_criteria': 'Build a general Lean x86-64 basic-block/CFG instruction decoder and simulation checker for arbitrary scalar/shim native cones.',
    },
    {
        'id': 'gap-stock-emitc-io-harness',
        'boundaries': ['stock', 'run'],
        'severity': 'high',
        'current_level': 'L4 (validated ELF) / TCB-bounded',
        'target_level': 'L4 (minimized TCB)',
        'blocking_tcb': 'dispatch',
        'summary': '_lean_main stdin/stdout parsing remains compiled by stock EmitC; direct R_X86_64_PLT32 relocation and live byte-24 binary mutation prove _lean_main dispatches to lnir.o l_sipRoundV1.',
        'closure_criteria': 'Compile _lean_main or a standalone C ABI harness without EmitC fallback for pure-native CLI entrypoints.',
    },
]


def load_pure_kernel_audit_set() -> set[str]:
    """Extract all theorem constant names registered in `AxiomAudit.pureKernelTheorems`."""
    audit_text = (ROOT / 'LeanNative/Proofs/AxiomAudit.lean').read_text(encoding='utf-8')
    m = re.search(r'def pureKernelTheorems\s*:\s*List Name\s*:=\s*\[(.*?)\n  \]', audit_text, re.S)
    if not m:
        raise ValueError('could not parse pureKernelTheorems in LeanNative/Proofs/AxiomAudit.lean')
    return set(re.findall(r'``([A-Za-z0-9_.]+)', m.group(1)))


def locate(files, module, name, kind='def', audited_pure: set[str] | None = None):
    path = f'LeanNative/{module}.lean'
    lines = (ROOT / path).read_text(encoding='utf-8').splitlines()
    matches = [i for i, line in enumerate(lines, 1)
               if re.match(rf'^{kind} {re.escape(name)}(?=[\s{{(:]|$)', line)]
    if len(matches) != 1:
        raise ValueError(f'expected unique {kind} {name} in {path}, found {len(matches)}')
    rec = dict(file=path, line=matches[0], symbol=name, git_blob=files[path])
    if kind == 'theorem' and audited_pure is not None:
        ns_matches = [re.match(r'^namespace\s+([A-Za-z0-9_.]+)\s*$', ln) for ln in lines[:matches[0]]]
        ns_list = [m.group(1) for m in ns_matches if m]
        if not ns_list:
            raise ValueError(f'missing namespace before theorem {name} in {path}')
        fq_name = f'{ns_list[-1]}.{name}'
        if fq_name not in audited_pure:
            raise ValueError(f'theorem {fq_name} ({path}) is not registered in AxiomAudit.pureKernelTheorems')
        rec['axiom_audit'] = fq_name
    return rec


# Expected topology, separate from the inventory. Includes conditional native edges.
PARENTS = dict(front=[], lcnf=['front'], ingest=['lcnf'], opt=['ingest'], cone=['opt'],
               lower=['cone'], heap=['cone'], attrs=['lower'], print=['attrs'],
               stock=['front', 'cone'], object=['print', 'heap'], link=['object', 'stock'], run=['link'])


def link_plan(has_native, stock_main):
    objects = [] if stock_main else ['driver_main.o']
    if has_native:
        objects.append('lnir.o')
    return dict(cone='nonempty' if has_native else 'empty',
                route='mixed' if has_native else 'stock-only',
                main_provider='stock.o' if stock_main else 'driver_main.o',
                link_inputs=objects + ['stock.o'],
                skipped=[] if has_native else ['lower', 'heap', 'attrs', 'print', 'object'])


def verify_artifact_receipt(receipt: dict, expected_tree: str = TREE) -> None:
    """Fail-closed verifier for `continuity.artifact.v1` receipts (rejects raw BackendReceipts)."""
    if not isinstance(receipt, dict) or receipt.get('schema') != 'continuity.artifact.v1':
        raise ValueError('unauthenticated or non-continuity artifact receipt (BackendReceipt is not a proof)')
    if receipt.get('backend_receipt_is_proof') is not False:
        raise ValueError('receipt must explicitly mark BackendReceipt proved_decls as non-proof')
    if receipt.get('source_inventory') != expected_tree:
        raise ValueError('artifact receipt source_inventory does not match reviewed TREE')
    if receipt.get('program_sha256') != PROGRAM:
        raise ValueError('artifact receipt program_sha256 does not match reviewed PROGRAM')
    if receipt.get('mode') != 'hybrid' or receipt.get('opt') != '-O3' or receipt.get('lto') != 'off':
        raise ValueError('artifact receipt build mode mismatch')
    if receipt.get('slice_level') != 'L4':
        raise ValueError('artifact receipt slice_level must be L4')

    tc = receipt.get('toolchain', {})
    if tc.get('target_triple') != 'x86_64-unknown-linux-gnu' or tc.get('host_arch') != 'x86_64':
        raise ValueError('artifact receipt target triple mismatch')
    for k in ('clang_binary_sha256', 'clang_entrypoint_sha256', 'lean_h_sha256',
              'libleanshared_so_sha256', 'lean_native_rt_c_sha256', 'lean_native_bin_sha256'):
        if not HEX64_RE.match(str(tc.get(k, ''))):
            raise ValueError(f'invalid toolchain digest {k}')

    arts = receipt.get('artifacts', {})
    for k in ('program_sha256', 'stock_c_sha256', 'lean_native_rt_bc_sha256',
              'lnir_ll_sha256', 'stock_o_sha256', 'lnir_o_sha256', 'elf_sha256'):
        if not HEX64_RE.match(str(arts.get(k, ''))):
            raise ValueError(f'invalid artifact digest {k}')

    abi = receipt.get('abi_checks', {})
    if abi.get('stock_c_overridden_defs_remaining') != 0 or abi.get('llvm_ir_call_site_ext_attr_safe') is not True:
        raise ValueError('ABI or C override stripping check failed in receipt')

    elf = receipt.get('elf_checks', {})
    if elf.get('sipRoundV1_text_bytes_hex') != X86_SIP_ROUND_V1_HEX:
        raise ValueError('ELF l_sipRoundV1 .text bytes do not match kernel-certified 29-byte sequence')
    if elf.get('rotl64Sip_text_bytes_hex') != X86_ROTL64_SIP_HEX:
        raise ValueError('ELF l_rotl64Sip .text bytes do not match kernel-certified 17-byte sequence')
    if elf.get('sipRoundV0_text_bytes_hex') != X86_SIP_ROUND_V0_HEX:
        raise ValueError('ELF l_sipRoundV0 .text bytes do not match kernel-certified sequence')
    if elf.get('rotl32Chacha_text_bytes_hex') != X86_ROTL32_CHACHA_HEX:
        raise ValueError('ELF l_rotl32Chacha .text bytes do not match kernel-certified 13-byte sequence')
    if elf.get('lean_main_call_rel32_resolved') is not True:
        raise ValueError('ELF <_lean_main> resolved e8 rel32 call to l_sipRoundV1 missing')
    if (elf.get('sipRoundV1_reloc_count') != 0
            or elf.get('rotl64Sip_reloc_count') != 0
            or elf.get('sipRoundV0_reloc_count') != 0
            or elf.get('rotl32Chacha_reloc_count') != 0):
        raise ValueError('certified leaf/kernel functions must have 0 internal relocations')
    if elf.get('global_symbol_overlap') != [] or not elf.get('lean_main_to_sipRoundV1_relocs'):
        raise ValueError('ELF symbol partition or _lean_main -> l_sipRoundV1 relocation missing')

    exe = receipt.get('execution_checks', {})
    expected_vecs = [{'x': 1, 'y': 2, 'out': 15032795139},
                     {'x': 18446744073709551615, 'y': 1, 'out': 1073750016}]
    if exe.get('pinned_vectors') != expected_vecs or int(exe.get('property_vector_count', 0)) < 32:
        raise ValueError('pinned or property execution vectors missing in receipt')
    if exe.get('out_of_range_rejected') is not True:
        raise ValueError('out-of-range rejection check missing in receipt')

    neg = receipt.get('negative_controls', {})
    if (neg.get('swapped_provider_rejected') is not True
            or neg.get('rot18_binary_mutant_live_output') != 8590737411
            or neg.get('rot18_binary_mutant_rejected_by_byte_gate') is not True
            or neg.get('rot18_binary_mutant_rejected_by_vector_gate') is not True
            or neg.get('unstripped_stock_c_rejected') is not True):
        raise ValueError('negative/mutant falsification controls incomplete in receipt')


L3_CHAIN = ['opt', 'cone', 'lower', 'attrs', 'print']
L4_ONLY_NODES = ('stock', 'object', 'link', 'run')
NEVER_VERIFIED_FRONTEND = ('front', 'lcnf')

# Monotonic TCB ratchet: trust may shrink, never grow. Any change must tighten or justify these.
TRUST_RATCHET = {
    'max_bv_decide_theorems': 0,
    'max_trusted_sections': 3,
    'max_trusted_subsections': 5,
    'max_trusted_file_entries': 6,
    'max_open_gaps': 4,
}

BV_DECIDE_FORBIDDEN_FILES = (
    'LeanNative/Proofs/AxiomAudit.lean',
    'LeanNative/Proofs/AxiomCone.lean',
    'turbo-lean.toml',
)


def trust_ratchet_counts():
    """Measure current trust surface so `validate` can reject TCB growth fail-closed."""
    bv_tokens = 0
    for rel in BV_DECIDE_FORBIDDEN_FILES:
        txt = (ROOT / rel).read_text(encoding='utf-8')
        bv_tokens += len(re.findall(r'bvDecideTheorems|_native\.bv_decide', txt))
    trusted_text = (ROOT / 'TRUSTED.md').read_text(encoding='utf-8')
    if '\n## Not trusted\n' not in trusted_text:
        raise ValueError('TRUSTED.md missing ## Not trusted boundary heading for TRUST_RATCHET')
    trusted_body = trusted_text.split('\n## Not trusted\n', 1)[0]
    trusted_sections = [ln for ln in trusted_body.splitlines() if ln.startswith('## ')]
    trusted_subsections = [ln for ln in trusted_body.splitlines() if ln.startswith('### ')]
    trusted_file_entries = re.findall(r'^`[^`]+`,\s+\d+\s+lines\b', trusted_body, re.M)
    return {
        'bv_decide_theorems': bv_tokens,
        'trusted_sections': len(trusted_sections),
        'trusted_subsections': len(trusted_subsections),
        'trusted_file_entries': len(trusted_file_entries),
        'open_gaps': len(PROOF_GAP_LEDGER),
    }


def validate(data):
    ratchet = trust_ratchet_counts()
    for metric, limit_key in (
        ('bv_decide_theorems', 'max_bv_decide_theorems'),
        ('trusted_sections', 'max_trusted_sections'),
        ('trusted_subsections', 'max_trusted_subsections'),
        ('trusted_file_entries', 'max_trusted_file_entries'),
    ):
        if ratchet[metric] > TRUST_RATCHET[limit_key]:
            raise ValueError(f"{metric} count {ratchet[metric]} exceeds TRUST_RATCHET ({TRUST_RATCHET[limit_key]})")
    open_gaps = max(ratchet['open_gaps'], len(data['proof_gap_ledger']))
    if open_gaps > TRUST_RATCHET['max_open_gaps']:
        raise ValueError(f"open gap count {open_gaps} exceeds TRUST_RATCHET ({TRUST_RATCHET['max_open_gaps']})")

    nodes = data['boundaries']
    if {k: n['upstream'] for k, n in nodes.items()} != PARENTS:
        raise ValueError('changed production dependencies')
    has_l4 = bool(data['artifacts'])
    if has_l4:
        if len(data['artifacts']) != 1:
            raise ValueError('expected single authenticated slice artifact receipt')
        verify_artifact_receipt(data['artifacts'][0], expected_tree=data['source_inventory'])

    for key, n in nodes.items():
        if n['risk'] not in ('critical', 'high'):
            raise ValueError(f'invalid risk: {key}')
        if key in NEVER_VERIFIED_FRONTEND:
            if n['slice_level'] != 'L0' or n['observed'] is not False or n['discharged'] != []:
                raise ValueError(f'frontend TCB boundary {key} cannot claim verified slice coverage')
        elif key in SLICE_INSTANCES:
            exp_level, _, exp_discharged = SLICE_INSTANCES[key]
            if n['slice_level'] != exp_level or n['observed'] is not False:
                raise ValueError(f'unexpected offline slice claim on {key}: {n["slice_level"]}')
            if n['discharged'] != exp_discharged or not n['slice_proofs']:
                raise ValueError(f'missing kernel-audited slice proofs on {key}')
        elif key in L4_ONLY_NODES:
            if not has_l4:
                if n['slice_level'] != 'L0' or n['observed'] is not False or n['discharged'] != []:
                    raise ValueError(f'inventory cannot authenticate {key} without L4 artifact receipt')
            else:
                if n['slice_level'] != 'L4' or n['observed'] is not True or not n['discharged']:
                    raise ValueError(f'incomplete L4 artifact claim on {key}')
        else:
            raise ValueError(f'unknown boundary {key}')

    expected_path_ids = ['lnir0_to_emitted_llvm_ir'] + (['lnir0_to_validated_x86_64_elf'] if has_l4 else [])
    if [p['id'] for p in data['certified_paths']] != expected_path_ids:
        raise ValueError('unexpected certified_paths list')
    for p in data['certified_paths']:
        if any(b in NEVER_VERIFIED_FRONTEND for b in p['boundaries']):
            raise ValueError('certified path cannot include unproved Lean source/LCNF frontend')


def report(artifact_receipt: dict | None = None):
    files = inventory()
    program()
    audited_pure = load_pure_kernel_audit_set()
    if artifact_receipt is not None:
        verify_artifact_receipt(artifact_receipt, expected_tree=TREE)

    nodes = {}
    for key, parents, module, name, src, dst, needs, check, trust, risk, close in EDGES:
        if key in nodes or any(p not in nodes for p in parents) or trust not in TRUST:
            raise ValueError(f'invalid edge {key}')
        proofs = [locate(files, m, n, 'theorem', audited_pure) for m, n in CONTRACTS.get(key, [])]
        slice_level = 'L0'
        slice_proofs = []
        discharged = []
        observed = False
        if key in SLICE_INSTANCES:
            slice_level, inst_thms, discharged = SLICE_INSTANCES[key]
            slice_proofs = [locate(files, m, n, 'theorem', audited_pure) for m, n in inst_thms]
            discharged = list(discharged)
        elif artifact_receipt is not None and key in L4_ONLY_NODES:
            slice_level = 'L4'
            observed = True
            if key == 'stock':
                discharged = [
                    'overridden C definitions stripped (0 remaining)',
                    'uint64_t l_sipRoundV1(uint64_t, uint64_t) prototype & direct _lean_main relocation verified',
                ]
            elif key == 'object':
                slice_proofs = [locate(files, m, n, 'theorem', audited_pure) for m, n in CONTRACTS['object']]
                discharged = [
                    '29-byte l_sipRoundV1 and 17-byte l_rotl64Sip .text match pure-kernel x86-64 decoder (all 2^128 inputs)',
                    '0 internal relocations inside l_sipRoundV1 and l_rotl64Sip in lnir.o',
                ]
            elif key == 'link':
                discharged = [
                    'disjoint global T symbols across lnir.o (13 native decls) and stock.o (main, _lean_main)',
                    'resolved final-ELF <_lean_main> call instruction targets exact <l_sipRoundV1> VMA',
                ]
            elif key == 'run':
                discharged = [
                    'pinned vectors (1,2)->15032795139 & (2^64-1,1)->1073750016 + 39 boundary/PRNG vectors + 2^64 rejection',
                    'live binary byte-24 (0x11->0x12) rot18 patch changes output to 8590737411 and fails byte+vector gates',
                ]

        nodes[key] = dict(upstream=parents, implementation=locate(files, module, name) if module else None,
                          source=src, target=dst, requires=needs, mechanism=check, tcb=trust,
                          related_contracts=proofs, contract_ceiling='L2' if proofs else None,
                          slice_level=slice_level, slice_proofs=slice_proofs,
                          observed=observed, discharged=discharged, risk=risk, close=close)

    if 'run' not in nodes or not CONTRACTS.keys() <= nodes.keys():
        raise ValueError('missing execution or contract boundary')
    for key, node in nodes.items():
        node['downstream'] = [k for k, n in nodes.items() if key in n['upstream']]
        if not node['downstream'] and key != 'run':
            raise ValueError(f'disconnected obligation: {key}')
        direct = {node['tcb']}
        if key == 'stock':
            direct.update(['runtime', 'abi', 'toolchain'])
        node['trust_dependencies'] = sorted(direct.union(
            *(nodes[p]['trust_dependencies'] for p in node['upstream'])))

    pipeline = (ROOT / 'LeanNative/Transform/Pipeline.lean').read_text(encoding='utf-8')
    passes = re.findall(r'name := "([^"]+)", runModule := (\w+\.runModule)', pipeline)
    if len(passes) != 4:
        raise ValueError('review default pass inventory')

    certified_paths = [
        {
            'id': 'lnir0_to_emitted_llvm_ir',
            'maturity_level': 'L3',
            'root_declarations': ['l_sipRoundV1', 'l_rotl64Sip', 'l_sipRoundV0'],
            'boundaries': list(L3_CHAIN),
            'entry_semantics': 'LNIR0 / OmniEval on production-ingested sipRoundRawModule (all 2^128 UInt64 pairs)',
            'exit_semantics': 'LLVMAst.parseModule (ExtAttrs.emitModuleLLVMExtAttr? (BuildExe.selected ...)) / LLVMAst.execFn',
            'headline_theorems': [
                'LeanNative.Proofs.Continuity.pipeline_emit_llvm_sim_fn',
                'LeanNative.Proofs.Continuity.rotl64Sip_emitted_llvm_correct',
                'LeanNative.Proofs.Continuity.sipRoundV0_emitted_llvm_correct',
                'LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct',
            ],
            'unverified_upstream_tcb': ['front', 'lcnf', 'ingest (L1 syntactic IngestCert only)'],
            'residual_trust': ['kernel', 'abi'],
        }
    ]
    artifacts = []
    if artifact_receipt is not None:
        artifacts = [artifact_receipt]
        certified_paths.append({
            'id': 'lnir0_to_validated_x86_64_elf',
            'maturity_level': 'L4',
            'root_declarations': ['l_sipRoundV1', 'l_rotl64Sip'],
            'boundaries': ['opt', 'cone', 'lower', 'attrs', 'print', 'object', 'stock', 'link', 'run'],
            'entry_semantics': 'LNIR0 / OmniEval on SipRound.lean + SipMain.lean hybridcone (all 2^128 UInt64 pairs for native kernel)',
            'exit_semantics': 'Validated Linux x86-64 ELF executable (.text 29B/17B kernel-decoded + relocation + live rot18 mutation verified)',
            'headline_theorems': [
                'LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct',
                'LeanNative.Proofs.Continuity.x86SipRoundV1Bytes_decoded_correct',
                'LeanNative.Proofs.Continuity.x86Rotl64SipBytes_decoded_correct',
                'LeanNative.Proofs.Continuity.x86SipRoundV1ByteMutant18_refuted',
            ],
            'elf_sha256': artifact_receipt['artifacts']['elf_sha256'],
            'unverified_upstream_tcb': ['front', 'lcnf', 'ingest (L1 syntactic IngestCert only)'],
            'residual_trust': sorted(set(TRUST)),
        })

    unbound = ([] if artifact_receipt is not None else
               ['host triple', 'argv', 'sysroot', 'imports', 'runtime C provider',
                'headers', 'Clang', 'linker', 'loaded libraries'])

    result = dict(
        schema='continuity.v3',
        reviewed_base=BASE,
        source_inventory=TREE,
        evidence_kind=('source + AxiomAudit pure-kernel cone + authenticated L4 x86-64 ELF receipt'
                       if artifact_receipt is not None else
                       'source + AxiomAudit pure-kernel cone inspection; no ELF artifact observation'),
        axiom_audit_pure_theorem_count=len(audited_pure),
        program_sha256=PROGRAM,
        harness_sha256=hashlib.sha256(HARNESS).hexdigest(),
        fixture_sha256=hashlib.sha256((ROOT / SIP).read_bytes()).hexdigest(),
        planned_only=artifact_receipt is None,
        unbound=unbound,
        link_plans=[link_plan(native, main) for native in (False, True) for main in (False, True)],
        entrypoints=[locate(files, m, n) for m, n in [
            ('Driver/Main', 'runMain'), (DRIVER, 'buildExecutable'),
            (DRIVER, 'classifyAndEmitSource'), (DRIVER, 'classifyFromIngested'),
            (DRIVER, 'stripOverriddenCDefs'), (DRIVER, 'constReadWrappers'),
            ('Driver/BackendMode', 'planBackendDispatch'), ('IR/Types', 'hostDefault'),
            ('Backend/LLVMAst/Eval', 'execFn')]],
        semantics=[locate(files, 'Semantics/OmniEval', 'OmniEval', 'inductive'),
                   locate(files, 'IR/LNIR0', 'Code', 'inductive')],
        trusted_contract=files['TRUSTED.md'],
        input=dict(path=SIP, blob=files[SIP],
                   root='sipRoundV1', helper='rotl64Sip', target='x86_64-unknown-linux-gnu',
                   mode='hybrid', opt='-O3', lto='off',
                   harness=('validated SipMain.lean ELF via validate_artifact.py'
                            if artifact_receipt is not None else
                            'separate, unexecuted slice.py output')),
        default_passes=passes,
        boundaries=nodes,
        artifacts=artifacts,
        certified_paths=certified_paths,
        proof_gap_ledger=PROOF_GAP_LEDGER,
        open_by_risk={r: [k for k, n in nodes.items() if n['risk'] == r and n['slice_level'] in ('L0', 'L1', 'L2')]
                      for r in ('critical', 'high')},
        tcb={k: dict(trusted=v[0], failure=v[1], reduce=v[2]) for k, v in TRUST.items()},
        outside_slice=['lnir', 'lakeLlvm', 'optimize/DAG', 'ThinLTO', 'arm64', 'riscv64',
                       'macosArm64', 'macosX86_64', 'hostUnknown', 'Embedded', 'CUDA', 'Metal', 'TPU'],
    )
    validate(result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifact-receipt', help='path to authenticated continuity.artifact.v1 JSON receipt')
    parser.add_argument('--require-l3', action='store_true',
                        help='require at least the L3 LNIR0->emitted-LLVM certified production path')
    parser.add_argument('--require-certified', action='store_true',
                        help='require an authenticated L4 ELF artifact receipt bound to TREE and PROGRAM')
    args = parser.parse_args()
    receipt_data = None
    if args.artifact_receipt:
        receipt_data = json.loads(Path(args.artifact_receipt).read_text(encoding='utf-8'))
    result = report(artifact_receipt=receipt_data)
    print(json.dumps(result, indent=2, sort_keys=True))
    if args.require_l3 and not any(p['maturity_level'] in ('L3', 'L4') for p in result['certified_paths']):
        raise SystemExit('no L3 certified production path')
    if args.require_certified and not result['artifacts']:
        raise SystemExit('no certified production path: L4 artifact receipt required')
