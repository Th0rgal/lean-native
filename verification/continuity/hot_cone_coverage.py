#!/usr/bin/env python3
"""Execution-weighted hot-cone coverage report and fail-closed validator (TASK-G5-008).

Hot-cone weights are declaration entries per measured run of each workload's pinned harness. They
are an execution model derived from the pinned sources, never a measured profile, and they are never
combined with stage percentages: whole-module closure and proof-gap levels stay separate.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
from fractions import Fraction
from pathlib import Path
import re
import subprocess
import types

SCHEMA, TASK_ID, HARNESS = 'lean-native.hot_cone_coverage.v1', 'TASK-G5-008', 'benchmarks/lab/run_bench.py'
WORKLOAD_IDS = ('WL-NUM-HOTPOLY', 'WL-HASH-XXH64', 'WL-CODEC-JSONTAPE', 'WL-UI-SDF', 'WL-CRYPTO-SIPROUND')
CLASSES = ('kernel_checked_theorem', 'passed_executable_check', 'external_assumption', 'open_obligation')
CLASS_RULES = types.MappingProxyType({
    'kernel_checked_theorem': 'audit-registered pure-kernel theorem covering the cone contract, with discharged premises and an explicit scope',
    'passed_executable_check': (
        'Matching observations and a passed timing gate for the named declaration in the workload. '
        'For csimp-stock, count entries to a replaced declaration or a replacement-only block '
        'against stock Lean without @[csimp]. Shared helpers receive no executable credit. '
        'A separately counted shared declaration remains open without independent evidence. '
        'inner_declarations is an unweighted inventory and never inherits the enclosing class. '
        'backend-hybrid compares lean-native against lake-llvm.'),
    'external_assumption': 'no in-repo contract for the cone; behaviour delegated to named continuity TCB classes',
    'open_obligation': 'no audit theorem or passed executable comparison establishing this specific obligation; obligation recorded as a continuity gap or boundary',
})
WEIGHT_SEMANTICS = ('hot_path_weight_permille is the largest-remainder share of declaration entries per measured run; '
                    'hot_path_weight_rational is the exact entry share and hot_path_weight is permille/1000; weights '
                    'are an execution model, never stage percentages, and are never combined across workloads. '
                    'Class totals count entries to the named declarations only. They measure neither time spent in helpers '
                    'nor continuous proof of the benchmark binary. '
                    'Historical timings apply only to the recorded revision.')
CLOSURE_SEMANTICS = 'whole_module_closure reports committed backend receipt counts only. Missing receipts give unknown closure. Closure is never mixed into hot_cone_weights_by_class'
LEDGER_KEYS = ('id', 'boundaries', 'severity', 'current_level', 'target_level', 'blocking_tcb')
TOP_KEYS = ('schema', 'task_id', 'source_revision', 'continuity_source_inventory', 'continuity_reviewed_base',
            'continuity_certified_paths', 'proof_gap_ledger', 'evidence_classes', 'weight_semantics',
            'whole_module_closure_semantics', 'workloads')
CERT_PATH_KEYS = ('id', 'maturity_level', 'root_declarations', 'boundaries')
WORKLOAD_KEYS = ('workload_id', 'workload_source', 'harness_source', 'workload_source_blob', 'registry_status',
                 'registry_pinned_revision', 'registry_correctness_placeholder', 'executable_record', 'weight_basis',
                 'hot_cone_count', 'hot_cone_denominator', 'hot_cones', 'whole_module_closure', 'hot_cone_weights_by_class')
EXEC_REC_KEYS = ('pair_id', 'git_head', 'gate_passed', 'evidence_quality', 'path')
CONE_KEYS = ('csimp_comparison', 'declaration', 'declaration_source', 'entries_per_run', 'evidence_class', 'evidence_refs',
             'discharged_premises', 'scope', 'residual_open_obligations', 'inner_declarations',
             'hot_path_weight_permille', 'hot_path_weight_rational', 'hot_path_weight')
CLOSURE_STOCK_KEYS = ('backend', 'receipt_present', 'fully_proved_closure')
CLOSURE_RECEIPT_KEYS = ('backend', 'proved_count', 'compiled_count', 'fallback_count', 'fully_proved_closure',
                        'policy_excluded_fallback_count', 'unexplained_fallback_count', 'row4_gate_holds', 'receipt_present')
FORBIDDEN_COMPOSITE_KEYS = ('end_to_end_percent', 'combined_percent', 'average_percent', 'overall_percent', 'aggregate_percent', 'weighted_percent', 'mean_coverage', 'sum_of_stages', 'total_coverage_pct', 'overall_coverage', 'total_coverage', 'combined_coverage', 'composite_coverage', 'aggregate_coverage', 'overall_score')
SECRET_PATTERNS = ('/var/lib/orb-' + 'node', '/var/lib/sandboxed-' + 'node', '/home/', '/Users/', 'orb-mac-tether', 'dgx-' + 'spark', 'managed-' + 'mm', 'nip' + 'pur', 'ash' + 'ur', 'umb' + 'rel', 'lease_token', 'api_key', 'apikey', 'ghp_', 'github_pat_', 'AKIA', 'BEGIN RSA PRIVATE KEY', 'BEGIN OPENSSH PRIVATE KEY', 'password')
UUID_RE = re.compile(r'\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b', re.I)
HEX40_RE = re.compile(r'^[0-9a-f]{40}$')
AUDIT_BLOCK_RE = re.compile(r'def pureKernelTheorems\s*:\s*List Name\s*:=\s*\[(.*?)\n  \]', re.S)
AUDIT_NAME_RE = re.compile(r'``([A-Za-z0-9_.]+)')
HARNESS_BLOCK_RE = re.compile(r'-- BEGIN benchmarks/lab pinned SipRound harness.*?-- END benchmarks/lab pinned SipRound harness --', re.S)
NS, LAB = 'LeanNative.Proofs.Continuity.', 'benchmarks/lab/results/'
FRONT, CLANG, STOCK = ('gap-frontend-lcnf-semantics',), ('gap-general-clang-x86-translation-validation',), ('gap-stock-emitc-io-harness',)
STD_TCB, SRC_TCB = ('dispatch', 'toolchain', 'host'), ('frontend', 'toolchain', 'host')
SIP_OPEN = CLANG + STOCK + ('lower',)
SIP_RESID = FRONT + ('gap-boxed-shim-interproc-bytemem',) + CLANG + STOCK
SIP_PREMISES = ('ExprDenote first-order kernel Lean.Expr evaluation of the elaboration-time definition', 'production-ingested sipRoundRawModule opt/cone/lower/attrs/print slice instances', 'pure-kernel x86-64 decoder agreement with the emitted .text bytes')
HOTPOLY, XXH = LAB + 'WL-NUM-HOTPOLY.backend-hybrid.json', LAB + 'WL-HASH-XXH64.csimp-stock.json'
JSONT, SDF = LAB + 'WL-CODEC-JSONTAPE.csimp-stock.json', LAB + 'WL-UI-SDF.csimp-stock.json'
SIP = LAB + 'WL-CRYPTO-SIPROUND.backend-hybrid.json'
# Narrative claims, including the failed SipRound gate, belong to these exact records.
RECEIPT_SHA256 = types.MappingProxyType({
    HOTPOLY: 'd121eaca05a10430de2f1f0ec2d8e6921fdd1fe4ab28608d5efe6e56d5389703',
    XXH: 'e791575e79bf5b1c4e3a1cb243dca96dcb8baabbd0ee6492cd06accb00294218',
    JSONT: '7c7dfc0a6f5a1bfa0bdca40a4163868f4a0a3adcfc2026fb629d4edbcd4c5561',
    SDF: 'a67277f348b2cf3874f4ae18d3d1de99e0c150b0a45b668d7f01eeccbc4ac2f6',
    SIP: '6d080630a68505b722fd5cca4f8f1de245bf99aed45134eaf566d01dee90ca63',
})
ENTRY = 'stock EmitC entrypoint printing work_units, error_count and digest'
JSON_INNER = ('indexJsonObjectOpt', 'indexJsonObjectWith', 'scanJsonQuoteWordStrided', 'byteAt', 'readWord64LEOpt', 'swarZeroByte', 'swarHit', 'skipWs', 'scanRawValue',
              'ByteSlice.getByteD', 'verifyJsonlTape')
SDF_INNER = ('sdfRoundedRect16Opt', 'outLenFast', 'outLenShipped', 'isqrt')

# The declaration-entry denominator is independent of the replacement inventory.
# Bind credit to the actual csimp equation in the hash-pinned workload source.
CSIMP_REPLACEMENTS = types.MappingProxyType({
    XXH: ('xxh64Slice_csimp', 'xxh64Slice', 'xxh64SliceFast', ('mixBlocksU', 'readWord64U')),
    JSONT: ('indexJsonObject_csimp', 'indexJsonObjectRef', 'indexJsonObjectOpt', ()),
    SDF: ('sdfRoundedRect16_csimp', 'sdfRoundedRect16Ref', 'sdfRoundedRect16Opt', ()),
})


def csimp_comparison(path, decl):
    if path not in CSIMP_REPLACEMENTS:
        return None
    theorem, lhs, rhs, blocks = CSIMP_REPLACEMENTS[path]
    if decl != lhs and decl not in blocks:
        return None
    return {'theorem': theorem, 'reference': lhs, 'replacement': rhs,
            'credit': 'replacement_entry_only' if decl == lhs else 'replacement_only_block',
            'credited_declaration': decl}


def has_csimp_equation(source, comparison):
    line = ('@[csimp] theorem {theorem} : @{reference} = @{replacement} := by'
            .format(**comparison))
    return source.splitlines().count(line) == 1


def cone(decl, entries, cls, refs, scope, residual=(), inner=(), src='workload_source', premises=()):
    return types.MappingProxyType({
        'declaration': decl, 'declaration_source': src, 'entries_per_run': entries, 'evidence_class': cls,
        'evidence_refs': tuple(refs), 'discharged_premises': tuple(premises), 'scope': scope,
        'residual_open_obligations': tuple(residual), 'inner_declarations': tuple(inner),
    })

def workload(wid, source, record, basis, cones, harness=None):
    return types.MappingProxyType({
        'workload_id': wid, 'workload_source': source, 'harness_source': harness,
        'executable_record': record, 'weight_basis': basis, 'hot_cones': tuple(cones),
    })

WORKLOADS = (
    workload('WL-NUM-HOTPOLY', 'benchmarks/HotPolyBenchmark.lean', HOTPOLY, 'declaration entries per measured run of the pinned harness (runLoop over 2,000,000 iterations); recursive base cases are not counted', [
        cone('main', 1, 'external_assumption', STD_TCB, ENTRY, STOCK),
        cone('runLoop', 2000000, 'passed_executable_check', [HOTPOLY], '2,000,000 accumulator iterations over hotCone; hybrid LNIR0->LLVMAst candidate vs stock lake-llvm reference, 11 A/B and 11 A/A pairs, gate passed (ab_gain_permille 29 >= 2 * aa_spread_permille 6)', FRONT + CLANG),
        cone('hotCone', 2000000, 'passed_executable_check', [HOTPOLY], '@[noinline] arithmetic cone entering hotStep once per iteration; same passed backend-hybrid gate', FRONT + CLANG),
        cone('hotStep', 2000000, 'passed_executable_check', [HOTPOLY], 'leaf cone (x*8, +0, double XOR) rewritten by the four default passes; same passed backend-hybrid gate', FRONT + CLANG)]),
    workload('WL-HASH-XXH64', 'benchmarks/Wave3Dogfood/Xxh64Slice.lean', XXH, 'declaration entries per measured run of the pinned harness (8192-byte payload; sweep over 3 rounds x 4096 slice lengths = 12,288 slices, 780,288 block steps, 18,432 tail word steps, 29,184 readWord64LE entries = 18,432 full tail words + 10,752 partial-word reads); recursive base cases are not counted', [
        cone('main', 1, 'external_assumption', STD_TCB, ENTRY, STOCK),
        cone('payload', 1, 'external_assumption', SRC_TCB, 'SplitMix64 payload of 8192 bytes built once per run; no in-repo statement of its contract', FRONT),
        cone('sweep', 1, 'external_assumption', SRC_TCB, 'driver folding 12,288 slice hashes over 3 rounds x 4096 lengths; no in-repo statement of its contract', FRONT),
        cone('xxh64Slice', 12288, 'passed_executable_check', [XXH], 'shipped kernel entered once per slice and csimp-replaced by xxh64SliceFast (xxh64Slice_csimp, xxh64Slice_eq_fast); passed csimp-stock gate (ab_gain_permille 427 >= 2 * aa_spread_permille 14)', FRONT + CLANG, ('xxh64SliceFast', 'mixWordsFast')),
        cone('mixBlocksU', 780288, 'passed_executable_check', [XXH], '32-byte block steps of the USize block loop (mixBlocksU_eq, mixWordsFast_eq); passed csimp-stock gate', FRONT + CLANG),
        cone('readWord64U', 3121152, 'passed_executable_check', [XXH], 'four proof-indexed ByteArray.uget word loads per block step (readWord64U_eq); passed csimp-stock gate', FRONT + CLANG),
        cone('mixWords', 18432, 'open_obligation', FRONT + CLANG,
             'Both variants use the same single-word tail loop after their respective block phases. '
             'The differential gate cannot detect shared tail errors.'),
        cone('readWord64LE', 29184, 'open_obligation', FRONT + CLANG,
             '18,432 full tail words and 10,752 partial reads share the same loader in both variants. '
             'The csimp replacement for readWord64LERef does not replace readWord64LE.'),
        cone('mix64Word', 3183104, 'open_obligation', FRONT + CLANG,
             'Stock csimp comparison covers the workload digest. Of the mixer calls, 3,162,624 occur in the '
             'slice (block words, tail words, partial reads and finalizers), 12,288 in the sweep and 8,192 in '
             'payload generation. The replacement equality preserves the slice result. The shared mixer has '
             'identical implementations on both sides, so this gate cannot check a shared mixer error.')]),
    workload('WL-CODEC-JSONTAPE', 'benchmarks/Wave3Dogfood/JsonTape.lean', JSONT, 'declaration entries per measured run of the pinned harness (256 documents; sweep over 40 rounds = 10,240 indexer entries); inner declarations have no separate count or evidence credit', [
        cone('main', 1, 'external_assumption', STD_TCB, ENTRY, STOCK),
        cone('document', 256, 'external_assumption', SRC_TCB, '256 deterministic JSON-RPC style documents built once per run; no in-repo statement of its contract', FRONT),
        cone('sweep', 1, 'external_assumption', SRC_TCB, 'driver over 40 rounds x 256 documents folding 81,920 indexed entries; no in-repo statement of its contract', FRONT),
        cone('indexJsonObjectRef', 10240, 'passed_executable_check', [JSONT], 'Only the indexer replacement is compared, once per document per round. '
             'indexJsonObjectOpt changes the quote scanner. Shared code including indexJsonObjectWith, '
             'skipWs, scanRawValue, byteAt and verifyJsonlTape remains unchecked by this comparison '
             '(indexJsonObjectRef_eq_opt, indexJsonObject_csimp); passed csimp-stock gate (ab_gain_permille 221 >= 2 * aa_spread_permille 3)', FRONT + CLANG, JSON_INNER)]),
    workload('WL-UI-SDF', 'benchmarks/Wave3Dogfood/SdfLayout.lean', SDF, 'declaration entries per measured run of the pinned harness (rasterDigest over 4 frames x 8 scene rectangles = 976,096 pixel evaluations + 1 centre-pixel check in main = 976,097 sdfRoundedRect16Ref entries); inner declarations have no separate count or evidence credit', [
        cone('main', 1, 'external_assumption', STD_TCB, ENTRY, STOCK),
        cone('rasterDigest', 1, 'external_assumption', SRC_TCB, 'driver over 4 frames x 8 scene rectangles folding 976,096 pixel evaluations; no in-repo statement of its contract', FRONT, ('scene',)),
        cone('sdfRoundedRect16Ref', 976097, 'passed_executable_check', [SDF], 'Only the sdfRoundedRect16Opt replacement is compared at 976,097 entries, including the centre check. '
             'The outLenFast shortcut changes axis-aligned cases. Shared isqrt and common geometry '
             'remain unchecked by this comparison '
             '(sdfRoundedRect16Ref_eq_opt, sdfRoundedRect16_csimp); passed csimp-stock gate (ab_gain_permille 409 >= 2 * aa_spread_permille 0); replacement equivalence holds for all pixels including corners. isqrt_mul_self establishes the square-root property for m * m when m < 2^32', FRONT + CLANG, SDF_INNER)]),
    workload('WL-CRYPTO-SIPROUND', 'verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean', SIP, 'declaration entries per measured run of the pinned harness appended by benchmarks/lab/run_bench.py (runSipLoop over 2,000,000 iterations: 2 sipRoundV0 and 2 sipRoundV1 entries, 10 rotl64Sip and 4 rotl32Chacha entries per iteration); recursive base cases are not counted', [
        cone('main', 1, 'external_assumption', STD_TCB, ENTRY, STOCK, src='pinned_harness'),
        cone('runSipLoop', 2000000, 'open_obligation', SIP_OPEN, 'pinned harness loop; the committed backend-hybrid record matches digest 3886207224923293643 and work_units 2000000 but its gate failed (ab_gain_permille = 0) and --backend=lnir fails closed on l_rotl32Chacha___boxed', src='pinned_harness'),
        cone('sipCompressWord', 2000000, 'open_obligation', SIP_OPEN, 'pinned harness composition entering sipRoundV0 and sipRoundV1 twice per iteration; no audit theorem and no passed gate', src='pinned_harness'),
        cone('chachaQuarterFold', 2000000, 'open_obligation', SIP_OPEN, 'pinned harness composition entering rotl32Chacha four times per iteration; no audit theorem and no passed gate', src='pinned_harness'),
        cone('sipRoundV0', 4000000, 'kernel_checked_theorem', [NS + 'sipRoundV0_kernel_expr_correct', NS + 'sipRoundV0_emitted_llvm_correct', NS + 'x86_sipRoundV0_tv_correct'], 'scalar UInt64 kernel on the L3 lnir0_to_emitted_llvm_ir path plus kernel-decoded x86-64 bytes for all 2^128 (v0, v1) pairs', SIP_RESID, premises=SIP_PREMISES),
        cone('sipRoundV1', 4000000, 'kernel_checked_theorem', [NS + 'sipRoundV1_kernel_expr_correct', NS + 'sipRoundV1_emitted_llvm_correct', NS + 'sipRoundV1_kernel_expr_to_x86_bytes_end_to_end', NS + 'x86_sipRoundV1_tv_correct'], 'scalar UInt64 kernel on the L3 path plus its 29-byte kernel-decoded x86-64 .text for all 2^128 (v0, v1) pairs', SIP_RESID, premises=SIP_PREMISES),
        cone('rotl64Sip', 20000000, 'kernel_checked_theorem', [NS + 'rotl64Sip_kernel_expr_correct', NS + 'rotl64Sip_emitted_llvm_correct', NS + 'x86_rotl64Sip_tv_correct'], 'scalar UInt64 rotate on the L3 path plus its 17-byte kernel-decoded x86-64 .text', SIP_RESID, premises=SIP_PREMISES),
        cone('rotl32Chacha', 8000000, 'kernel_checked_theorem', [NS + 'rotl32Chacha_kernel_expr_correct', NS + 'x86_rotl32Chacha_tv_correct'], 'UInt32 rotate: kernel Expr semantics plus 13-byte x86-64 translation validation only; absent from the L3 opt..print slice instances', FRONT + CLANG + ('lower',), premises=SIP_PREMISES[:1] + SIP_PREMISES[2:])], harness=HARNESS),
)

def check(out, cond, msg):
    if not cond:
        out.append(msg)

def ledger(gap):
    return {k: gap[k] for k in LEDGER_KEYS}

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args], text=True, stderr=subprocess.PIPE).strip()

def require_committed_inputs(repo):
    """The compiler tree is checked separately by continuity.report.inventory."""
    paths = [HARNESS, 'verification/continuity/report.py', 'verification/continuity/hot_cone_coverage.py']
    for spec in WORKLOADS:
        paths.extend([spec['workload_source'], spec['executable_record'],
                      f"registry/workloads/{spec['workload_id']}.json"])
    changed = git(repo, 'diff', '--name-only', 'HEAD', '--', *paths)
    if changed:
        raise ValueError(f'coverage inputs differ from HEAD: {changed}')


def continuity(repo):
    require_committed_inputs(repo)
    spec = importlib.util.spec_from_file_location('lean_native_continuity_report', Path(repo) / 'verification/continuity/report.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def audit_set(repo):
    block = AUDIT_BLOCK_RE.search((Path(repo) / 'LeanNative/Proofs/AxiomAudit.lean').read_text(encoding='utf-8'))
    if not block:
        raise ValueError('could not parse pureKernelTheorems in LeanNative/Proofs/AxiomAudit.lean')
    return set(AUDIT_NAME_RE.findall(block.group(1)))

def harness_text(repo):
    block = HARNESS_BLOCK_RE.search((Path(repo) / HARNESS).read_text(encoding='utf-8'))
    return block.group(0) if block else ''

def permille(entries):
    total = sum(entries)
    out = [e * 1000 // total for e in entries]
    for i in sorted(range(len(entries)), key=lambda i: (-(entries[i] * 1000 % total), i))[:1000 - sum(out)]:
        out[i] += 1
    return out

def canonical(report):
    return json.dumps(report, indent=2, sort_keys=True)

def closure(rec):
    receipt = rec.get('opt_backend_receipt')
    if not receipt:
        return {'backend': None, 'receipt_present': False, 'fully_proved_closure': None}
    return {**{k: receipt[k] for k in ('backend', 'proved_count', 'compiled_count', 'fallback_count', 'fully_proved_closure', 'policy_excluded_fallback_count', 'unexplained_fallback_count', 'row4_gate_holds')}, 'receipt_present': True}

def timing_consistent(rec):
    """Replay the upper medians and integer arithmetic in benchmarks/lab/run_bench.py."""
    n, samples = rec.get('runs'), rec.get('raw_samples')
    if type(n) is not int or n < 11 or not isinstance(samples, dict):
        return False
    medians = []
    for arm in ('aa_pairs_ns', 'ab_pairs_ns'):
        pairs = samples.get(arm)
        if not isinstance(pairs, list) or len(pairs) != n:
            return False
        if not all(isinstance(pair, list) and len(pair) == 2 and
                   all(type(t) is int and t > 0 for t in pair) for pair in pairs):
            return False
        medians.extend(sorted(col)[n // 2] for col in zip(*pairs))
    a, b, ref, opt = medians
    spread = abs(a - b) * 1000 // min(a, b)
    gain = max(0, ref - opt) * 1000 // ref
    expected = dict(aa_ref1_median_ns=a, aa_ref2_median_ns=b, aa_spread_permille=spread,
                    ab_ref_median_ns=ref, ab_opt_median_ns=opt, ab_gain_permille=gain)
    if not all(type(rec.get(k)) is int and rec[k] == v for k, v in expected.items()):
        return False
    passed = gain > 0 and gain >= 2 * spread
    gate, c = rec.get('gate'), rec.get('correctness')
    return (isinstance(gate, dict) and isinstance(c, dict)
            and gate.get('runs_ok') is True and gate.get('beats_control_2x') is passed
            and gate.get('passed') is passed and rec.get('gate_passed') is passed
            and rec.get('validator_smoke_passed') is True
            and type(c.get('error_count')) is int and c['error_count'] == 0
            and c.get('observation_count') == 4 * n + 2
            and c.get('work_units_matched') is True and c.get('digests_matched') is True)


def gate_ok(rec):
    return timing_consistent(rec) and rec['gate_passed']


def valid_pair(rec, path):
    ref, opt = rec.get('ref'), rec.get('opt')
    if not isinstance(ref, dict) or not isinstance(opt, dict):
        return False
    receipt = rec.get('opt_backend_receipt')
    if path.endswith('.csimp-stock.json'):
        return (rec.get('pair_id') == 'csimp-stock' and receipt is None
                and ref.get('variant') == 'strip_csimp' and opt.get('variant') == 'source')
    if (rec.get('pair_id') != 'backend-hybrid' or ref.get('backend') != 'lake-llvm'
            or opt.get('backend') != 'hybrid' or not isinstance(receipt, dict)
            or receipt.get('backend') != 'hybrid'):
        return False
    for name in ('proved', 'compiled', 'fallback', 'policy_excluded_fallback', 'unexplained_fallback'):
        items = receipt.get(name + ('_decls' if name in ('proved', 'compiled', 'fallback') else 's'))
        count = receipt.get(name + '_count')
        if not isinstance(items, list) or type(count) is not int or count != len(items):
            return False
    return (receipt['fallback_count'] == receipt['policy_excluded_fallback_count'] + receipt['unexplained_fallback_count']
            and receipt.get('row4_gate_holds') is (receipt['proved_count'] > 0 and receipt['unexplained_fallback_count'] == 0)
            and receipt.get('fully_proved_closure') is (receipt['compiled_count'] > 0 and receipt['fallback_count'] == 0 and
                 receipt['proved_count'] == receipt['compiled_count']))

def build(repo):
    repo, cont = Path(repo), continuity(repo).report()
    workloads = []
    for spec in WORKLOADS:
        wid, source = spec['workload_id'], spec['workload_source']
        reg = json.loads((repo / 'registry/workloads' / f'{wid}.json').read_text(encoding='utf-8'))
        rec = json.loads((repo / spec['executable_record']).read_text(encoding='utf-8'))
        cones = []
        for sc in spec['hot_cones']:
            c = dict(sc)
            c['csimp_comparison'] = csimp_comparison(spec['executable_record'], sc['declaration'])
            for list_key in ('evidence_refs', 'discharged_premises', 'residual_open_obligations', 'inner_declarations'):
                c[list_key] = list(sc[list_key])
            cones.append(c)
        entries = [c['entries_per_run'] for c in cones]
        total = sum(entries)
        for c, pm in zip(cones, permille(entries)):
            c['hot_path_weight_permille'] = pm
            c['hot_path_weight_rational'] = str(Fraction(c['entries_per_run'], total))
            c['hot_path_weight'] = round(pm / 1000, 6)
        workloads.append({
            'workload_id': wid, 'workload_source': source, 'harness_source': spec['harness_source'],
            'workload_source_blob': git(repo, 'rev-parse', f'HEAD:{source}'), 'registry_status': reg['status'],
            'registry_pinned_revision': reg['inputs']['pinned_revision'],
            'registry_correctness_placeholder': (rec['correctness']['work_units'] != reg['correctness']['work_units'] or rec['correctness']['digest_u64'] != reg['correctness']['digest']),
            'executable_record': {k: rec[k] for k in ('pair_id', 'git_head', 'gate_passed', 'evidence_quality')} | {'path': spec['executable_record']},
            'weight_basis': spec['weight_basis'], 'hot_cone_count': len(cones), 'hot_cone_denominator': total,
            'hot_cones': cones, 'whole_module_closure': closure(rec),
            'hot_cone_weights_by_class': {cls: sum(c['hot_path_weight_permille'] for c in cones if c['evidence_class'] == cls) for cls in CLASSES},
        })
    return {
        'schema': SCHEMA, 'task_id': TASK_ID, 'source_revision': git(repo, 'rev-parse', 'HEAD'),
        'continuity_source_inventory': cont['source_inventory'], 'continuity_reviewed_base': cont['reviewed_base'],
        'continuity_certified_paths': [{k: p[k] for k in ('id', 'maturity_level', 'root_declarations', 'boundaries')} for p in cont['certified_paths']],
        'proof_gap_ledger': [ledger(g) for g in cont['proof_gap_ledger']], 'evidence_classes': dict(CLASS_RULES),
        'weight_semantics': WEIGHT_SEMANTICS,
        'whole_module_closure_semantics': CLOSURE_SEMANTICS,
        'workloads': workloads,
    }

def is_str_list(v):
    return isinstance(v, list) and all(type(x) is str for x in v)

def is_exact_int(v):
    return type(v) is int

def is_exact_bool(v):
    return type(v) is bool

def walk(node, path='$'):
    if isinstance(node, dict):
        yield path, node
        yield from (p for k, v in node.items() for p in walk(v, f'{path}.{k}'))
    elif isinstance(node, list):
        yield from (p for i, v in enumerate(node) for p in walk(v, f'{path}[{i}]'))

def problems(report, repo):
    repo, out = Path(repo), []
    if not isinstance(report, dict):
        return ['report root must be an object']
    cont = continuity(repo)
    cont_rep = cont.report()
    ctx = {'repo': repo, 'audit': audit_set(repo), 'gaps': {g['id'] for g in cont.PROOF_GAP_LEDGER},
           'edges': {e[0] for e in cont.EDGES}, 'tcb': set(cont.TRUST), 'harness': harness_text(repo),
           'specs': {s['workload_id']: s for s in WORKLOADS}}
    for path, obj in walk(report):
        for key in obj:
            low = str(key).lower()
            tokens = set(re.split(r'[^a-z0-9]+', low))
            check(out, not any(bad in low for bad in FORBIDDEN_COMPOSITE_KEYS), f'{path}.{key}: forbidden composite metric key')
            check(out, 'percent' not in low and 'pct' not in tokens and not low.endswith('pct'), f'{path}.{key}: stage percentage key is not allowed')
    check(out, set(report.keys()) == set(TOP_KEYS), f'report root has unexpected or missing keys: {sorted(set(report.keys()) ^ set(TOP_KEYS))}')
    check(out, report.get('schema') == SCHEMA and report.get('task_id') == TASK_ID, 'unknown report schema or task id')
    check(out, report.get('source_revision') == git(repo, 'rev-parse', 'HEAD'), 'stale source_revision')
    check(out, HEX40_RE.match(str(report.get('source_revision', ''))), 'source_revision is not a 40-hex revision')
    check(out, report.get('continuity_source_inventory') == cont.TREE and report.get('continuity_reviewed_base') == cont.BASE, 'continuity pins do not match verification/continuity/report.py')
    expected_paths = [{k: p[k] for k in CERT_PATH_KEYS} for p in cont_rep['certified_paths']]
    check(out, report.get('continuity_certified_paths') == expected_paths, 'continuity_certified_paths does not match the continuity report')
    check(out, [ledger(g) for g in cont.PROOF_GAP_LEDGER] == report.get('proof_gap_ledger'), 'proof_gap_ledger does not match the continuity report')
    check(out, isinstance(report.get('evidence_classes'), dict) and report.get('evidence_classes') == dict(CLASS_RULES), 'evidence_classes rules do not match the pinned taxonomy')
    check(out, type(report.get('weight_semantics')) is str and report.get('weight_semantics') == WEIGHT_SEMANTICS, 'weight_semantics does not match pinned semantics')
    check(out, type(report.get('whole_module_closure_semantics')) is str and report.get('whole_module_closure_semantics') == CLOSURE_SEMANTICS, 'whole_module_closure_semantics does not match pinned semantics')
    workloads = report.get('workloads')
    if not isinstance(workloads, list):
        return out + ['workloads must be a list']
    check(out, [w.get('workload_id') if isinstance(w, dict) and type(w.get('workload_id')) is str else None for w in workloads] == list(WORKLOAD_IDS), 'workload identity mismatch')
    for w in workloads:
        out += workload_problems(w, ctx)
    try:
        text = canonical(report)
    except (TypeError, ValueError):
        return out + ['report cannot be serialized to canonical JSON']
    out += [f'report text contains forbidden pattern {p!r}' for p in SECRET_PATTERNS if p.lower() in text.lower()]
    check(out, not UUID_RE.search(text), 'report text contains a UUID-like identifier')
    return out

def workload_problems(w, ctx):
    if not isinstance(w, dict):
        return ['workload entry must be an object']
    repo, wid, source = ctx['repo'], w.get('workload_id'), w.get('workload_source')
    if type(wid) is not str or type(source) is not str:
        return ['workload_id and workload_source must be strings']
    out = []
    check(out, set(w.keys()) == set(WORKLOAD_KEYS), f'{wid}: workload has unexpected or missing keys')
    spec = ctx['specs'].get(wid)
    if spec is None:
        return out + [f'{wid}: unknown workload identity']
    try:
        reg = json.loads((repo / 'registry/workloads' / f'{wid}.json').read_text(encoding='utf-8'))
    except OSError:
        return out + [f'{wid}: unknown workload identity']
    if spec is None or reg['id'] != wid or reg['inputs']['source'] != source or spec['workload_source'] != source:
        return out + [f'{wid}: unknown workload identity']
    check(out, w.get('harness_source') == spec['harness_source'], f'{wid}: harness_source mismatch')
    check(out, type(w.get('weight_basis')) is str and w.get('weight_basis') == spec['weight_basis'], f'{wid}: weight_basis mismatch')
    check(out, type(w.get('registry_status')) is str and w.get('registry_status') == reg['status'], f'{wid}: registry_status mismatch')
    check(out, type(w.get('workload_source_blob')) is str and w.get('workload_source_blob') == git(repo, 'rev-parse', f'HEAD:{source}'), f'{wid}: stale workload source blob')
    check(out, type(w.get('registry_pinned_revision')) is str and w.get('registry_pinned_revision') == reg['inputs']['pinned_revision'], f'{wid}: stale registry pinned revision')
    exec_meta = w.get('executable_record')
    if not isinstance(exec_meta, dict):
        return out + [f'{wid}: executable_record must be an object']
    check(out, set(exec_meta.keys()) == set(EXEC_REC_KEYS), f'{wid}: executable_record has unexpected or missing keys')
    rec_path = exec_meta.get('path')
    if type(rec_path) is not str or rec_path != spec['executable_record']:
        return out + [f'{wid}: executable_record path does not match pinned spec']
    try:
        raw = (repo / rec_path).read_bytes()
        rec = json.loads(raw)
    except (OSError, TypeError):
        return out + [f'{wid}: missing committed executable record']
    check(out, hashlib.sha256(raw).hexdigest() == RECEIPT_SHA256[rec_path], f'{wid}: evidence changed since scope review')
    check(out, timing_consistent(rec), f'{wid}: raw timings disagree with receipt')
    check(out, valid_pair(rec, rec_path), f'{wid}: wrong benchmark pair or inconsistent backend closure')
    check(out, rec.get('workload_id') == wid and rec.get('source_path') == source, f'{wid}: executable record identity mismatch')
    check(out, rec.get('source_sha256') == hashlib.sha256((repo / source).read_bytes()).hexdigest(), f'{wid}: executable record source_sha256 mismatch')
    # git_head identifies the measured workload. The lab runner landed later,
    # so the receipt binds its bytes separately by SHA-256, not by git_head.
    check(out, rec.get('harness_sha256') == hashlib.sha256((repo / HARNESS).read_bytes()).hexdigest(), f'{wid}: executable record harness_sha256 mismatch')
    check(out, is_exact_bool(exec_meta.get('gate_passed')), f'{wid}: executable record gate_passed must be a boolean')
    for meta_key in ('pair_id', 'git_head', 'gate_passed', 'evidence_quality'):
        check(out, type(exec_meta.get(meta_key)) is type(rec.get(meta_key)) and exec_meta.get(meta_key) == rec.get(meta_key), f'{wid}: executable record {meta_key} mismatch against committed receipt')
    if not isinstance(rec.get('git_head'), str) or not HEX40_RE.fullmatch(rec['git_head']):
        return out + [f'{wid}: invalid receipt revision']
    try:
        check(out, git(repo, 'rev-parse', f"{rec['git_head']}:{source}") == w.get('workload_source_blob'), f'{wid}: executable evidence revision does not match the live source bytes')
    except subprocess.CalledProcessError:
        # Distinguish an unavailable commit from a known commit missing the cited file.
        try:
            git(repo, 'cat-file', '-e', rec['git_head'] + '^{commit}')
        except subprocess.CalledProcessError:
            out.append(f'{wid}: executable evidence revision unavailable')
        else:
            out.append(f'{wid}: historical source missing')
    placeholder = (rec['correctness']['work_units'] != reg['correctness']['work_units'] or rec['correctness']['digest_u64'] != reg['correctness']['digest'])
    check(out, is_exact_bool(w.get('registry_correctness_placeholder')) and w.get('registry_correctness_placeholder') is placeholder, f'{wid}: registry correctness placeholder flag is wrong')
    check(out, reg['status'] != 'active' or not placeholder, f'{wid}: active workload evidence disagrees with the registry correctness pin')
    cones = w.get('hot_cones', [])
    if not isinstance(cones, list) or not cones or any(not isinstance(c, dict) for c in cones):
        return out + [f'{wid}: hot_cones must be a non-empty list of objects']
    decls = [c.get('declaration') for c in cones]
    if any(type(d) is not str or not d for d in decls):
        return out + [f'{wid}: hot cone declaration must be a non-empty string']
    check(out, len(decls) == len(set(decls)), f'{wid}: duplicate hot cone declaration')
    expected_cones = spec['hot_cones']
    expected_by_decl = {c['declaration']: c for c in expected_cones}
    check(out, decls == [c['declaration'] for c in expected_cones], f'{wid}: hot cone declaration sequence does not match pinned harness inventory')
    entries = [c.get('entries_per_run') for c in cones]
    if any(not is_exact_int(e) or e <= 0 for e in entries):
        return out + [f'{wid}: hot cone entries_per_run must be positive integers']
    total = sum(entries)
    check(out, is_exact_int(w.get('hot_cone_denominator')) and is_exact_int(w.get('hot_cone_count')), f'{wid}: hot cone denominator and count must be exact integers')
    check(out, w.get('hot_cone_denominator') == total and w.get('hot_cone_count') == len(cones), f'{wid}: hot cone denominator or count mismatch')
    texts = {'workload_source': (repo / source).read_text(encoding='utf-8'), 'pinned_harness': ctx['harness']}
    for c, pm in zip(cones, permille(entries)):
        out += cone_problems(c, wid, ctx, texts, rec, rec_path, total, pm, expected_by_decl.get(c.get('declaration')))
    if all(is_exact_int(c.get('hot_path_weight_permille')) for c in cones):
        check(out, sum(c['hot_path_weight_permille'] for c in cones) == 1000, f'{wid}: hot cone permille weights do not sum to 1000')
    else:
        out.append(f'{wid}: hot_path_weight_permille must be an exact integer')
    if all(type(c.get('hot_path_weight')) in (int, float) and not is_exact_bool(c.get('hot_path_weight')) for c in cones):
        check(out, abs(sum(c['hot_path_weight'] for c in cones) - 1.0) <= 1e-9, f'{wid}: normalized hot cone weights do not sum to 1.0')
    else:
        out.append(f'{wid}: hot_path_weight must be a number')
    w_by_class = w.get('hot_cone_weights_by_class')
    check(out, isinstance(w_by_class, dict) and set(w_by_class.keys()) == set(CLASSES) and all(is_exact_int(v) for v in w_by_class.values()), f'{wid}: hot_cone_weights_by_class has unexpected keys or non-integer values')
    by_class = {cls: sum(c['hot_path_weight_permille'] for c in cones if c.get('evidence_class') == cls and is_exact_int(c.get('hot_path_weight_permille'))) for cls in CLASSES}
    check(out, w_by_class == by_class and sum(by_class.values()) == 1000, f'{wid}: hot_cone_weights_by_class mismatch')
    w_closure = w.get('whole_module_closure')
    expected_closure = closure(rec)
    expected_closure_keys = CLOSURE_RECEIPT_KEYS if rec.get('opt_backend_receipt') else CLOSURE_STOCK_KEYS
    check(out, isinstance(w_closure, dict) and set(w_closure.keys()) == set(expected_closure_keys), f'{wid}: whole_module_closure has unexpected or missing keys')
    check(out, isinstance(w_closure, dict) and all(type(w_closure.get(k)) is type(expected_closure.get(k)) and w_closure.get(k) == expected_closure.get(k) for k in expected_closure_keys), f'{wid}: whole_module_closure does not match the committed receipt')
    return out

def cone_problems(c, wid, ctx, texts, rec, rec_path, total, pm, spec_cone=None):
    cls, decl, out = c.get('evidence_class'), c.get('declaration'), []
    check(out, set(c.keys()) == set(CONE_KEYS), f'{wid}/{decl}: hot cone has unexpected or missing keys')
    if type(cls) is not str or cls not in CLASSES:
        return out + [f'{wid}/{decl}: hot cone without a valid evidence class']
    if type(decl) is not str or not decl or type(c.get('scope')) is not str or not c.get('scope'):
        return out + [f'{wid}/{decl}: hot cone without a string declaration identity or string scope']
    if type(c.get('declaration_source')) is not str:
        return out + [f'{wid}/{decl}: declaration_source must be a string']
    for list_field in ('evidence_refs', 'discharged_premises', 'residual_open_obligations', 'inner_declarations'):
        if not is_str_list(c.get(list_field)):
            return out + [f'{wid}/{decl}: {list_field} must be a list of strings']
    if spec_cone is not None:
        check(out, c.get('declaration_source') == spec_cone['declaration_source'], f'{wid}/{decl}: declaration_source does not match pinned harness spec')
        check(out, is_exact_int(c.get('entries_per_run')) and c.get('entries_per_run') == spec_cone['entries_per_run'], f'{wid}/{decl}: entries_per_run does not match pinned harness execution count')
        check(out, cls == spec_cone['evidence_class'], f'{wid}/{decl}: evidence_class does not match pinned cone contract')
        check(out, c.get('scope') == spec_cone['scope'], f'{wid}/{decl}: scope does not match pinned cone contract')
        check(out, c.get('evidence_refs') == list(spec_cone['evidence_refs']), f'{wid}/{decl}: evidence_refs do not match pinned cone contract')
        check(out, c.get('discharged_premises') == list(spec_cone['discharged_premises']), f'{wid}/{decl}: discharged_premises do not match pinned cone contract')
        check(out, c.get('residual_open_obligations') == list(spec_cone['residual_open_obligations']), f'{wid}/{decl}: residual_open_obligations do not match pinned cone contract')
        check(out, c.get('inner_declarations') == list(spec_cone['inner_declarations']), f'{wid}/{decl}: inner_declarations do not match pinned cone contract')
    text, refs = texts.get(c.get('declaration_source')), c.get('evidence_refs')
    comparison = csimp_comparison(rec_path, decl)
    check(out, c.get('csimp_comparison') == comparison, f'{wid}/{decl}: wrong csimp comparison')
    if rec_path in CSIMP_REPLACEMENTS:
        check(out, (cls == 'passed_executable_check') == (comparison is not None),
              f'{wid}/{decl}: executable credit must match the replacement inventory')
        if comparison:
            check(out, has_csimp_equation(texts['workload_source'], comparison),
                  f'{wid}/{decl}: missing csimp equation in workload source')
    open_refs = set(ctx['gaps']) | set(ctx['edges'])
    for name in [decl] + c.get('inner_declarations'):
        check(out, text is not None and len(re.findall(rf'def\s+{re.escape(name)}\s*[\(:=]', text)) == 1, f'{wid}/{name}: declaration not found exactly once in its pinned source')
    check(out, is_exact_int(c.get('hot_path_weight_permille')) and c.get('hot_path_weight_permille') == pm, f'{wid}/{decl}: permille weight does not match the entry share')
    check(out, type(c.get('hot_path_weight_rational')) is str and c.get('hot_path_weight_rational') == str(Fraction(c['entries_per_run'], total)), f'{wid}/{decl}: rational weight does not match the entry share')
    check(out, type(c.get('hot_path_weight')) is float and c.get('hot_path_weight') == round(pm / 1000, 6), f'{wid}/{decl}: normalized weight does not match the permille weight')
    check(out, all(r in open_refs for r in c.get('residual_open_obligations')), f'{wid}/{decl}: residual obligation is not a continuity gap or boundary')
    if cls == 'kernel_checked_theorem':
        check(out, refs and all(r in ctx['audit'] for r in refs), f'{wid}/{decl}: theorem citation is not registered in AxiomAudit.pureKernelTheorems')
        check(out, refs and all(decl in r.split('.')[-1] for r in refs), f'{wid}/{decl}: theorem citation does not bind to declaration {decl}')
        check(out, bool(c.get('discharged_premises')), f'{wid}/{decl}: kernel-checked cone without discharged premises')
    elif cls == 'passed_executable_check':
        check(out, refs and all(r == rec_path for r in refs) and gate_ok(rec), f'{wid}/{decl}: no committed executable record with a passed gate')
        check(out, bool(c.get('residual_open_obligations')), f'{wid}/{decl}: passed gate without residual open obligations')
    elif cls == 'external_assumption':
        check(out, refs and all(r in ctx['tcb'] for r in refs), f'{wid}/{decl}: external assumption without a named continuity TCB class')
    else:
        check(out, refs and all(r in open_refs for r in refs), f'{wid}/{decl}: open obligation without a continuity gap or boundary reference')
    return out

def validate_report(report, repo_root):
    found = problems(report, repo_root)
    if found:
        raise ValueError('; '.join(found))

def mutate(report, fn):
    bad = json.loads(canonical(report))
    fn(bad)
    return bad

def self_test(repo):
    repo, report, results = Path(repo), build(repo), []
    cont = continuity(repo)
    results = [('deterministic build', [] if canonical(report) == canonical(build(repo)) else ['builds differ']),
               ('generated report validates', problems(report, repo)),
               ('audit set matches report.py loader', [] if audit_set(repo) == cont.load_pure_kernel_audit_set() else ['audit sets differ']),
               ('ledger ids match continuity report', [] if [g['id'] for g in report['proof_gap_ledger']] == [g['id'] for g in cont.PROOF_GAP_LEDGER] else ['ledger ids differ'])]
    mutants = {
        'composite stage percentage': lambda r: r['workloads'][0].update(overall_coverage=0.87),
        'stage_pct_sum bypass probe': lambda r: r.update(stage_pct_sum=87),
        'unexpected top-level field': lambda r: r.update(extra_summary=1),
        'hot cone without evidence class': lambda r: r['workloads'][0]['hot_cones'][1].update(evidence_class=None),
        'stale source revision': lambda r: r.update(source_revision='0' * 40),
        'unknown workload identity': lambda r: r['workloads'][4].update(workload_id='WL-UNKNOWN'),
        'weight not summing to one': lambda r: r['workloads'][0]['hot_cones'][0].update(entries_per_run=7),
        'unregistered theorem citation': lambda r: r['workloads'][4]['hot_cones'][4].update(evidence_refs=['LeanNative.Proofs.Continuity.not_a_theorem']),
        'misattributed theorem citation': lambda r: r['workloads'][4]['hot_cones'][4].update(evidence_refs=['LeanNative.Proofs.Continuity.rotl32Chacha_kernel_expr_correct']),
        'tampered executable gate_passed': lambda r: r['workloads'][4]['executable_record'].update(gate_passed=True),
        'duplicate hot cone declaration': lambda r: r['workloads'][0]['hot_cones'][3].update(declaration='hotCone'),
        'unknown TCB class': lambda r: r['workloads'][0]['hot_cones'][0].update(evidence_refs=['moon']),
        'unknown open obligation': lambda r: r['workloads'][4]['hot_cones'][1].update(evidence_refs=['gap-moon']),
        'uuid leak': lambda r: r['workloads'][0].update(weight_basis='123e4567-e89b-12d3-a456-426614174000'),
        'private path leak': lambda r: r['workloads'][0].update(weight_basis='/home/example/private'),
        'tampered ledger level': lambda r: r['proof_gap_ledger'][0].update(current_level='L9'),
        'nested dict in weight_semantics': lambda r: r.update(weight_semantics={'stage_sum': 87}),
        'nested dict in cone scope': lambda r: r['workloads'][0]['hot_cones'][1].update(scope={'stage_sum': 87}),
        'nested dict in discharged_premises': lambda r: r['workloads'][4]['hot_cones'][4].update(discharged_premises=[{'stage_sum': 87}]),
        'tampered residual_open_obligations': lambda r: r['workloads'][4]['hot_cones'][7].update(residual_open_obligations=[]),
        'bool entries_per_run': lambda r: r['workloads'][0]['hot_cones'][0].update(entries_per_run=True),
        'int gate_passed': lambda r: r['workloads'][4]['executable_record'].update(gate_passed=0),
    }
    results += [(f'rejects {name}', [] if problems(mutate(report, fn), repo) else ['mutant was accepted']) for name, fn in mutants.items()]
    live_a = build(repo)
    live_a['evidence_classes']['extra_metric'] = 87
    results.append(('rejects in-place evidence_classes mutation', [] if problems(live_a, repo) else ['in-place mutation poisoned CLASS_RULES']))
    live_b = build(repo)
    live_b['workloads'][4]['hot_cones'][4]['evidence_refs'].pop()
    results.append(('rejects in-place evidence_refs pop', [] if problems(live_b, repo) else ['in-place mutation poisoned WORKLOADS']))
    for name, found in results:
        print(f"{'ok  ' if not found else 'FAIL'} {name}{'' if not found else ': ' + '; '.join(found[:3])}")
    return all(not found for _, found in results)

def report_for_checkout(repo):
    """Only unavailable historical evidence permits an unweighted report."""
    report = build(repo)
    errors = problems(report, repo)
    if not errors:
        return report
    if not all(e.endswith(': executable evidence revision unavailable') for e in errors):
        raise ValueError('; '.join(errors))
    return {'schema': SCHEMA + '.unweighted', 'task_id': TASK_ID,
            'source_revision': report['source_revision'], 'unavailable_evidence': errors,
            'proof_gap_ledger': report['proof_gap_ledger'],
            'workloads': [{k: w[k] for k in ('workload_id', 'whole_module_closure')}
                          for w in report['workloads']]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true', help='run determinism, cross-check and rejection probes')
    parser.add_argument('--repo', default=str(Path(__file__).resolve().parents[2]))
    args = parser.parse_args()
    if args.self_test:
        raise SystemExit(0 if self_test(args.repo) else 1)
    print(canonical(report_for_checkout(args.repo)))

if __name__ == '__main__':
    main()
