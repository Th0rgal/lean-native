"""Unit tests for the execution-weighted hot-cone coverage report (TASK-G5-008)."""
from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

import hot_cone_coverage as hcc  # noqa: E402

REPO = Path(__file__).resolve().parents[2]

class HotConeCoverageTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = hcc.build(REPO)

    def assert_rejected(self, mutate):
        with self.assertRaises(ValueError):
            hcc.validate_report(hcc.mutate(self.report, mutate), REPO)

    def test_gate_replays_raw_samples(self):
        record = json.loads((REPO / hcc.HOTPOLY).read_text())
        self.assertTrue(hcc.gate_ok(record))
        for mutate in (lambda r: r['raw_samples']['ab_pairs_ns'].pop(),
                       lambda r: r['raw_samples']['aa_pairs_ns'][0].__setitem__(0, True),
                       lambda r: r.update(ab_gain_permille=0),
                       lambda r: r['raw_samples'].update(ab_pairs_ns=[[100, 100]] * 11),
                       lambda r: r['gate'].update(passed=False)):
            self.assertFalse(hcc.gate_ok(hcc.mutate(record, mutate)))

    def test_rejects_stale_narratives_even_for_valid_new_timings(self):
        for path in (hcc.SIP, hcc.HOTPOLY):
            rec = json.loads((REPO / path).read_bytes())
            self.assertTrue(hcc.timing_consistent(rec))
            rec['raw_samples']['ab_pairs_ns'] = [[1000, 900]] * 11
            rec.update(ab_ref_median_ns=1000, ab_opt_median_ns=900, ab_gain_permille=100, gate_passed=True)
            rec['gate'].update(passed=True, beats_control_2x=True, reason='ok')
            self.assertTrue(hcc.gate_ok(rec))
            original = Path.read_bytes
            with patch.object(Path, 'read_bytes', lambda p: json.dumps(rec).encode() if p == REPO / path else original(p)):
                with self.assertRaisesRegex(ValueError, 'evidence changed since scope review'):
                    hcc.report_for_checkout(REPO)
        failed = json.loads((REPO / hcc.SIP).read_bytes())
        failed['raw_samples']['aa_pairs_ns'] = []
        self.assertFalse(hcc.timing_consistent(failed))

    def test_pairs_and_closure(self):
        stock = json.loads((REPO / hcc.XXH).read_text())
        self.assertTrue(hcc.valid_pair(stock, hcc.XXH))
        self.assertIsNone(hcc.closure(stock)['backend'])
        self.assertIsNone(hcc.closure(stock)['fully_proved_closure'])
        stock['ref']['variant'] = 'source'
        self.assertFalse(hcc.valid_pair(stock, hcc.XXH))
        hybrid = json.loads((REPO / hcc.HOTPOLY).read_text())
        hybrid['opt_backend_receipt']['proved_count'] += 1
        self.assertFalse(hcc.valid_pair(hybrid, hcc.HOTPOLY))

    def test_shallow_history_only_allows_unweighted_output(self):
        git = hcc.git
        def shallow(repo, *args):
            if args[0] == 'cat-file' or (args[0] == 'rev-parse' and ':' in args[1] and not args[1].startswith('HEAD:')):
                raise hcc.subprocess.CalledProcessError(128, args)
            return git(repo, *args)
        with patch.object(hcc, 'git', shallow):
            fallback = hcc.report_for_checkout(REPO)
            self.assertEqual(fallback['schema'], hcc.SCHEMA + '.unweighted')
            self.assertEqual(fallback['proof_gap_ledger'], self.report['proof_gap_ledger'])
            for row, full in zip(fallback['workloads'], self.report['workloads']):
                self.assertEqual(set(row), {'workload_id', 'whole_module_closure'})
                self.assertEqual(row['whole_module_closure'], full['whole_module_closure'])
            with self.assertRaises(ValueError):
                hcc.validate_report(self.report, REPO)
            with patch.object(hcc, 'gate_ok', return_value=False), self.assertRaises(ValueError):
                hcc.report_for_checkout(REPO)

    def test_dirty_inputs_in_shallow_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            hcc.subprocess.run(['git', 'clone', '-q', '--depth=1', '--no-local', '--single-branch',
                                str(REPO), tmp], check=True)
            checkout = Path(tmp)
            self.assertEqual(hcc.report_for_checkout(checkout)['schema'], hcc.SCHEMA + '.unweighted')
            for path in (hcc.SIP, hcc.HARNESS, 'registry/workloads/WL-NUM-HOTPOLY.json'):
                with self.subTest(path=path):
                    target = checkout / path
                    original = target.read_bytes()
                    target.write_bytes(original + b'\n')
                    with self.assertRaisesRegex(ValueError, 'coverage inputs differ'):
                        hcc.build(checkout)
                    with self.assertRaisesRegex(ValueError, 'coverage inputs differ'):
                        hcc.validate_report(self.report, checkout)
                    target.write_bytes(original)

    def test_build_is_deterministic(self):
        self.assertEqual(hcc.canonical(self.report), hcc.canonical(hcc.build(REPO)))
        self.assertEqual(self.report, json.loads(hcc.canonical(self.report)))

    def test_generated_report_validates(self):
        hcc.validate_report(self.report, REPO)

    def test_theorem_identities_are_registered_in_axiom_audit(self):
        audit = hcc.audit_set(REPO)
        cited = [ref for w in self.report['workloads'] for c in w['hot_cones']
                 if c['evidence_class'] == 'kernel_checked_theorem' for ref in c['evidence_refs']]
        self.assertTrue(cited)
        self.assertLessEqual(set(cited), audit)
        self.assertEqual(audit, hcc.continuity(REPO).load_pure_kernel_audit_set())

    def test_proof_gap_ledger_matches_continuity_report(self):
        cont = hcc.continuity(REPO)
        self.assertEqual(self.report['proof_gap_ledger'],
                         [hcc.ledger(gap) for gap in cont.report()['proof_gap_ledger']])

    def test_weights_are_normalized_per_workload(self):
        for w in self.report['workloads']:
            cones = w['hot_cones']
            self.assertEqual(sum(c['hot_path_weight_permille'] for c in cones), 1000)
            self.assertAlmostEqual(sum(c['hot_path_weight'] for c in cones), 1.0, places=9)
            self.assertEqual(sum(Fraction(c['hot_path_weight_rational']) for c in cones), 1)
            self.assertEqual(w['hot_cone_denominator'], sum(c['entries_per_run'] for c in cones))
            self.assertEqual(set(w['hot_cone_weights_by_class']), set(hcc.CLASSES))
            self.assertEqual(sum(w['hot_cone_weights_by_class'].values()), 1000)

    def test_every_hot_cone_has_one_evidence_class(self):
        for w in self.report['workloads']:
            self.assertTrue(w['hot_cones'])
            for cone in w['hot_cones']:
                self.assertIn(cone['evidence_class'], hcc.CLASSES)
                self.assertTrue(cone['evidence_refs'] and cone['scope'] and cone['declaration'])

    def test_rejects_composite_stage_percentage(self):
        self.assert_rejected(lambda r: r['workloads'][0].update(overall_coverage=0.87))
        self.assert_rejected(lambda r: r['workloads'][0].update(end_to_end_percent=87))
        self.assert_rejected(lambda r: r.update(stage_pct_sum=87))
        self.assert_rejected(lambda r: r['workloads'][1]['hot_cones'][0].update(extra_metric=1))

    def test_executable_cones_exclude_proof_helpers(self):
        cones = {c['declaration']: c for w in self.report['workloads'] for c in w['hot_cones']}
        indexer = cones['indexJsonObjectRef']['inner_declarations']
        self.assertIn('scanJsonQuoteWordStrided', indexer)
        self.assertFalse({'pack8', 'scanJsonQuoteBytewise'}.intersection(indexer))
        sdf = cones['sdfRoundedRect16Ref']
        self.assertNotIn('newtonBody', sdf['inner_declarations'])
        self.assertIn('all pixels', sdf['scope'])

    def test_csimp_credit_excludes_inner_helpers(self):
        rule = self.report['evidence_classes']['passed_executable_check']
        self.assertIn('Shared helpers receive no executable credit', rule)
        for i, helpers in [(2, {'ByteSlice.getByteD', 'verifyJsonlTape', 'indexJsonObjectWith'}),
                           (3, {'isqrt', 'outLenShipped'})]:
            w = self.report['workloads'][i]
            compared = w['hot_cones'][-1]
            self.assertTrue(helpers.issubset(compared['inner_declarations']))
            self.assertIn('unchecked by this comparison', compared['scope'])
            self.assertFalse(helpers.intersection(c['declaration'] for c in w['hot_cones']))
            self.assert_rejected(lambda r: r['workloads'][i]['hot_cones'][-1].update(
                scope='Every helper is covered by the workload comparison'))
            for name in helpers:
                self.assert_rejected(lambda r: r['workloads'][i]['hot_cones'][-1]['inner_declarations'].remove(name))

    def test_csimp_credit_requires_exact_source_equation(self):
        for i, entries in [(1, {'xxh64Slice', 'mixBlocksU', 'readWord64U'}),
                           (2, {'indexJsonObjectRef'}), (3, {'sdfRoundedRect16Ref'})]:
            w = self.report['workloads'][i]
            source = (REPO / w['workload_source']).read_text()
            compared = {c['declaration']: c['csimp_comparison'] for c in w['hot_cones']
                        if c['csimp_comparison'] is not None}
            self.assertEqual(set(compared), entries)
            for name, binding in compared.items():
                self.assertEqual(binding['credited_declaration'], name)
                self.assertTrue(hcc.has_csimp_equation(source, binding))
                changed = source.replace('@[csimp] theorem', 'theorem')
                self.assertFalse(hcc.has_csimp_equation(changed, binding))
            self.assert_rejected(lambda r: next(
                c for c in r['workloads'][i]['hot_cones'] if c['csimp_comparison']
            )['csimp_comparison'].update(credit='whole_implementation'))

    def test_shared_mixer_is_not_checked_by_csimp_comparison(self):
        xxh = self.report['workloads'][1]
        self.assertTrue(xxh['executable_record']['gate_passed'])
        mixer = next(c for c in xxh['hot_cones'] if c['declaration'] == 'mix64Word')
        self.assertEqual(mixer['entries_per_run'], 3121152 + 18432 + 10752 + 12288 + 12288 + 8192)
        self.assertEqual(mixer['evidence_class'], 'open_obligation')
        self.assertEqual(mixer['evidence_refs'], list(hcc.FRONT + hcc.CLANG))
        self.assert_rejected(lambda r: r['workloads'][1]['hot_cones'][-1].update(
            evidence_class='passed_executable_check', evidence_refs=[hcc.XXH],
            residual_open_obligations=list(hcc.FRONT + hcc.CLANG)))

    def test_shared_tail_is_distinct_from_replaced_blocks(self):
        cones = self.report['workloads'][1]['hot_cones']
        by_name = {c['declaration']: c for c in cones}
        for name in ('mixBlocksU', 'readWord64U'):
            self.assertEqual(by_name[name]['evidence_class'], 'passed_executable_check')
        for name in ('mixWords', 'readWord64LE'):
            with self.subTest(name=name):
                self.assertEqual(by_name[name]['evidence_class'], 'open_obligation')
                i = cones.index(by_name[name])
                self.assert_rejected(lambda r: r['workloads'][1]['hot_cones'][i].update(
                    evidence_class='passed_executable_check', evidence_refs=[hcc.XXH],
                    residual_open_obligations=list(hcc.FRONT + hcc.CLANG)))

    def test_pinned_execution_denominators(self):
        by_id = {w['workload_id']: w for w in self.report['workloads']}
        xxh_cones = {c['declaration']: c['entries_per_run'] for c in by_id['WL-HASH-XXH64']['hot_cones']}
        self.assertEqual(xxh_cones['readWord64LE'], 29184)
        self.assertEqual(by_id['WL-HASH-XXH64']['hot_cone_denominator'], 7144451)
        sdf_cones = {c['declaration']: c['entries_per_run'] for c in by_id['WL-UI-SDF']['hot_cones']}
        self.assertEqual(sdf_cones['sdfRoundedRect16Ref'], 976097)
        self.assertEqual(by_id['WL-UI-SDF']['hot_cone_denominator'], 976099)

    def test_rejects_misattributed_citation_and_contradictory_metadata(self):
        self.assert_rejected(lambda r: r['workloads'][4]['hot_cones'][4].update(
            evidence_refs=['LeanNative.Proofs.Continuity.rotl32Chacha_kernel_expr_correct']))
        self.assert_rejected(lambda r: r['workloads'][4]['executable_record'].update(gate_passed=True))
        self.assert_rejected(lambda r: r['workloads'][0]['hot_cones'][3].update(declaration='hotCone'))

    def test_rejects_nested_dicts_wrong_types_and_in_place_aliasing(self):
        self.assert_rejected(lambda r: r.update(weight_semantics={'stage_sum': 87}))
        self.assert_rejected(lambda r: r['workloads'][0]['hot_cones'][1].update(scope={'stage_sum': 87}))
        self.assert_rejected(lambda r: r['workloads'][4]['hot_cones'][4].update(discharged_premises=[{'stage_sum': 87}]))
        self.assert_rejected(lambda r: r['workloads'][4]['hot_cones'][7].update(residual_open_obligations=[]))
        self.assert_rejected(lambda r: r['workloads'][4]['hot_cones'][4].update(discharged_premises=['anything']))
        self.assert_rejected(lambda r: r['workloads'][2]['hot_cones'][3].update(inner_declarations=[]))
        self.assert_rejected(lambda r: r['workloads'][0].update(weight_basis='rewritten'))
        self.assert_rejected(lambda r: r['workloads'][0]['hot_cones'][0].update(entries_per_run=True))
        self.assert_rejected(lambda r: r['workloads'][4]['executable_record'].update(gate_passed=0))
        self.assert_rejected(lambda r: r['workloads'][0].update(workload_id=['bad']))
        self.assert_rejected(lambda r: r['workloads'][0]['hot_cones'][0].update(evidence_refs=123))
        live_a = hcc.build(REPO)
        live_a['evidence_classes']['extra_metric'] = 87
        with self.assertRaises(ValueError):
            hcc.validate_report(live_a, REPO)
        live_b = hcc.build(REPO)
        live_b['workloads'][4]['hot_cones'][4]['evidence_refs'].pop()
        with self.assertRaises(ValueError):
            hcc.validate_report(live_b, REPO)

    def test_rejects_hot_cone_without_evidence_class(self):
        self.assert_rejected(lambda r: r['workloads'][0]['hot_cones'][1].update(evidence_class=None))
        self.assert_rejected(lambda r: r['workloads'][0]['hot_cones'][1].update(evidence_class='unknown'))

    def test_rejects_stale_source_revision_or_workload_identity(self):
        self.assert_rejected(lambda r: r.update(source_revision='0' * 40))
        self.assert_rejected(lambda r: r['workloads'][4].update(workload_id='WL-UNKNOWN'))
        self.assert_rejected(lambda r: r['workloads'][0].update(workload_source='benchmarks/Other.lean'))

    def test_rejects_unregistered_citation_and_text_leaks(self):
        self.assert_rejected(lambda r: r['workloads'][4]['hot_cones'][4].update(
            evidence_refs=['LeanNative.Proofs.Continuity.not_a_theorem']))
        self.assert_rejected(lambda r: r['workloads'][0].update(weight_basis='123e4567-e89b-12d3-a456-426614174000'))
        self.assert_rejected(lambda r: r['workloads'][0].update(weight_basis='/home/example/private'))

if __name__ == '__main__':
    unittest.main()
