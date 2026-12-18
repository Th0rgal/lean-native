"""Unit tests for the execution-weighted hot-cone coverage report (TASK-G5-008)."""
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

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
        self.assert_rejected(lambda r: r['workloads'][0].update(weight_basis='/var/lib/sandboxed-node/x'))

if __name__ == '__main__':
    unittest.main()
