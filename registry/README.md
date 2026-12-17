# Shared Interfaces & Optimization Research Registry

Machine-readable record of the LeanNative optimization portfolio: what is landed, what was
measured, what was only hypothesized, what is unverified, and which independent research task
should be picked next. All records under `registry/**` are validated offline with Python 3.11+ stdlib (`registry/validate_registry.py`).

## Layout

| Path | Schema id | Contents |
| :--- | :--- | :--- |
| `registry/schemas/optimization.schema.json` | `lean-native.optimization.v1` | Optimization records (`OPT-*`) |
| `registry/schemas/workload.schema.json` | `lean-native.workload.v1` | Workload records (`WL-*`) |
| `registry/schemas/benchmark_result.schema.json` | `lean-native.benchmark_result.v1` | Measured A/B receipts (`BENCH-*`) |
| `registry/schemas/verification_coverage.schema.json` | `lean-native.verification_coverage.v1` | Continuity/coverage records (`COV-*`) |
| `registry/schemas/research_task.schema.json` | `lean-native.research_task.v1` | Independent tasks (`TASK-*`) |
| `registry/schemas/candidate_record.schema.json` | `lean-native.candidate_record.v1` | Candidates and decisions (`CAND-*`) |
| `registry/optimizations/` | | 7 optimization records |
| `registry/workloads/` | | 6 workload records |
| `registry/benchmark_results/` | | 3 measured benchmark receipts (XXH64, JsonTape, SDF) |
| `registry/coverage/` | | 1 coverage record for the Linux x86-64 continuity slice |
| `registry/tasks/` | | 8 research tasks |
| `registry/candidates/` | | 4 candidate records (XXH64/JsonTape/SDF promoted, HotPoly default-pipeline rejected/retained) |
| `registry/INDEX.md` | | Generated summary; do not edit by hand |
| `registry/validate_registry.py` | | Zero-dependency stdlib validator |

## Rules the validator enforces

- Schema-shape checks over the constrained JSON-Schema subset actually used by the schemas
  (types, enums, patterns, ranges, required fields, `additionalProperties: false`).
- Cross references & reciprocal ownership: every `OPT-*`, `WL-*`, `CAND-*`, `BENCH-*`, and `TASK-*`
  id used anywhere must resolve; every record id is unique; every `BENCH-*` receipt cited by a
  candidate must point back to that exact `candidate` and `workload`; every landed optimization's
  `theorem_file`, `theorem_line`, and declaring Lean `namespace` must exist; and active pinned
  workload sources are verified at `pinned_revision` when present in git history.
- `owner_paths`, task `allowed_paths`/`prohibited_paths`, pairwise open-task `allowed_paths`, and
  active reservation globs (`ACTIVE_RESERVED_GLOBS`) must be non-empty and must not overlap
  (recursive-glob-aware, including middle `**` patterns).
- Task `priority_model`: `priority_score` must equal
  `confidence_0_1 * (measured + frequency + tractability + simplicity + maintenance) / 5`.
- Hypotheses and measurements are structurally separate (`expected_impact_hypothesis` /
  `hypothesis_expected_impact` versus `measured_results`); neither may carry keys of the other.
  Promoted candidates must have `measured: true` with at least one passing `BENCH-*` receipt;
  unmeasured `rejected_retained` records must use administrative decision `"retain"` (never `"reject"`).
- Benchmark arithmetic & semantic evidence reconstruction: `aa_spread_permille`,
  `ab_gain_permille`, `speedup_x1000`, all five sub-gate booleans, and `gate.passed` are
  independently recomputed from `protocol`, `metrics`, and `correctness` (`runs/aa_pairs/ab_pairs >= 11`,
  `error_count == 0`, `work_units_matched == true`, `digests_matched == true`).
- Coverage records must give every hardware target all of the G3 capability fields, and gap ids
  are unique.
- `--self-test` runs valid examples for all six schemas and targeted mutation rejections
  (missing required fields, bad enums, mixed hypothesis/measurement fields, overlapping paths,
  invalid priority scores, inconsistent benchmark gates, missing capability fields).
- `--check-index` fails when `INDEX.md` is stale.

## Commands

```sh
python3 registry/validate_registry.py --self-test
python3 registry/validate_registry.py --write-index
python3 registry/validate_registry.py --check-index
```

## Evidence policy

- A record is only `measured: true` when a committed receipt exists. The three Wave 3 dogfood
  receipts come from `benchmarks/Wave3Dogfood/receipts.json` at base commit
  `95f5ca9608d0d9904e58d7c761e6820519228bcc` (Intel i7-7700, Lean 4.36.0, clang 23.1.1, Linux
  6.8.0-147); they were **not re-run** while authoring this registry.
- Default LNIR0 pass records (`OPT-PASS-*`) and the landing/guard records carry proofs but no
  isolated timing measurement; that gap is stated in each record and in the linked tasks.
- Coverage numbers (`axiom_audit_pure_theorem_count: 1974`, `source_inventory_sha256`, the
  continuity v3 contract hashes, `planned_only: true`) were produced by
  `python3 -B verification/continuity/report.py --require-l3` at this branch head. The L4
  observed-ELF receipt is not claimed.
- Hardware targets currently have no full slice beyond `x86_64-linux`; GPU/MCU entries are
  partial and say so. No private machine identifiers or credentials appear in any record.

## Adding a record

1. Add `registry/<collection>/<ID>.json` matching the schema; use only ids already present or
   add the referenced record in the same change.
2. Keep every `allowed` path disjoint from every `prohibited` path.
3. Never put a measured speedup in a hypothesis field or a hypothesis claim in
   `measured_results`; link a `BENCH-*` receipt instead.
4. Run `--write-index`, then `--self-test` and `--check-index`.
