# ADR-0002: Repository-Integrated Versioned JSON Registry and Evidence Schemas

- **Status**: Accepted
- **Date**: 2026-12-17
- **Context**: Multiple workstreams — the benchmark laboratory (`G4`), proof observatory (`G5`), public dashboard (`G6`), contributor framework (`G7`), autonomous discovery (`G8`), and research registry (`G9`) — produce and consume structured data about optimizations, workloads, measurements, coverage, and tasks.

## Decision

1. **Single authoritative schema set in `registry/schemas/`**:
   Standardize six small versioned schemas (`lean-native.optimization.v1`, `lean-native.workload.v1`, `lean-native.benchmark_result.v1`, `lean-native.verification_coverage.v1`, `lean-native.research_task.v1`, `lean-native.candidate_record.v1`) validated offline with Python 3.11+ stdlib (`registry/validate_registry.py --self-test`).
2. **Zero external database or proprietary service**:
   All task specs, coverage snapshots, benchmark receipts, and dashboard assets live in versioned git files (`registry/`, `observatory/evidence/`, `benchmarks/lab/results/`, `site/`) traceable to exact 40-character git SHAs.
3. **Preserve root `ROADMAP.md` compatibility**:
   Keep `<!-- active-globs: ... -->` in root `ROADMAP.md` as the live PR collision board consumed by `.github/workflows/triage.yml`, while deriving tabular indexes and static dashboard views from the versioned JSON records.

## Consequences

- External human contributors and autonomous agents need only a git checkout and Python 3.11+ + Lean 4.36.0 — zero external credentials or services — to validate schemas, reproduce coverage, run benchmarks, and build the public dashboard.
