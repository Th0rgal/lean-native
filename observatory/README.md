# Proof & Verification Observatory

Deterministic, stdlib-only inventory of the lean-native verification evidence (G5 + G3 Target Capability Matrix, M1). It answers, per hardware target and per compiler stage, what is actually verified, what is only simulated, what is in flight, and what is unsupported - with explicit denominators and evidence links.

## Files

- `collect_observatory.py` - the collector (Python 3.11+, stdlib only).
- `evidence/verification_observatory.json` - machine-readable snapshot (schema `lean-native.verification_coverage.v1`).
- `REPORT.md` - human-readable tables rendered from the same snapshot.
- `README.md` - this file.

## Usage

```sh
python3 observatory/collect_observatory.py --self-test   # epistemic-honesty checks (fail closed)
python3 observatory/collect_observatory.py --write       # regenerate all three artifacts
python3 observatory/collect_observatory.py --check       # byte-compare committed artifacts
python3 observatory/collect_observatory.py               # compact summary
```

## Epistemic honesty rules (enforced by --self-test)

1. Stage percentages and theorem counts are independent and conditional. They must NEVER be added or averaged to estimate end-to-end verification. End-to-end claims come only from composed_workloads with explicit denominators, and only from the stage that actually discharges them.
2. Theorem/file/LOC counts are kernel-hygiene inventory under `axiom_audit` (`not_a_correctness_measure: true`), never the principal measure of correctness. Semantic coverage uses explicit denominators only: `declaration_census` (syntactic eligibility), `stage_contracts` (conditional theorems + unresolved premises, incl. whole-module closure), `composed_workloads` (end-to-end spans such as SipRound and inc64).
3. Every hardware target is scored across the 8 G3 distinctions with statuses from {verified, partial, simulator_only, in_flight_wave, unsupported, not_measured}; unsupported regions (Float/Float32, multithreaded `m_rc < 0`, diverging runs, general Expr -> LCNF, clang outside the ELF-TV cone, CUDA device execution) stay prominent.
4. Generated artifacts contain no private machine IDs and no credentials; the self-test scans for them.

## Evidence sources

- `verification/continuity/report.py` - reviewed continuity map, contracts, slice instances, gap ledger and TRUST_RATCHET (imported directly; single source of truth).
- `LeanNative/Proofs/AxiomAudit.lean` - pure-kernel theorem registry.
- `TRUSTED.md`, `docs/TRUSTED_BASE.md` - trusted base and mechanical gates.
- `docs/WAVE1_CENSUS_RECEIPT.json`, `SPEC_CARDS/*.md` - census and spec-card evidence.
- `scripts/check_*_sync.py` - bridge/ABI sync gates (auto-discovered).

## Determinism and revision pinning

Output is deterministic for a given working tree and HEAD (sorted JSON keys, no timestamps). `git_revision` pins the observed revision and `evidence_tree_sha256` pins the SHA-256 over all tracked paths and bytes outside `observatory/**` and `site/**`; `--check` accepts a snapshot whose recorded revision is an ancestor of HEAD (or a pre-squash commit after a GitHub squash-merge) only when no evidence path outside `observatory/**` and `site/**` changed (`evidence_tree_sha256` matches), so additive observatory/site commits and squash-merges keep the committed snapshot checkable while any evidence change forces regeneration.

## Scope

The collector writes only under `observatory/**` and reads repository evidence; it never runs the Lean toolchain or a compiler. Live observations (ELF receipts, ptxas, device smokes) are referenced through their reproduction commands, not re-executed.
