# Independent Review & Three-Model Governance Policy

`lean-native` enforces a strict separation between **mathematical trust** (checked mechanically by the Lean 4.36.0 kernel and CI gates) and **engineering governance** (independent multi-model / maintainer review of specification adequacy, non-vacuity, TCB changes, and maintainability).

---

## 1. Governance Is Not a Mathematical Proof

1. **No vote overrides the kernel or CI**: Even unanimous reviewer approval cannot substitute for a kernel-checked theorem (`#verify_lean_native_axioms`), a passing `lean-native lint` / `turbo-lean audit-spec` run, green GitHub Actions gates, or missing `N >= 11` benchmark evidence.
2. **Why independent review is still essential**: The Lean kernel verifies that a theorem's proof inhabits its stated type — it cannot by itself guarantee that a specification matches human intent, that an evaluator is not disconnected from a lowered artifact, that a benchmark harness measures the real code path, or that a TCB assumption in `TRUSTED.md` is honest.

---

## 2. Three-Model Governance Process

For consequential changes — including `tier:spec-or-tcb-delta` PRs, new target backends, shared schema/roadmap changes, and production optimization promotions — integration requires:

1. **Strict Author / Reviewer Separation**:
   No agent or contributor reviews its own diff. Every reviewer operates strictly read-only against the **exact head commit SHA**, reading the full diff, referenced specifications, and raw verification/benchmark artifacts rather than the author's prose summary.
2. **Three Distinct Model Families / Providers**:
   Consequential reviews convene **three independent reviewers drawn from distinct model families/providers** (for example: OpenAI GPT-6.3, Anthropic Claude 5.5, and open-weight DeepSeek / Qwen / GLM families) alongside human maintainer oversight (`@Th0rgal` / `CODEOWNERS`).
3. **Transparent Degraded-Quorum Rule**:
   Quorum requirements are never silently downgraded. If provider outages or quota exhaustion leave fewer than three distinct families reachable, unrelated work continues while the affected consequential change either waits or records an explicit `quorum: degraded (<reason>, requested vs. effective)` audit note alongside full mechanical verification.
4. **Re-Review on Material Edits**:
   Substantive objections (`VERDICT: REQUEST_CHANGES` citing `file:line`, trigger, and consequence) must be resolved in code before merge, and any material post-review diff requires re-verification at the new exact head SHA.

---

## 3. Mandatory Nine-Point Review Checklist

Every independent governance review must audit:

1. **Semantic correctness**: Does the formal definition match the real language/ISA/ABI behavior?
2. **Non-vacuity**: Are premises jointly satisfiable on a concrete reachable witness, with a concrete mutant refuted?
3. **Trust-boundary changes**: Any new `TRUSTED.md` line, external bridge assumption, or `protected_paths` edit?
4. **Implementation-to-proof correspondence**: Does the theorem prove the *actual* production/lowered function rather than a shadow copy?
5. **Scope & maintainability**: Is the diff minimal (`<= +400` net LOC where mechanical), twin-free, and layered cleanly?
6. **Regression risks**: Could compile time, kernel reduction time, memory usage, or fallback behavior regress?
7. **Performance methodology** *(when applicable)*: `N >= 11` interleaved A/A + A/B trials, `ab_gain_permille >= 2 * aa_spread_permille`, `error_count = 0`, matching digests, separate compile/runtime/memory/size reporting?
8. **Reproducibility**: Are exact commands, pinned revisions, and offline-safe CI scripts provided?
9. **Architectural compatibility**: Conforms to `LNIR0.Code`'s 13-constructor boundary and `registry/schemas/` contracts?

---

## 4. Merge & Promotion Lanes

| PR Class | Required Mechanical Gates | Governance & Auto-Merge Policy | Outcome |
| :--- | :--- | :--- | :--- |
| **`tier:docs-only`** | `Classify & Docs Fast-Pass`, link/schema consistency | Fast-track auto-merge enabled by `triage.yml` on minor prose; hold consequential roadmap/governance PRs as `--draft` until multi-family review completes | Merged to `main` |
| **`tier:mechanical-only`** (proof-golf / non-signature edits) | `Tier-0 Blocking`, `audit-spec`, `lean-native lint` (`0` protected paths, `0` signature deltas) | Fast-track eligible in `triage.yml`; hold major vertical-slice PRs as `--draft` until `>= 2`–`3` independent model families approve | Squash-merged with `--match-head-commit` |
| **`tier:spec-or-tcb-delta`** (protected paths or Lean signature deltas) | `Tier-0 Blocking`, `audit-spec`, `Roadmap Conformance`, bridge syncs, `report.py --require-l3` | **3-model governance quorum** + `### Spec Brief` (never auto-merged by `triage.yml`) | Squash-merged with `--match-head-commit` |
| **Production Optimization Promotion** | All semantic gates above **plus** `benchmarkGate` (`N >= 11`, `>= 2x A/A`, `error_count = 0`) | **3-model governance quorum** auditing both proof & ROI | Enabled in production (or retained in `registry/candidates/` as research result if low ROI) |
