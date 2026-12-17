# Autonomous Agent & External Contributor Playbook (`G7`)

`lean-native` is structured so an external developer or an autonomous AI agent can deliver a verified improvement **without modifying the whole compiler or holding any private orchestration context**.

---

## 1. Selecting an Independently Actionable Task

1. Check [`ROADMAP.md`](../ROADMAP.md) Section 1 (*Active Core & Target Tracks*) to see which path globs are currently reserved.
2. Pick **one** unclaimed target from [`ROADMAP.md`](../ROADMAP.md) Section 2 (*Disjoint Open Targets*) or `registry/tasks/TASK-*.json`.
3. Read the target's linked Human Spec Card in [`SPEC_CARDS/`](../SPEC_CARDS/README.md) and its machine-readable contract in `registry/tasks/`.

Every published task specifies:
- **Frozen semantic contract** and **supported input domain**
- **Reference implementation** and **verification mechanism**
- **Allowed modification paths** and **prohibited paths**
- **Positive witness** and **negative mutant refutation** requirements
- **Exact reproduction and acceptance commands**

---

## 2. Hard Invariants (Enforced Mechanically by CI)

| Rule | Mechanical Gate | What Fails CI |
| :--- | :--- | :--- |
| **Pure Lean 4.36.0 kernel** | `./.lake/build/bin/lean-native lint` + `AxiomAudit.lean` | Any `sorry`, `admit`, `sorryAx`, `native_decide`, `ofReduceBool`, `trustCompiler`, `bv_decide`, or custom `axiom`. |
| **No replacement `twins`** | `LeanNative/Lint/Twins.lean` | Leaving `foo` beside `fooNew`/`fooV2`/`fooFast` or comments saying old code is `"deprecated"` / `"legacy"` / `"kept for"`. Replace in place or prove `@f = @fOpt` when intentional `@[csimp]` requires a pair. |
| **Proof directory hygiene** | `turbo-lean.toml` (`[audit_spec]`) | Defining a new `inductive` inside `LeanNative/Proofs/**` (put data/checkers in `LeanNative/Transform/**`, `Analysis/**`, or `Certs/**`), or introducing tautological/unused-param specs. |
| **Anti-slop diff budget** | `.github/workflows/triage.yml` | Track A (`tier:mechanical-only`) PRs exceeding `+400` net non-doc LOC or `12` non-doc files, or touching `protected_paths`. |
| **Two-sided verification** | Spec Card + `LeanNativeTests` | Adding a pass, checker, or lowering rule without both a reachable positive witness and a concrete mutant refutation theorem. |
| **Safe total fallback** | `CertifiedGate` / total `def` | Partial functions (`partial def`) in Core/Semantics or an optimization without a fail-closed fallback on unsupported inputs. |

---

## 3. Step-by-Step Autonomous Execution Loop

```bash
# 1. Start from a clean worktree on latest main
git fetch origin main
git checkout -b feat/<target-id>-<short-slug> origin/main

# 2. Warm the build cache when turbo-lean is installed
turbo-lean cache pull || true

# 3. Implement ONLY within the task's allowed_paths
#    (Never edit protected_paths in a Track A mechanical PR!)

# 4. Build with memory-bounded parallelism
LEAN_NUM_THREADS=2 lake build LeanNative lean-native LeanNativeProofs LeanNativeTests

# 5. Run TCB linter, compiler self-test, FastCheck, and anti-vacuity audit
./.lake/build/bin/lean-native lint
./.lake/build/bin/lean-native self-test
./.lake/build/bin/lean-native fast-check
turbo-lean audit-spec --config turbo-lean.toml --no-daemon --no-telemetry LeanNative

# 6. If the task is an optimization, run N >= 11 interleaved A/A + A/B benchmarks
python3 benchmarks/lab/run_bench.py --self-test
```

---

## 4. Required PR / Handoff Evidence Block

Every PR or portable `git bundle` handoff must include a concise, verifiable receipt (textual claims without command outputs and exact SHAs are rejected):

```markdown
## Task & Contract
- **Target ID**: `LN-...` (`TASK-...`)
- **Base -> Head SHA**: `<base-sha>` -> `<head-sha>`
- **Allowed paths touched**: `<explicit file list>`

## Semantic & Non-Vacuity Evidence
- **Main theorem(s)**: `<fully qualified Lean declaration names>`
- **Positive witness**: `<declaration + concrete input/output>`
- **Negative mutant refutation**: `<declaration proving ¬ RefinesOn / disagreement>`
- **Axiom & lint check**: `lean-native lint` (0 findings), `audit-spec` (0 vacuous / 0 trivial)

## Performance Evidence (for optimization tasks)
- **Workload & command**: `python3 benchmarks/lab/run_bench.py ...`
- **A/A noise spread (‰) vs. A/B gain (‰)**: `<aa_spread_permille>` vs. `<ab_gain_permille>` (`N = 11`)
- **Compile time / runtime / peak RSS / code size delta**: `<numbers>`
- **Result artifact**: `benchmarks/lab/results/<run>.json`
```

If a task hits a genuine specification defect or an impossible premise (`FALSE_GOAL`), **stop and report the counterexample** rather than weakening the specification or adding dummy hypotheses.
