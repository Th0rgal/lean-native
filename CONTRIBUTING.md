# Contributing to `lean-native`

Every change to `lean-native` must preserve the kernel-verified boundary: **zero `sorryAx`**, **zero `native_decide` (`0 ofReduceBool`)**, **zero `Lean.trustCompiler`**, **zero replacement `twins`**, and **exact line-locked [`TRUSTED.md`](TRUSTED.md) accounting**.

## Start here

| What you need | Where to go |
| --- | --- |
| Available work | Check [contribution targets](ROADMAP.md), [`docs/AGENT_CONTRIBUTING.md`](docs/AGENT_CONTRIBUTING.md), and [unassigned help-wanted issues](https://github.com/lfglabs-dev/lean-native/issues?q=is%3Aissue+is%3Aopen+no%3Aassignee+label%3A%22help+wanted%22). Each issue or task names the contract, allowed paths, and one way to verify the result. |
| Claimed work | Check [open PRs, including drafts](https://github.com/lfglabs-dev/lean-native/pulls) and the owner or claim comment on the issue. Claim a target by opening a draft PR or commenting on its issue. |
| Needs a maintainer decision | Use the [question queue](https://github.com/lfglabs-dev/lean-native/issues?q=is%3Aissue+is%3Aopen+label%3Aquestion). Link the PR, state the decision needed, and identify who can make it. |
| Program architecture & governance | Read [`docs/ROADMAP_V4.md`](docs/ROADMAP_V4.md), [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md), [`docs/VERIFICATION.md`](docs/VERIFICATION.md), [`docs/BENCHMARKING.md`](docs/BENCHMARKING.md), [`docs/OPTIMIZATION_RESEARCH.md`](docs/OPTIMIZATION_RESEARCH.md), and [`docs/GOVERNANCE.md`](docs/GOVERNANCE.md). |

GitHub applies PR triage labels automatically. For a fixture or measurement, give the reviewer the input, command and observed result. Changes to proof assumptions, acceptance criteria or trusted code follow the protected review lane below. Cite the commit reviewed; identify agent-assisted reviews when posting with a maintainer account.

The PR owner follows the change through its consumer check. When a job or reviewer is pending, link it on the PR with one owner and the next action. Reuse that handoff if an agent stops or a provider cools down.

For a Metal lowering, report the model/proof checks and Apple GPU execution separately. On a Metal-capable Mac, compile the shader emitted at the PR commit, dispatch a partial final workgroup and compare the results with the CPU reference, including unchanged tail sentinels. Record the device, toolchain and command. If hardware is unavailable, link the outstanding run and name its owner.

## Proof & Contract Hygiene

1. **Plain idiomatic Lean 4**: Write contracts directly as ordinary `def`, `structure`, `inductive`, and `theorem` declarations over domain types (`autoImplicit := false`, zero external specification-wrapper dependencies).
2. **Total definitions by default**: Use structural recursion or explicit fuel parameters (`0 partial` in Core and Semantics). Any file using `bv_decide`, `unsafe`, or C FFI must be justified and line-locked in [`TRUSTED.md`](TRUSTED.md) (`./.lake/build/bin/lean-native lint --fix`).
3. **No `twins`**: When replacing a type, pass, or emitter, delete its predecessor in the same change. Never leave `foo` beside `fooNew`/`fooWith`/`fooTyped` or comments stating replaced code is kept.
4. **Two-sided verification**: Pair every new lowering rule, optimization pass, or guard theorem with both a reachable non-vacuous positive witness and a concrete mutant refutation theorem (`¬ RefinesOn ...`), and register theorems in [`LeanNative/Proofs/AxiomAudit.lean`](LeanNative/Proofs/AxiomAudit.lean).
5. **Human Spec Cards**: Update [`SPEC_CARDS/`](SPEC_CARDS/README.md) whenever a top-level contract, pass, or TCB boundary changes.

## Local Verification Checklist Before Opening a PR

```bash
# 1. Memory-bounded modular builds
LEAN_NUM_THREADS=2 lake build
LEAN_NUM_THREADS=2 lake build LeanNativeProofs LeanNativeTests
LEAN_NUM_THREADS=2 lake build LeanNativeMetal LeanNativeCUDA LeanNativeTPU LeanNativeEmbedded

# 2. Linter, self-tests, and FastCheck
./.lake/build/bin/lean-native lint
./.lake/build/bin/lean-native self-test
./.lake/build/bin/lean-native fast-check

# 3. Runtime ABI, formal bridge sync, and anti-vacuity spec audit
python3 scripts/check_runtime_abi_sync.py --self-test
python3 scripts/check_runtime_abi_sync.py
python3 scripts/check_lean_mlir_bridge_sync.py --self-test
python3 scripts/check_lean_mlir_bridge_sync.py
python3 scripts/check_lnsym_bridge_sync.py --self-test
python3 scripts/check_lnsym_bridge_sync.py
python3 scripts/check_sail_riscv_bridge_sync.py --self-test
python3 scripts/check_sail_riscv_bridge_sync.py
turbo-lean audit-spec --config turbo-lean.toml --no-daemon --no-telemetry LeanNative
```

## PR Lanes, Warm Cache & Controlled Spec Evolution

### Local verification with a warm cache

Restore available build artifacts before running the verifier:

```bash
turbo-lean cache pull
turbo-lean pr-verify
```

### Three Automatic PR Lanes

`.github/workflows/triage.yml` and `turbo-lean pr-verify` classify every pull request deterministically against base-pinned `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml):

| PR Lane | What It Touches | Verification & Merge Path |
| :--- | :--- | :--- |
| **`tier:docs-only`** | Markdown & prose (`*.md`, `docs/**`, `ROADMAP.md`) outside `TRUSTED.md` / `AXIOMS.md` | `<10s` docs fast-pass → fast-track squash merge |
| **`tier:mechanical-only`** | Proofs, optimizations, tests, or non-TCB code (`0` protected paths, `0` spec statement edits, within anti-slop bounds) | Full mechanical verification (`0 sorryAx`, standard axioms only, no `maxHeartbeats` bumps) → **auto-merge** (trusted) or **`ready:fast-track`** 1-click merge (forks) |
| **`tier:spec-or-tcb-delta`** | Any path in `protected_paths` (`Spec*`, `Kernel.lean`, `TRUSTED.md`, C shims, build/CI config) or any edited theorem statement | Full audit + **30-Second Human Spec Brief** + `@Th0rgal` / `CODEOWNERS` review (never auto-merged) |

### Contribution Rules

1. **One idea per PR**: Keep diffs small, focused, and easy to verify (prefer net line deletions and reuse existing lemmas). Check [`ROADMAP.md`](ROADMAP.md) first to avoid overlapping active tracks.
2. **Sanctuary of specifications**: Do **not** modify executable specifications, theorem statements, or `protected_paths` inside a proof-golf, bugfix-test, or performance PR.
3. **Strict axiom & anti-slop hygiene**: Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) unless explicitly documented in the repository TCB. No `sorry`, `admit`, unapproved `native_decide`, linter suppressions, or `set_option maxHeartbeats` / `maxRecDepth` escalations. PRs exceeding `+400` net LOC or `12` non-doc files are flagged `warn:anti-slop` for manual review.
4. **AI-assisted & autonomous PRs**: Welcome on the exact same mechanical bar — run `turbo-lean cache pull && turbo-lean pr-verify` locally, keep diffs tight, and never submit unverified proof dumps.

### Controlled Specification & TCB Changes (`tier:spec-or-tcb-delta`)

When a PR legitimately needs to edit a specification or protected TCB file, state one of three reasons in the PR body and include a **30-Second Spec Brief**:

- `spec:bug-gap` — closes a real bug or missing invariant gap in prior specifications.
- `spec:simplify` — simplifies or clarifies specifications without weakening guarantees.
- `spec:relax-constraint` — relaxes an overly rigid constraint that blocked proof while preserving all bug-catching properties (existing mutant/negative tests stay green).

```markdown
### Spec Brief
- **Reason**: `spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`
- **Property & concrete harm prevented**: <1 plain-English sentence>
- **Assumptions & out-of-scope**: <plain-English boundary>
- **Positive witness**: <reachable domain trace or test>
```
