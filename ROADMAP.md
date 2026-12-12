<!-- active-globs: LeanNative/IR/**, LeanNative/Backend/** -->
# `lean-native` Roadmap & Non-Overlapping Contribution Targets

_Layer 1 — Formally Verified Optimizing Compiler_

> Architectural & wave specifications: [`docs/ROADMAP_V3.md`](docs/ROADMAP_V3.md).

This root `ROADMAP.md` is the **live dispatch & collision-avoidance board** read automatically by [`.github/workflows/triage.yml`](.github/workflows/triage.yml). It separates **what is actively in flight** (so contributors do not collide with ongoing core waves) from **disjoint, self-contained targets that are ready to grab right now** (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Active Core Tracks (`warn:active-overlap` — Avoid Overlapping Here)

PRs touching the `active-globs` declared at the top of this file are automatically labeled `warn:active-overlap` by `.github/workflows/triage.yml` and held from fast-track auto-merge.

v3 Steps 0/0b and Waves 1, 1b, 2 and 3 are on `main` (Wave 3 closed by [#50](https://github.com/Th0rgal/lean-native/pull/50), [#53](https://github.com/Th0rgal/lean-native/pull/53) and [#54](https://github.com/Th0rgal/lean-native/pull/54); [#51](https://github.com/Th0rgal/lean-native/pull/51) inlines `lean_native_rt` as runtime bitcode). Wave 4 is still the opt-in horizon and is not an active track. The globs stay, because `LeanNative/IR/**` and `LeanNative/Backend/**` remain the core lowering surface; there is no in-flight wave inside them. See [`docs/ROADMAP_V3.md`](docs/ROADMAP_V3.md).

| Active Track | Active Path Globs | Current Scope |
| :--- | :--- | :--- |
| Ingest semantics | `LeanNative/Semantics/LCNF*`, `LeanNative/Proofs/Ingest/**` | [#228](https://github.com/Th0rgal/lean-native/pull/228) is a draft. Coordinate changes to the source model there. |
| Scalar instruction subset | `LeanNative/Proofs/Lowering/Scalar*.lean` | [#147](https://github.com/Th0rgal/lean-native/pull/147) concerns instruction membership, not execution equivalence. |

### Verification milestones and acceptance evidence

Baseline: `a6a012a`. Check current heads before claiming work. The rows below describe dependencies, not additional CI path rules.

1. **Agree on observations.** [The ingest validator](LeanNative/Proofs/Ingest/IngestCert.lean) proves uniqueness of a validated translation. Review the proposed source semantics separately against Lean's impure IR, including world erasure, reset/reuse timing, external effects and failure. A proof starting with a successful evaluation does not establish divergence preservation or behavior on failing runs.
2. **Connect the production boundaries.** At #228 `9e00ad2e`, `ingest_sound_final` derives `OmniEval` from `LCNFEval`. Feed that derivation to [`pipeline_lower_sim`](LeanNative/Proofs/Lowering/PipeLower.lean) for the **same** declaration, module environment and postcondition. Show how ingestion establishes lookup, argument binding and call admission. Preserve the oracle hypotheses, observable postcondition, argument normalization and fuel bound. Require a real source witness, a rejected mutant and kernel axiom audit before counting a composed result.
3. **Check the executed artifact.** Bind the simulated function to the emitted module and exact IR text. [Printer/parser roundtrip](LeanNative/Backend/LLVMLower.lean) checks internal representation. Track LLVM undefined behavior, ABI/runtime agreement and external toolchain fidelity separately. `lfModule` permits guards emitting `condBr`; [the instruction subset](LeanNative/Proofs/Lowering/LLVMSubset.lean) rejects that terminator. Neither subset membership nor a passing fragment test replaces execution evidence.
4. **Measure coverage.** Pin the source revision, workload, declaration identities and denominator. For ingest, optimization, lowering and composition, distinguish a passed executable check, a kernel-checked theorem with discharged premises, an external assumption and an open obligation. Report whole-module closure and hot-path weights separately. Never add stage percentages to estimate composition.
5. **Open independent optimization tasks.** Start with a rewrite checked by [`landDagModule_refinesOn`](LeanNative/Proofs/Passes/DagLandProofs.lean), a replacement proved against a reference, and a strategy composed from proven passes. Keep search outside production. Each task needs a frozen contract, pinned inputs, allowed paths, rejection tests, fallback, reproduction command and independent consumer check. Promote only the validated implementation measured on the workload. Record compile time, generated runtime and memory separately; require matching outputs, zero errors and at least 11 interleaved trials with gain at least twice measured A/A noise.

---

## 2. Disjoint Open Targets (Ready for Contributors & Agents)

Each target below owns a **non-overlapping file footprint** outside `active-globs`. Keep PRs single-target, under `+400` net non-doc LOC (`<= 12` files), and note that `[audit_spec.path_rules."LeanNative/Proofs/**"]` in [`turbo-lean.toml`](turbo-lean.toml) forbids new `inductive` types inside `LeanNative/Proofs/**` (place executable checker definitions in `LeanNative/Transform/**`, `LeanNative/Analysis/**`, or `LeanNative/Certs/**`, and their soundness theorems in `LeanNative/Proofs/**`).

### Track A — Zero-TCB Checkers, Wide-SIMD Certificates & Proof Scaling (`tier:mechanical-only`)

These targets sit outside `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml), so clean PRs get instant mechanical verification and fast-track review/merge:

| Target ID | Disjoint Footprint (Outside Protected Paths) | Deliverable & Win Metric |
| :--- | :--- | :--- |
| *(none open)* | — | `LN-A5` delivered (see below). Propose a new disjoint target in a PR to this file. |

### Track B — TCB & Boundary Hardening (`tier:spec-or-tcb-delta`, requires 30-second `## Spec Brief`)

These targets touch `[verify] protected_paths` intentionally to harden the compiler audit boundary and require a concise `## Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`):

| Target ID | Disjoint Footprint | Deliverable & Verification Gate |
| :--- | :--- | :--- |
| *(none open)* | — | `LN-B1` delivered (see below). Propose a new disjoint target in a PR to this file. |

---

### Delivered targets

[LN-A1 (#17)](https://github.com/Th0rgal/lean-native/pull/17), [LN-A2 (#21)](https://github.com/Th0rgal/lean-native/pull/21), [LN-A3 (#20)](https://github.com/Th0rgal/lean-native/pull/20), [LN-A4 (#16)](https://github.com/Th0rgal/lean-native/pull/16), [LN-B2 (#18)](https://github.com/Th0rgal/lean-native/pull/18), LN-A5 ([#43](https://github.com/Th0rgal/lean-native/pull/43) dogfood `@[csimp]` kernels, [#46](https://github.com/Th0rgal/lean-native/pull/46) differential vectors, [#50](https://github.com/Th0rgal/lean-native/pull/50) sub-cone landing), LN-B1 ([#47](https://github.com/Th0rgal/lean-native/pull/47) `auditCone`, defence in depth: `collectAxioms` already enters opaque values in v4.36 and stays authoritative). Wave 3 contracts: [`SPEC_CARDS/WAVE3_CERTIFIED_OPTIMIZATION.md`](SPEC_CARDS/WAVE3_CERTIFIED_OPTIMIZATION.md) ([#53](https://github.com/Th0rgal/lean-native/pull/53)). Runtime-bitcode inline of `lean_native_rt`: [#51](https://github.com/Th0rgal/lean-native/pull/51).

Open follow-up, not a delivered target: [#57](https://github.com/Th0rgal/lean-native/pull/57) (pins for the #46 false cases and the #47 parser edge forms). The card's remaining gaps (dogfood proofs outside the axiom audit, no external e-graph producer, sub-cone landing is `RefinesOn` only, HotPoly alignment) are listed in [`docs/ROADMAP_V3.md`](docs/ROADMAP_V3.md).

## 3. 7-Day Expiring Claims Protocol (No Permanent Locks)

1. **One target per claim**: Open a draft PR (or comment on the tracking issue) naming **one** Target ID from the open tables above and linking your branch.
2. **Automatic 7-day expiry**: Claims expire automatically **7 calendar days** (`UTC`) after the last pushed commit with green or progressing CI so targets never stay permanently locked.
3. **Keep `tier:mechanical-only` PRs pure**: Do not edit `[verify] protected_paths` (`TRUSTED.md`, `AxiomAudit.lean`, `Spec.lean`, `scripts/**`) inside a Track A PR; open a separate minimal Track B PR with a `## Spec Brief` if a boundary change is needed.

| Target ID | Claimant | Claimed (UTC) | Expires (UTC, +7d) | PR / Branch |
| :--- | :--- | :--- | :--- | :--- |
| *(none active)* | — | — | — | Open a PR to claim a disjoint target above |
