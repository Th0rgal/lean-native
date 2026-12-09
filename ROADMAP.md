<!-- active-globs: LeanNative/IR/**, LeanNative/Backend/** -->
# `lean-native` Roadmap & Non-Overlapping Contribution Targets

_Layer 1 — Formally Verified Optimizing Compiler_

> Architectural & wave specifications: [`docs/ROADMAP_V3.md`](docs/ROADMAP_V3.md).

This root `ROADMAP.md` is the **live dispatch & collision-avoidance board** read automatically by [`.github/workflows/triage.yml`](.github/workflows/triage.yml). It separates **what is actively in flight** (so contributors do not collide with ongoing core waves) from **disjoint, self-contained targets that are ready to grab right now** (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Active Core Tracks (`warn:active-overlap` — Avoid Overlapping Here)

PRs touching the `active-globs` declared at the top of this file are automatically labeled `warn:active-overlap` by `.github/workflows/triage.yml` and held from fast-track auto-merge:

| Active Track | Active Path Globs | Current Scope |
| :--- | :--- | :--- |
| **`lean-native` v3 Wave 1 & Wave 2 Core Lowering (`#10`)** | `LeanNative/IR/**`, `LeanNative/Backend/**` | Closures (`pap`/`fvar`), Perceus in-place `oset`/`uset`/`sset`/`setTag`, `ByteArray`/`Array` slice views, `lcVoid` world-token erasure, and `Vec128`/`Vec256` `LLVMAst` lowering |

---

## 2. Disjoint Open Targets (Ready for Contributors & Agents)

Each target below owns a **non-overlapping file footprint** outside `active-globs`. Keep PRs single-target, under `+400` net non-doc LOC (`<= 12` files), and note that `[audit_spec.path_rules."LeanNative/Proofs/**"]` in [`turbo-lean.toml`](turbo-lean.toml) forbids new `inductive` types inside `LeanNative/Proofs/**` (place executable checker definitions in `LeanNative/Transform/**`, `LeanNative/Analysis/**`, or `LeanNative/Certs/**`, and their soundness theorems in `LeanNative/Proofs/**`).

### Track A — Zero-TCB Checkers, Wide-SIMD Certificates & Proof Scaling (`tier:mechanical-only`)

These targets sit outside `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml), so clean PRs get instant mechanical verification and fast-track review/merge:

| Target ID | Disjoint Footprint (Outside Protected Paths) | Deliverable & Win Metric |
| :--- | :--- | :--- |
| **`LN-A5`** | `LeanNative/Certs/**` *(excluding `F2Simd.lean`)*, `plugins/**`, `LeanNative/Tests/**` | **Dogfood `@[csimp]` Cones & 3-Way LCNF Differential Vectors**: Measured speedup (`N >= 11`, `ab_gain >= 2 * aa_spread`, `error_count = 0`) on `xxh64Slice` / `JsonTape` / SDF layout cones, or new 3-way (`OmniEval` vs. `lnir` vs. stock C) differential & mutant-refutation vectors. |

### Track B — TCB & Boundary Hardening (`tier:spec-or-tcb-delta`, requires 30-second `## Spec Brief`)

These targets touch `[verify] protected_paths` intentionally to harden the compiler audit boundary and require a concise `## Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`):

| Target ID | Disjoint Footprint | Deliverable & Verification Gate |
| :--- | :--- | :--- |
| **`LN-B1`** | `LeanNative/Proofs/AxiomAudit.lean`, `LeanNative/Driver/Optimize.lean` | **`.opaqueInfo` Cone Audit & Statement-Origin Separation**: Direct kernel `ConstantInfo` DAG walk in `#verify_lean_native_axioms` rejecting non-sysroot `.opaqueInfo`, `isPartial`, and `isUnsafe` constants (closing `Lean.collectAxioms`'s `.opaqueInfo` body-skipping gap), plus binding Stage-2 `certs/` theorem endpoints directly to ingested `LNIR0.Decl` terms. |

---

### Delivered targets

[LN-A1 (#17)](https://github.com/Th0rgal/lean-native/pull/17), [LN-A2 (#21)](https://github.com/Th0rgal/lean-native/pull/21), [LN-A3 (#20)](https://github.com/Th0rgal/lean-native/pull/20), [LN-A4 (#16)](https://github.com/Th0rgal/lean-native/pull/16), [LN-B2 (#18)](https://github.com/Th0rgal/lean-native/pull/18).

## 3. 7-Day Expiring Claims Protocol (No Permanent Locks)

1. **One target per claim**: Open a draft PR (or comment on the tracking issue) naming **one** Target ID from the open tables above and linking your branch.
2. **Automatic 7-day expiry**: Claims expire automatically **7 calendar days** (`UTC`) after the last pushed commit with green or progressing CI so targets never stay permanently locked.
3. **Keep `tier:mechanical-only` PRs pure**: Do not edit `[verify] protected_paths` (`TRUSTED.md`, `AxiomAudit.lean`, `Spec.lean`, `scripts/**`) inside a Track A PR; open a separate minimal Track B PR with a `## Spec Brief` if a boundary change is needed.

| Target ID | Claimant | Claimed (UTC) | Expires (UTC, +7d) | PR / Branch |
| :--- | :--- | :--- | :--- | :--- |
| *(none active)* | — | — | — | Open a PR to claim a disjoint target above |
