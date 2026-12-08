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
| **`LN-A1`** | `LeanNative/Transform/CertifiedGate.lean`, `LeanNative/Transform/CongruenceDag.lean` + `LeanNative/Proofs/Passes/CongruenceDagProofs.lean` | **Checked Producer Gate & Two-Polarity E-Graph DAG Checker**: Witness-size-bounded `CertifiedGate` + `withFallback` and $O(\|E\|)$ topological (`arg < nodeId`) DAG congruence verifier under Alive2 two-polarity refinement (`eqExact` vs. `refines`, `isPoisonMonotone`, `freeze`) + contextual `CtxFact` guard elision (`0 ._unsafe_rec`, `0 bv_decide`, `only [propext, Classical.choice, Quot.sound]`). |
| **`LN-A2`** | `LeanNative/Analysis/AiPcc.lean` + `LeanNative/Proofs/Passes/AiPccProofs.lean` | **Reduced-Product `Tnum × WrappedInterval × StridedCong` PCC Checker**: Linux-eBPF-style tristate bitmasks (`Tnum`) × wrapped intervals × alignment congruences + single-pass Bourdoncle WTO post-fixpoint checker discharging `LNIR0.guard`, shift-mask (`b &&& 63`), and slice-bounds checks without loop unrolling or SAT (`0 bv_decide`). |
| **`LN-A3`** | `LeanNative/Certs/F2Simd.lean` + `LeanNative/Proofs/Passes/F2SimdProofs.lean` | **$\mathbb{F}_2$-Linear & Lane-Basis Wide-SIMD Certificates**: Uniform-lane basis reduction (`checkUniformSimdLanes_sound`), GMP-backed `Nat.xor`/`Nat.shiftLeft` `clmul` equivalence, and 128/256-bit `vpshufb`/`tbl` + split-nibble $\text{GF}(2^8)$ LUT linearity proofs avoiding 256/512-bit `bv_decide` bit-blasting. |
| **`LN-A4`** | `LeanNative/Transform/Firewall.lean` + `LeanNative/Proofs/**` *(excluding `AxiomAudit.lean`)* | **WHNF / Rewrite Firewalls, `runPow2` Fuel & Proof Golf**: Tagged 1-field `Prop` `Firewall`, `IndexedCut`, goal-directed `ite_elim_imp` combinators (avoiding guard `whnf` blowups), `@Nat.rec` $2^k$ fuel, and measurable heartbeat / net-LOC reductions on existing pass proofs (`0 sorryAx`). |
| **`LN-A5`** | `LeanNative/Certs/**` *(excluding `F2Simd.lean`)*, `plugins/**`, `LeanNative/Tests/**` | **Dogfood `@[csimp]` Cones & 3-Way LCNF Differential Vectors**: Measured speedup (`N >= 11`, `ab_gain >= 2 * aa_spread`, `error_count = 0`) on `xxh64Slice` / `JsonTape` / SDF layout cones, or new 3-way (`OmniEval` vs. `lnir` vs. stock C) differential & mutant-refutation vectors. |

### Track B — TCB & Boundary Hardening (`tier:spec-or-tcb-delta`, requires 30-second `## Spec Brief`)

These targets touch `[verify] protected_paths` intentionally to harden the compiler audit boundary and require a concise `## Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`):

| Target ID | Disjoint Footprint | Deliverable & Verification Gate |
| :--- | :--- | :--- |
| **`LN-B1`** | `LeanNative/Proofs/AxiomAudit.lean`, `LeanNative/Driver/Optimize.lean` | **`.opaqueInfo` Cone Audit & Statement-Origin Separation**: Direct kernel `ConstantInfo` DAG walk in `#verify_lean_native_axioms` rejecting non-sysroot `.opaqueInfo`, `isPartial`, and `isUnsafe` constants (closing `Lean.collectAxioms`'s `.opaqueInfo` body-skipping gap), plus binding Stage-2 `certs/` theorem endpoints directly to ingested `LNIR0.Decl` terms. |
| **`LN-B2`** | `scripts/check_guard_mutation.py` + `LeanNative/Tests/GuardMutation/**` | **Declarative Single-Guard Mutation Harness**: Temp-dir single-guard mutation runner over fail-closed guards in `LCNFIngest`, `RuntimeAbi`, `VeIRValidator`, and `Lint/TrustedGate` (`--self-test` + 100% mutant kill rate). |

---

## 3. 7-Day Expiring Claims Protocol (No Permanent Locks)

1. **One target per claim**: Open a draft PR (or comment on the tracking issue) naming **one** Target ID (`LN-A1`..`LN-A5` or `LN-B1`..`LN-B2`) and linking your branch.
2. **Automatic 7-day expiry**: Claims expire automatically **7 calendar days** (`UTC`) after the last pushed commit with green or progressing CI so targets never stay permanently locked.
3. **Keep `tier:mechanical-only` PRs pure**: Do not edit `[verify] protected_paths` (`TRUSTED.md`, `AxiomAudit.lean`, `Spec.lean`, `scripts/**`) inside a Track A PR; open a separate minimal Track B PR with a `## Spec Brief` if a boundary change is needed.

| Target ID | Claimant | Claimed (UTC) | Expires (UTC, +7d) | PR / Branch |
| :--- | :--- | :--- | :--- | :--- |
| *(none active)* | — | — | — | Open a PR to claim a disjoint target above |
