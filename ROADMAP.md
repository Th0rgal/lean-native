<!-- active-globs: LeanNative/IR/**, LeanNative/Backend/**, docs/ROADMAP_V3.md -->
# `lean-native` Roadmap & Non-Overlapping Contribution Targets

_Layer 1 — Formally Verified Optimizing Compiler_

> Architectural & milestone specifications: [`docs/ROADMAP_V3.md`](docs/ROADMAP_V3.md).

This file maps **what is actively in flight** (so contributors do not collide with ongoing waves) and **self-contained targets that are safe to grab right now** via the fast-tracked `tier:mechanical-only` PR lane (see [`CONTRIBUTING.md`](CONTRIBUTING.md)).

---

## 1. Active Tracks (In-Flight — Avoid Overlapping Here)

PRs touching the active path globs below are automatically tagged `warn:active-overlap` by `.github/workflows/triage.yml`.

| Active Track | Active Path Globs | Current Scope |
| :--- | :--- | :--- |
| `lean-native` v3 Reference Lowering & SIMD/GPU (`#10`) | `LeanNative/IR/**`, `LeanNative/Backend/**`, `docs/ROADMAP_V3.md` | Closures (`pap`), Perceus RC-ADTs, slice views, `IO`/`EST` tokens, and verified SIMD/GPU lowering |

---

## 2. Open & Safe-to-Grab Contribution Targets (`tier:mechanical-only`)

These targets sit outside `[verify] protected_paths` in [`turbo-lean.toml`](turbo-lean.toml), so clean PRs get instant mechanical verification and fast-track review/merge:

| Target | Scope (Outside Protected Paths) | Local Verification | Win Metric |
| :--- | :--- | :--- | :--- |
| **Proof golf & heartbeat reduction on existing pass proofs** | `LeanNative/Proofs/**` *(excluding `AxiomAudit.lean`)* | `turbo-lean pr-verify` | Lower check heartbeats or net LOC with `0 sorryAx` |
| **Kernel-checked `@[csimp]` & `CodeRewriteCert` micro-optimizations** | `LeanNative/Certs/**`, `plugins/**` | `turbo-lean pr-verify` | Measured speedup on `FastCheck` / scalar & slice micro-benchmarks |
| **3-way LCNF differential conformance vectors** | `tests/**` | `turbo-lean pr-verify` | Broader edge-case parity against stock Lean C backend |

### Claim Hygiene (No Permanent Locks)

- Comment on an existing issue (or open a short issue) linking your branch when starting a target.
- **Claims expire automatically after 7 days** without an open draft or ready PR so tasks never stay permanently locked.
