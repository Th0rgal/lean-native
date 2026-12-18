# lean-native v3 Roadmap

Status against `main` @ `3f69b5aea0` (after #56). v2 shipped the clean-room 12-constructor
`LNIR0` pipeline, four verified passes, and the hybrid backend. v3 closes the gap between
that pipeline and the Lean that `lean-sys` and `lean-ui` actually write, while adopting
zero-TCB translation-validation, abstract-interpretation PCC, wide-SIMD linearity, and
boundary hardening patterns informed by [`google/anneal`](https://github.com/google/anneal),
Alive2, Linux eBPF `tnum`, and `regalloc2` — without expanding `LNIR0` beyond 12 constructors.

Steps 0 and 0b, and Waves 1, 1b, 2 and 3, have landed on `main`. Wave 4 stays the opt-in
horizon. Open follow-ups are listed at the end; they are not new waves.

## Step 0 — Gates (merged)

Merged in #9 as `28bfb58c` (plus reusable zero-checkout PR triage in #13 as `4559c475`).
`scripts/ci_classify.py` splits each pull request with `git diff -z --no-renames` and a
strict docs allowlist (`.md`, `.svg`, `.png` under `docs/` or `SPEC_CARDS/`, plus
top-level `*.md`). The classifier fails closed.

| Gate | Blocks merge | Runs |
| :--- | :--- | :--- |
| Classify & docs fast-pass (< 10 s) | no | Docs-only PRs stop here. `TRUSTED.md` is line-locked by `lean-native lint` and never counts as docs-only. |
| Tier-0 (< 3 min) | yes | `lean-4vcpu-ubuntu-2604`, fallback `ubuntu-24.04`. `lake build LeanNative lean-native LeanNativeProofs LeanNativeTests` plus opt-in targets whose transitive import cone the PR touches. `lean-native lint` (0 findings), `self-test`, `fast-check`, `backend-plan` (including the row-4 gate over the four real row programs and its falsifying witness), `emit-llvm`, `check_runtime_abi_sync.py`, `turbo-lean audit-spec`. |
| Tier-1 | no | Untouched opt-in targets (`LeanNativeCUDA`, `LeanNativeMetal`, `LeanNativeTPU`, `LeanNativeEmbedded`), external bridge syncs, native `arm64`, and the 11-run optimize sweep. Runs on `push` to `main`, `schedule`, and `workflow_dispatch`. |

Only `main` pushes write the `.lake` cache. Tier-1 lag never delays a Tier-0 merge.
#11 (`4a300ebc`) pins `LEAN_NUM_THREADS=4` and `--jobs 4` on `lean-4vcpu-ubuntu-2604`:
every child `lean` inherits the thread count, and the earlier 12-way burst exhausted
memory at process spawn on cold builds.

## Step 0b — TCB & Boundary Hardening (merged)

Merged as LN-B2 ([#18](https://github.com/Th0rgal/lean-native/pull/18), `683cd774`) and
LN-B1 ([#47](https://github.com/Th0rgal/lean-native/pull/47), `653b3fff`, superseding #30).
The items below are the contracts those PRs closed. LN-B1's `auditCone` is defence in depth:
in Lean v4.36 `collectAxioms` already enters opaque values and stays authoritative.

1. **Direct `ConstantInfo` DAG audit in `AxiomAudit.lean` (closing `.opaqueInfo`)**:
   Upstream `Lean.collectAxioms` does not traverse into `.opaqueInfo` bodies. Extend
   `#verify_lean_native_axioms` with a direct kernel `ConstantInfo` cone walk rejecting
   any non-sysroot `.opaqueInfo`, `isPartial`, or `isUnsafe` declaration reachable from
   registered theorems.
2. **Statement-Origin Separation in `lean-native optimize`**:
   Bind Stage-2 `certs/<Stem>Cert.lean` theorem endpoints directly to the compiler's
   ingested `LNIR0.Decl` / `VeIR` AST (rather than re-rendering `_lnir_ref` / `_lnir_opt`
   source strings inside the certificate file) so a certificate proof can never shadow or
   weaken the target obligation.
3. **Declarative single-guard mutation gate (`scripts/check_guard_mutation.py`)**:
   Complement hand-written two-sided mutant theorems with a temp-dir single-guard mutation
   sweep across `LCNFIngest`, `RuntimeAbi`, `VeIRValidator`, and `Lint/TrustedGate` that
   weakens one fail-closed guard at a time and fails CI unless 100% of mutants are killed
   by negative refutations.

*Stack boundary*: Out-of-process elaborator sandboxing (`bwrap` / Landlock + seccomp) and
`lean4export` NDJSON multi-kernel replay (`con-leche`, `nanoda`, `con-ron`, `lean4lean`)
belong in [`turbo-lean`](https://github.com/Th0rgal/turbo-lean) `pr-verify` so every
repository in the stack shares a single boundary verifier.

## Wave 1 — Real-world coverage (merged)

Merged in [#19](https://github.com/Th0rgal/lean-native/pull/19) (`a7b0a170`). The row-4
backend-plan gate is enforced and falsifiable as of
[#26](https://github.com/Th0rgal/lean-native/pull/26) (`ed583ee9`). The hybrid census was
refreshed in [#31](https://github.com/Th0rgal/lean-native/pull/31) (`be0eb329`): `lean-sys`
89.95%, `lean-ui` 88.04% at `736d063b`. The table below is the pre-implementation contract
(census pins `lean-sys@d379fd49` / `lean-ui@948bd6f3`); it is not the post-#19 census.

`Lean 4 LCNF -> LNIR0 -> LLVM` for the four shapes `LCNFIngest` rejected before #19. The
contracts are in `LeanNative/Semantics/Wave1Specs.lean` (built by `LeanNativeProofs`),
and `SPEC_CARDS/WAVE1_COMPILER_COVERAGE.md` maps them to theorems.

| Rejection today | Site | Contract |
| :--- | :--- | :--- |
| `pap` / `fvar` closure | `LCNFIngest.lean:457`, `:459` | `closureApplyContract`: tag-245 `HeapObj` with 64-bit header, disjoint under / exact / over application, captures incremented before the closure is released |
| `oset`/`uset`/`sset`/`setTag` | `LCNFIngest.lean:461` | `exclusiveObjSetContract`, `exclusiveScalarSetContract`, `exclusiveTagSetContract`: `rc = 1`, no implicit decrement, every other address framed. `expandResetReuseContract`: same field count, children dropped with `heapRcDecList` before new fields are checked. |
| `ByteArray`/`Array` | `LCNFIngest.lean:191-202` (no `ByteArray` shim) | `byteSliceContract`, `arraySliceContract`: bounds come from the live heap object, `len = 0` admitted. `arrayCowPushContract`: copy at `rc ≥ 2` increments every element. |
| `lcVoid` world token | `LCNFIngest.lean:86` | `worldErasureContract`: drop every `.unit` parameter (including join-point ones) and strip world variables from `call` / `jmp` arguments, under `WorldTokenDisciplined` (no binder shadows a world variable; world variables occur only as such arguments). `WorldProgAligned` checks that every call and jump passes world variables exactly at the target's `.unit` positions, and that externals receive none. `mkESTBindCode` branches on tag 0 / tag 1 (`decodeESTHeapResult`). `BaseIO` uses `ESTOutcome Empty`. |

Each contract has positive witnesses and refuted mutants, and all 96 theorems are in
`pureKernelTheorems`.

**Acceptance gate.** Wave 1 closes when, for each of the four rows:

1. `LCNFIngest` stops rejecting the shape and lowers it to `LNIR0`.
2. A theorem shows the lowering satisfies the row's contract (`closureApplyContract`
   etc. instantiated with the implementation, or `RefinesOn` against the stock path).
3. Every mutant in the Spec Card is still refuted.
4. `backend-plan --backend=hybrid --program <row>` plans that row's **real** program
   (`Wave1Rows`, elaborated as module `Wave1.<row>`) and reports every declaration the compiler
   claims to accept as proved, with `proved_count >= 1` and `unexplained_fallback_count = 0`.
   A fallback is *explained* only when it belongs to one of two classes, each named in the
   receipt and each with a stated reason:
   - `stock_entry` — the `_lean_main` entry symbol. `BuildExe.closeNativeCone` drops it by design
     (`d.name != "_lean_main"`): process entry, argument setup, and `IO` result handling stay in
     the stock `driver_main.c`, so it is never an `LNIR0` lowering obligation.
   - `unsafe_by_policy` — a declaration the elaborated environment marks `unsafe`
     (`ConstantInfo.isUnsafe`), read from the kernel environment rather than from a name
     allowlist. Wave 1 keeps `unsafe` on the stock backend by policy (see below), so these are
     outside the row's coverage claim; the compiler-generated `St.ctorIdx._impl` in R2 is one.
   Every other fallback is `unexplained` and fails the row. The predicate is enforced in Tier-0
   (`.github/workflows/ci.yml`, step *Wave 1 row 4 gate*) and is falsifiable: the negative witness
   `LeanNative/Tests/BackendPlanFallbackWitness.lean` — a `Float`-typed declaration that genuinely
   falls back — must report `unexplained_fallback_count >= 1` and `row4_gate_holds = false`.
   The census over `lean-sys` / `lean-ui` is a **pre-filter, not this gate**: it is an upper bound
   over real repositories whose fallbacks are `unsafe` declarations, user-written nullary
   constants, and `Float` ABI, so it can never be zero.

Census pre-filter (first rejection per declaration, upper bound):

| Repo | Decls | Accepted today | Wave 1 upper bound | Still stock |
| :--- | ---: | ---: | ---: | :--- |
| `lean-sys` @ `d379fd49` | 612 | 261 (42.6%) | 579 (94.6%) | string lits, large `Nat` |
| `lean-ui` @ `948bd6f3` | 881 | 446 (50.6%) | 796 (90.4%) | string lits, large `Nat` |
| **Both** | **1493** | **707 (47.4%)** | **1375 (92.1%)** | |

`Float`/`Float32`, `unsafe`, and `@[extern]` stay on the stock backend.

### Wave 1b — Reduced-Product Abstract-Interpretation PCC (`AiPcc`) (merged)

LN-A2 landed in [#21](https://github.com/Th0rgal/lean-native/pull/21) (`f58e6381`). The
`LNIR0` `jp`/`jmp` cutpoint checker, widening, and `OmniEval` soundness landed in
[#40](https://github.com/Th0rgal/lean-native/pull/40) (`0139aabc`) and are registered by
[#32](https://github.com/Th0rgal/lean-native/pull/32). The Wave 3 Spec Card
([#53](https://github.com/Th0rgal/lean-native/pull/53)) records the join-point theorems.
Interprocedural `AiPcc` is out of scope of that card.

Once slice views and unboxed scalar updates land, eliding redundant `LNIR0.guard` checks,
slice bounds checks, shift masks (`b &&& 63`), alignment checks, and `LLVMAst` `nuw`/`nsw`
flags across join-point loops should not require loop unrolling or per-cone SAT calls:

- **4-domain Reduced Product (`LeanNative/Analysis/AiPcc.lean`)**: Combines initializedness,
  Linux-eBPF-style tristate bitmasks (`Tnum`: known-0 / known-1 bits), `WrappedInterval`,
  and `StridedCong` (alignment modulo $2^k$) with mutual domain reductions.
- **Single-pass WTO PCC checker**: An untrusted fixpoint solver proposes abstract invariants
  at `LNIR0` join-point cutpoints (`jp`/`jmp`); a pure-kernel (`0 ._unsafe_rec`,
  `0 bv_decide`) post-fixpoint checker along Bourdoncle Weak Topological Orderings (WTO)
  certifies invariants in linear time and discharges `RefinesOn.guard_intro` obligations.

## Wave 2 — SIMD and GPU lowering (landed; GPU gate still open)

The spec lock is [#22](https://github.com/Th0rgal/lean-native/pull/22) (`cd53b317`).
S1 LLVM-vector lowering with per-op agreement is
[#35](https://github.com/Th0rgal/lean-native/pull/35) (`ed8f11da`), with review follow-ups in
[#36](https://github.com/Th0rgal/lean-native/pull/36) and [#38](https://github.com/Th0rgal/lean-native/pull/38).
LN-A3 `F2Simd` certificates are [#20](https://github.com/Th0rgal/lean-native/pull/20)
(`67a33191`). PTX 8.0 map lowering is [#25](https://github.com/Th0rgal/lean-native/pull/25)
(`6f657c43`); Metal 3.0 map lowering is [#24](https://github.com/Th0rgal/lean-native/pull/24)
(`736d063b`), with the Apple-GPU smoke in [#28](https://github.com/Th0rgal/lean-native/pull/28)
(`a891f8ec`).

`SPEC_CARDS/WAVE2_GPU_CUDA.md` and `SPEC_CARDS/WAVE2_GPU_METAL.md` both still mark the Wave 2
GPU gate **open**: there is no general `RefinesOn` for every admitted map shape, and CUDA has
no device run. `SPEC_CARDS/WAVE2_CORE_SIMD.md` records that S1 does not yet emit `vbin` from
`LLVMLower`, and that F2-shaped step 2 (`vpshufb`, `clmul`, byte-view broadcast) is not
implemented. Those limits are unchanged by later PRs.

- `Vec128` / `Vec256` (`i128` / `i256` / `i512`) in `LNIR0`, lowered in `LLVMAst`, checked
  by `VeIR` against the scalar reference.
- **$\mathbb{F}_2$-linear & lane-basis wide-SIMD certificates (`LeanNative/Certs/F2Simd.lean`)**:
  Full-width `bv_decide` bit-blasting explodes on 128/256/512-bit byte permutes (`vpshufb` /
  Arm64 `tbl`), carryless polynomial multiplies (`clmul`), and split-nibble $\text{GF}(2^8)$
  table lookups. Certify uniform-lane and $\mathbb{F}_2$-linear / $\mathbb{F}_2$-bilinear
  SIMD kernels via `laneW` unit-basis evaluation and GMP-accelerated `Nat.xor` /
  `Nat.shiftLeft` `rfl` reductions in pure `Init.*` (`0 bv_decide`).
- `LNIR0 -> PTX 8.0` (`LeanNativeCUDA`) and `LNIR0 -> Metal 3.0` (`LeanNativeMetal`)
  for `map`-shaped loops, with `OmniEval` refinement.

**Acceptance gate.**

1. Each vector op has a `VeIR` or `F2Simd` agreement theorem against the scalar `evalPrimOp`
   reference, registered in `AxiomAudit`.
2. Each GPU lowering has a `RefinesOn` theorem for the `map` shape it accepts.
3. A missing barrier and an out-of-bounds lane each have a mutant refuted against the
   contract.
4. Core `LeanNative` imports no GPU module. GPU targets build in Tier-1, and in Tier-0
   only when a PR touches their import cone.

The CUDA and Metal cards still mark gate 2 open (see the status paragraph above). S1
discharges the `portableShapes` half of gate 1 only.

**Spec lock scope.** `LeanNative/Semantics/Wave2Specs.lean`
(`SPEC_CARDS/WAVE2_SIMD_GPU.md`) freezes the contracts this wave is checked against; it
does not discharge the gate above. Its per-op agreement covers the six ALU ops, the three
shifts, extract / insert, shuffle and the five reductions over `portableShapes` only.
`F2Simd`-shaped lowerings — `vpshufb`, `clmul`, F2-linear lane kernels, and `i512` /
`i128` / `i256` widths — are outside that lock and get their own contracts in the Wave 2
Core SIMD implementation wave. Gate 2's `RefinesOn` obligation is carried by the
implementation wave as well: the lock names no PTX / MSL candidate.

## Wave 3 — Certified search & E-Graph Translation Validation (closed)

Closed on `main` by [#50](https://github.com/Th0rgal/lean-native/pull/50) (`2b355c0b`,
certified sub-cone DAG landing, `CtxFact` producer rules, ThinLTO hybrid bench),
[#53](https://github.com/Th0rgal/lean-native/pull/53) (`903d6118`, the Wave 3 Spec Card and
the LN-A5 / LN-B1 roadmap sync), and [#54](https://github.com/Th0rgal/lean-native/pull/54)
(`beef7c70`, Tier-0 builds through turbo-lean against main's module cache).
[#51](https://github.com/Th0rgal/lean-native/pull/51) (`2c948e42`) inlines `lean_native_rt`
shims into the native cone as runtime bitcode (`-mlink-builtin-bitcode`), removing the
post-#19 HotPoly out-of-line-shim pessimization. The Spec Card
(`SPEC_CARDS/WAVE3_CERTIFIED_OPTIMIZATION.md`, base `2c948e42`) is the contract record:
420 `pureKernelTheorems`, 16 `bvDecideTheorems`.

Pieces already on `main` before that close: LN-A1
[#17](https://github.com/Th0rgal/lean-native/pull/17), LN-A4
[#16](https://github.com/Th0rgal/lean-native/pull/16), axiom registration
[#32](https://github.com/Th0rgal/lean-native/pull/32), benchmark gate
[#34](https://github.com/Th0rgal/lean-native/pull/34) (hardening
[#41](https://github.com/Th0rgal/lean-native/pull/41)), `DagEmbed`
[#37](https://github.com/Th0rgal/lean-native/pull/37), `CtxFact`
[#39](https://github.com/Th0rgal/lean-native/pull/39), gated landing
[#42](https://github.com/Th0rgal/lean-native/pull/42), dogfood `@[csimp]` kernels
[#43](https://github.com/Th0rgal/lean-native/pull/43) ([original receipt](https://github.com/lfglabs-dev/lean-native/blob/3eeedc9161bb54eb406da90c01e60b649696ec79/benchmarks/Wave3Dogfood/receipts.json),
1.981× / 1.383× / 1.614×). The [current receipt](../benchmarks/Wave3Dogfood/receipts.json)
records a separate run. See also differential vectors [#46](https://github.com/Th0rgal/lean-native/pull/46).

`lean-native optimize` runs one deterministic loop wrapped in a witness-size-bounded
**Checked Producer (`CertifiedGate` + `withFallback`)**:

```text
e-graph / conjecture  ->  fast-check (<1 ms)  ->  benchmark (N ≥ 11, ≥ 2x A/A, error_count = 0)  ->  pure-kernel DAG / LRAT cert (withFallback)
```

- **`CertifiedGate` & `withFallback` (`LeanNative/Transform/CertifiedGate.lean`)**:
  Untrusted search producers (offline `egglog` / `aegraph` saturation or candidate rewrite
  generators) emit a candidate plus a bounded witness. `evalGate` rejects oversized witnesses
  before running the checker, and `withFallback` guarantees total soundness by falling back
  to the unoptimized `LNIR0` cone whenever a witness fails validation.
- **Two-Polarity DAG Congruence Checker (`LeanNative/Transform/CongruenceDag.lean`)**:
  Verifies hash-consed, topologically ordered (`arg < nodeId`) e-graph rewrite traces in
  $O(|E|)$ time under Alive2 two-polarity refinement (`eqExact` vs. `refines` over
  `VeIRWord` `.poison`/`.bits`, enforcing `isPoisonMonotone` on `.refines` congruence steps
  and exact equality on `.symm` / `freeze`) plus contextual `CtxFact` guard discharge —
  replacing whole-cone `bv_decide` SAT calls with **pure-kernel (`propext`, `Classical.choice`,
  `Quot.sound` only, `0 bv_decide`)** proofs for algebraic and bitwise rewrites.
- **Kernel-reduction & proof-scaling idioms (`LeanNative/Transform/Firewall.lean`)**:
  Single-scrutinee `.casesOn` checkers (`0 .match_k` splitter auxiliaries, `0 ._unsafe_rec`),
  `@Nat.rec` $2^k$ binary-doubling fuel (`runPow2`), `IndexedCut`, and goal-directed
  `ite_elim_imp` branch eliminators (preventing `whnf` from unfolding expensive guards
  inside `lnir_wp` and `LeanNativeProofs`).

Search runs on `dgx-spark` and `colab:t4`. First dogfood targets:
`LeanSys.Hash.xxh64Slice`, `JsonTape`, and the `lean-ui` SDF layout kernel.

**Acceptance gate.**

1. A rewrite lands only as an `@[csimp]` lemma, pure-kernel `CongruenceDag` witness, or
   `certs/*.lean` certificate with `0 sorry`, `0 native_decide`, and no new `TRUSTED.md`
   entry.
2. A rewrite that fails fast-check never reaches benchmarking. One without a
   benchmark win (N ≥ 11, `ab_gain_permille ≥ 2 * aa_spread_permille`, `error_count = 0`)
   never reaches proof.
3. Each dogfood target shows a measured speedup over the stock backend with the
   proof merged. As recorded by the Wave 3 Spec Card, this is met by `@[csimp]`
   substitution in the stock compiler ([#43](https://github.com/Th0rgal/lean-native/pull/43)),
   not by `lean-native optimize` landing a `CongruenceDag` certificate on those kernels.
   No dogfood kernel is landed through `landDagModule`.

## Wave 4 (Opt-In Horizon) — Direct ISA Lowering via Checked Register Allocation

Not started. No PR lowers `LLVMAst` through `regalloc2`-style checked allocation into the
`lnsym` or `sail-riscv` bridges.

`LLVMAst -> clang` remains the default CPU codegen path. If freestanding or ISA-verified
targets later drop `clang` from the TCB by lowering directly into the existing
`verification/lnsym-bridge` (Arm64) or `verification/sail-riscv-bridge` (RV64) machine models:

- **Checked Register Allocation (`regalloc2`-style forward symbolic checker)**:
  Keep graph-coloring / linear-scan heuristics untrusted outside the TCB, and certify each
  allocated function with a 0-TCB linear forward symbolic checker (`LaneView` GPR/SIMD
  sub-register clobbers, split `Early`/`Late` def-use aliasing, shrink-wrapped callee-save
  preservation) packaged as a `CertifiedGate`.

## Explicit Non-Goals (Keeping `LNIR0` Small)

- **No C/Rust raw-pointer provenance or Tree Borrows model**: Lean's Perceus reference-counted
  `HeapObj` model (`OmniEval` ~110 LOC) rules out raw C/Rust pointer aliasing by construction.
- **No DWARF / SEH stack-unwinding semantics**: Lean `IO` / `EST` errors are explicit tagged
  heap values (`mkESTBindCode` in Wave 1), not zero-cost C++/Rust stack unwinding.
- **No `LNIR0` constructor bloat**: New analyses (`AiPcc`, `CongruenceDag`, `F2Simd`) layer
  around the existing 12-constructor `LNIR0` and `VeIRWord` semantics without adding new IR
  constructors.

## Prior Art & Influences

- [`opencompl/veir`](https://github.com/opencompl/veir) & [`opencompl/lean-mlir`](https://github.com/opencompl/lean-mlir) — SSA `VeIRWord` poison semantics and `InstCombine` bisimulation bridge.
- [`leanprover/LNSym`](https://github.com/leanprover/LNSym) & [`opencompl/sail-riscv-lean`](https://github.com/opencompl/sail-riscv-lean) — Arm64 and RV64 ISA bisimulation bridges.
- [`google/anneal`](https://github.com/google/anneal) (`MIT OR Apache-2.0 OR BSD-2-Clause`) — `CertifiedGate`/`withFallback` checked producers, two-polarity e-graph DAG congruence validation, `Tnum × WrappedInterval` reduced-product PCC, $\mathbb{F}_2$-linear wide-SIMD basis certificates, `Firewall`/`SpineForce` kernel-reduction idioms, `.opaqueInfo` cone auditing, and single-guard mutation CI.
- Alive2 (Lopes et al.), Linux eBPF `tnum` (Vishwanathan et al.), Bourdoncle WTO, and Bytecode Alliance `regalloc2` (Fallin).

## Open handoff

Current status of the open items from `SPEC_CARDS/WAVE3_CERTIFIED_OPTIMIZATION.md`

- Run `lake build Wave3Dogfood Wave3DogfoodTests` to audit all seven simplification roots,
  verify the measured receipt and exercise rejection tests. These opt-in targets remain
  outside the default binary, the main `pureKernelTheorems` inventory and required CI.
- Search on `dgx-spark` / `colab:t4` is not wired. The only in-tree producer is the default
  rule set in `DagLand.lean`.
- Sub-cone landing is forward `RefinesOn` only. Stage-1/Stage-2 `@[csimp]` emission still
  covers whole-scalar cones (#50).
- [#51](https://github.com/Th0rgal/lean-native/pull/51) removed the 2.2× HotPoly shim
  pessimization and did not change the gate. Inside `lean-native optimize`, a passing HotPoly
  result still depends on loop alignment on the runner; that PR does not pin layout and does
  not add a fixture the passes beat `clang -O2` on.

From the Wave 2 cards, still open: general GPU `RefinesOn` (CUDA and Metal), a CUDA device
run, `LLVMLower` emission of S1 `vbin`, and F2-shaped SIMD step 2.

Open pull requests at the time of this refresh:

- [#57](https://github.com/Th0rgal/lean-native/pull/57) — tests and docs pinning the #46 false
  cases (`ule`/`slt`, narrow `wordUlt`/`wordEq`/`zext`/`sext`/`trunc`) and the #47 Stage-2
  certificate parser edge forms. Not merged.
- [#58](https://github.com/Th0rgal/lean-native/pull/58) — draft probe of the Tier-0 turbo-lean
  path. Its body says it will be closed and must not be merged.
