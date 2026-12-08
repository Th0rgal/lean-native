# lean-native v3 Roadmap

Base: `main` @ `4a300ebc6ae118430dde65bfa47bf34856adf2e7`. v2 shipped the clean-room
`LNIR0` pipeline, four verified passes, and the hybrid backend. v3 closes the gap
between that pipeline and the Lean that `lean-sys` and `lean-ui` actually write.

## Step 0 — Gates (merged)

Merged in #9 as `28bfb58c`. `scripts/ci_classify.py` splits each pull request with
`git diff -z --no-renames` and a strict docs allowlist (`.md`, `.svg`, `.png` under
`docs/` or `SPEC_CARDS/`, plus top-level `*.md`). The classifier fails closed.

| Gate | Blocks merge | Runs |
| :--- | :--- | :--- |
| Classify & docs fast-pass (< 10 s) | no | Docs-only PRs stop here. `TRUSTED.md` is line-locked by `lean-native lint` and never counts as docs-only. |
| Tier-0 (< 3 min) | yes | `lean-4vcpu-ubuntu-2604`, fallback `ubuntu-24.04`. `lake build LeanNative lean-native LeanNativeProofs LeanNativeTests` plus opt-in targets whose transitive import cone the PR touches. `lean-native lint` (0 findings), `self-test`, `fast-check`, `backend-plan`, `emit-llvm`, `check_runtime_abi_sync.py`, `turbo-lean audit-spec`. |
| Tier-1 | no | Untouched opt-in targets (`LeanNativeCUDA`, `LeanNativeMetal`, `LeanNativeTPU`, `LeanNativeEmbedded`), external bridge syncs, native `arm64`, and the 11-run optimize sweep. Runs on `push` to `main`, `schedule`, and `workflow_dispatch`. |

Only `main` pushes write the `.lake` cache. Tier-1 lag never delays a Tier-0 merge.
#11 (`4a300ebc`) pins `LEAN_NUM_THREADS=4` and `--jobs 4` on `lean-4vcpu-ubuntu-2604`:
every child `lean` inherits the thread count, and the earlier 12-way burst exhausted
memory at process spawn on cold builds.

## Wave 1 — Real-world coverage

`Lean 4 LCNF -> LNIR0 -> LLVM` for the four shapes `LCNFIngest` rejects today. The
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
4. `backend-plan --backend=hybrid` reports the newly accepted declarations as proved
   with `fallback_count = 0`.

Census pre-filter (first rejection per declaration, upper bound):

| Repo | Decls | Accepted today | Wave 1 upper bound | Still stock |
| :--- | ---: | ---: | ---: | :--- |
| `lean-sys` @ `d379fd49` | 612 | 261 (42.6%) | 579 (94.6%) | string lits, large `Nat` |
| `lean-ui` @ `948bd6f3` | 881 | 446 (50.6%) | 796 (90.4%) | string lits, large `Nat` |
| **Both** | **1493** | **707 (47.4%)** | **1375 (92.1%)** | |

`Float`/`Float32`, `unsafe`, and `@[extern]` stay on the stock backend.

## Wave 2 — SIMD and GPU lowering

- `Vec128` / `Vec256` in `LNIR0`, lowered in `LLVMAst`, checked by `VeIR` against the
  scalar reference.
- `LNIR0 -> PTX 8.0` (`LeanNativeCUDA`) and `LNIR0 -> Metal 3.0` (`LeanNativeMetal`)
  for `map`-shaped loops, with `OmniEval` refinement.

**Acceptance gate.**

1. Each vector op has a `VeIR` agreement theorem against the scalar `evalPrimOp`
   reference, registered in `AxiomAudit`.
2. Each GPU lowering has a `RefinesOn` theorem for the `map` shape it accepts.
3. A missing barrier and an out-of-bounds lane each have a mutant refuted against the
   contract.
4. Core `LeanNative` imports no GPU module. GPU targets build in Tier-1, and in Tier-0
   only when a PR touches their import cone.

## Wave 3 — Certified search

`lean-native optimize` runs one loop:

```
conjecture  ->  fast-check (<1 ms)  ->  benchmark (N ≥ 11, error_count = 0)  ->  proof
```

Search runs on `dgx-spark` and `colab:t4`. First dogfood targets:
`LeanSys.Hash.xxh64Slice`, `JsonTape`, and the `lean-ui` SDF layout kernel.

**Acceptance gate.**

1. A rewrite lands only as an `@[csimp]` lemma or `certs/*.lean` with `0 sorry`,
   `0 native_decide`, and no new `TRUSTED.md` entry.
2. A rewrite that fails fast-check never reaches benchmarking. One without a
   benchmark win (N ≥ 11, `error_count = 0`) never reaches proof.
3. Each dogfood target shows a measured speedup over the stock backend with the
   proof merged.
