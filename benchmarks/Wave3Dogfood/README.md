# Wave 3 (8b) dogfood kernels

Three hot kernels from downstream Lean projects, each paired with a faster kernel that the stock
Lean compiler substitutes through a pure-kernel `@[csimp]` equation, and an N = 11 A/A + A/B
measurement under the `lean-native optimize` protocol and `benchmarkGate`.

| File | Kernel (upstream) | `@[csimp]` | Faster kernel |
|---|---|---|---|
| `Xxh64Slice.lean` | `LeanSys.Hash.xxh64Slice` (`Th0rgal/lean-sys@661b5c7`, `LeanSys/Hash.lean:71`) | `xxh64Slice_csimp`, `readWord64LE_csimp` | 32 B/step, four unrolled 8-byte loads per step |
| `JsonTape.lean` | `LeanSys.Codec.JsonTape.indexJsonObject` / quoted-string scan (`LeanSys/Codec.lean:140`) | `scanJsonQuote_csimp`, `indexJsonObject_csimp` | SWAR: skip any 8-byte word with no `"` or `\` lane |
| `SdfLayout.lean` | `LeanUI.Vulkan.sdfRoundedRect16` (`Th0rgal/lean-ui@f86c2c4`, `lean/LeanUI/Vulkan.lean:287`) | `sdfRoundedRect16_csimp` | no `isqrt` when one clamped axis distance is `0` |

Each file is self-contained (core Lean only) and has its own `main` that prints
`<work_units> <error_count> <digest>`.

Proof notes:

- `xxh64SliceRef_eq_shipped` ties the reference to the shipped `mixWords` kernel on in-bounds slices.
- `isqrt_mul_self` proves Newton convergence of the shipped 64-step `isqrt` on `m * m` for every
  `m < 2 ^ 32`, which is what makes the SDF axis fast path exact.
- Every `@[csimp]` theorem depends only on `[propext, Classical.choice, Quot.sound]`.

## Reproduce

From the repository root, with Lean 4.36.0 (`lean`, `leanc`) on `PATH`:

```sh
lean --run benchmarks/Wave3Dogfood/Runner.lean /tmp/wave3-dogfood 11
```

For each target the runner builds `ref` (the file with its `@[csimp]` attributes removed, so the
reference kernel runs) and `opt` (the file unchanged), both with
`lean T.lean -c T.c && leanc -O3 -mbranches-within-32B-boundaries T.c -o T`. It then runs 1 warmup
pair, 11 A/A pairs (`ref`, `ref`) and 11 alternating A/B pairs, takes medians, and applies the gate:

- `error_count = 0`
- matching `work_units` and digest on every run
- `ab_gain_permille > 0`
- `ab_gain_permille ≥ 2 * aa_spread_permille`

It exits non-zero if any target fails the gate. `receipts.json` holds the recorded run.

## Measured (Intel i7-7700, Linux 6.8, Lean 4.36.0, clang 23.1.1)

| Target | A/A ref₁ median | A/A ref₂ median | A/A spread ‰ | A/B ref median | A/B opt median | A/B gain ‰ | Speedup | Gate |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `xxh64Slice` | 149.17 ms | 148.45 ms | 4 | 149.41 ms | 75.19 ms | 496 | 1.99× | pass |
| `JsonTape` | 169.09 ms | 168.97 ms | 0 | 168.77 ms | 121.75 ms | 278 | 1.39× | pass |
| `sdfRoundedRect16` | 168.09 ms | 167.86 ms | 1 | 169.04 ms | 104.37 ms | 382 | 1.62× | pass |

Workloads:

- **xxh64:** 3 × 4096 slices (lengths 0–4095, shifting offsets) of an 8 KiB pseudo-random payload.
- **JsonTape:** 40 × 256 JSON-RPC style objects. Each has escaped strings, nested arrays and
  0.3–4.3 KB string payloads.
- **SDF:** 4 frames rasterising 8 `lean-ui` rounded rectangles plus a 2 px apron, which covers
  interior, edge, corner and exterior pixels.
