# Wave 3 (8b) dogfood kernels

Three hot kernels from downstream Lean projects, each paired with a faster kernel that the stock
Lean compiler substitutes through a pure-kernel `@[csimp]` equation, and an N = 11 A/A + A/B
measurement under the `lean-native optimize` protocol and `benchmarkGate`.

| File | Kernel (upstream) | `@[csimp]` | Faster kernel |
|---|---|---|---|
| `Xxh64Slice.lean` | `LeanSys.Hash.xxh64Slice` (`Th0rgal/lean-sys@661b5c7`, `LeanSys/Hash.lean:71`), verbatim | `xxh64Slice_csimp : @xxh64Slice = @xxh64SliceFast` | 32-byte block loop on `USize` offsets with proof-indexed `ByteArray.uget` loads: no per-byte bounds test, no `Nat` arithmetic |
| `JsonTape.lean` | `LeanSys.Codec.JsonTape.indexJsonObject` / quoted-string scan (`LeanSys/Codec.lean:140`), parameterized over the quote scanner | `scanJsonQuote_csimp`, `indexJsonObject_csimp` | SWAR: skip any 8-byte word with no `"` or `\` lane |
| `SdfLayout.lean` | `LeanUI.Vulkan.sdfRoundedRect16` (`Th0rgal/lean-ui@f86c2c4`, `lean/LeanUI/Vulkan.lean:287`) | `sdfRoundedRect16_csimp` | no `isqrt` when one clamped axis distance is `0` |

Each file is self-contained (core Lean only) and has its own `main` that prints
`<work_units> <error_count> <digest>`.

Proof notes:

- `xxh64Slice_csimp` replaces the verbatim shipped `xxh64Slice` itself. `mixBlocksU_eq` shows each
  `USize` block step is the shipped `mixWords` 32-byte branch, and `readWord64U_eq` shows the
  `uget` load is the shipped in-bounds `readWord64LE`. The earlier single-word reference pair
  (`xxh64SliceRef_csimp : @xxh64SliceRef = @xxh64SliceOpt`, `xxh64SliceRef_eq_shipped`) is kept as
  extra proof but is not what the benchmark measures.
- `JsonTape.lean` does not paste `indexJsonObject` unchanged. `indexJsonObjectWith` is the shipped
  indexer body with the quoted-string scanner turned into a parameter, and
  `indexJsonObjectRef`/`indexJsonObjectOpt` instantiate it with the recursive byte-wise scanner
  (`scanJsonQuoteBytewise`, the recursive form of shipped `scanQuotedString`) and with the SWAR
  scanner.
- `isqrt_mul_self` proves Newton convergence of the shipped 64-step `isqrt` on `m * m` for every
  `m < 2 ^ 32`, which is what makes the SDF axis fast path exact.
- Every `@[csimp]` theorem depends only on `[propext, Classical.choice, Quot.sound]`.

## Reproduce

From the repository root, with Lean 4.36.0 (`lean`, `leanc`) on `PATH`:

```sh
lean --run benchmarks/Wave3Dogfood/Runner.lean /tmp/wave3-dogfood 11
```

For each target the runner builds `ref` (the file with its `@[csimp]` attributes removed, so the
reference kernel runs: the verbatim shipped `xxh64Slice`, `indexJsonObjectRef`, and the verbatim
shipped `sdfRoundedRect16` respectively) and `opt` (the file unchanged), both with
`lean T.lean -c T.c && leanc -O3 -mbranches-within-32B-boundaries T.c -o T`. It then runs 1 warmup
pair, 11 A/A pairs (`ref`, `ref`) and 11 alternating A/B pairs, takes medians, and applies the gate:

- `error_count = 0`
- matching `work_units` and digest on every run
- `ab_gain_permille > 0`
- `ab_gain_permille ≥ 2 * aa_spread_permille`

It exits non-zero if any target fails the gate. `receipts.json` holds the recorded run.

## Measured (Intel i7-7700, Linux 6.8, Lean 4.36.0, clang 23.1.1)

| Target | Ref kernel → opt kernel | A/A ref₁ median | A/A ref₂ median | A/A spread ‰ | A/B ref median | A/B opt median | A/B gain ‰ | Speedup | Gate |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `xxh64Slice` | verbatim shipped `xxh64Slice` → `xxh64SliceFast` | 59.48 ms | 59.79 ms | 5 | 60.28 ms | 30.41 ms | 495 | 1.98× | pass |
| `JsonTape` | `indexJsonObjectRef` → `indexJsonObjectOpt` | 177.16 ms | 178.42 ms | 7 | 168.24 ms | 121.63 ms | 277 | 1.38× | pass |
| `sdfRoundedRect16` | verbatim shipped `sdfRoundedRect16` → fast path | 167.25 ms | 167.43 ms | 1 | 168.18 ms | 104.19 ms | 380 | 1.61× | pass |

Row 1 now measures the verbatim shipped `LeanSys.Hash.xxh64Slice` (`Hash.lean:51-82`, `mixWords`
strided core) as `ref`. The previous revision of this PR measured the `List.range` reference
`xxh64SliceRef` (≈149 ms) against `xxh64SliceOpt` (≈75 ms). That pair never beat the shipped kernel
(≈59.4 ms), so it is no longer reported as a shipped-kernel speedup.

JsonTape against the verbatim shipped `indexJsonObject` (the `while`-loop `scanQuotedString`
pasted unchanged from `LeanSys/Codec.lean`, same workload and flags, 11 A/A + 11 A/B): shipped
170.41 ms vs `indexJsonObjectOpt` 115.76 ms, A/A spread 1 ‰, gain 320 ‰, **1.47×**, identical
digest. This is a side measurement and is not part of `Runner.lean`.

Workloads:

- **xxh64:** 3 × 4096 slices (lengths 0–4095, shifting offsets) of an 8 KiB pseudo-random payload.
- **JsonTape:** 40 × 256 JSON-RPC style objects. Each has escaped strings, nested arrays and
  0.3–4.3 KB string payloads.
- **SDF:** 4 frames rasterising 8 `lean-ui` rounded rectangles plus a 2 px apron, which covers
  interior, edge, corner and exterior pixels.
