# Benchmark Laboratory Baseline Summary

- Suite: `baseline`
- Runs (interleaved A/A + A/B pairs): `11`
- Schema: `lean-native.benchmark_result.v1`
- Generated (UTC): `2026-12-17T19:18:38Z`
- Git HEAD: `15c3f5c5776bd371ad75efde5f1b5142aeaa504d`
- Pinned inputs clean: `True` (clean)
- CPU: `AMD EPYC` (x86_64, 16 logical cores)
- OS kernel: `7.0.0-44-generic`
- Lean: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` (pin `leanprover/lean4:v4.36.0`)
- leanc: `clang version 23.1.1 (https://github.com/llvm/llvm-project 6dfe1677ab8dffbc6ec13d53a1e0215d75147689)`
- clang: `clang version 23.1.1 (https://github.com/llvm/llvm-project 6dfe1677ab8dffbc6ec13d53a1e0215d75147689)`
- governor: `None`
- lean-native: `lean-native v2.0.0` (binary sha256 `7ddd2bf9666bc75a3773b310390d3f9a635556f33278f3c470e0abb96f117261`)

## Results

| Workload | Pair | Kind | Ref / Opt | Compile ref/opt (ms) | A/A ref1 / ref2 (median) | A/A spread (‰) | A/B ref / opt (median) | A/B gain (‰) | Speedup | Gate | Evidence |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| `WL-NUM-HOTPOLY` | `backend-hybrid` | backend | `lake-llvm` → `hybrid` | 365.853 / 555.301 | 7.20 ms / 7.25 ms | 6 | 7.37 ms / 7.16 ms | 29 | 1.03x | pass | promotion_grade |
| `WL-NUM-HOTPOLY` | `backend-lnir` | backend | n/a (optimized backend lnir failed closed: [lean-native] --backend=lnir fail-closed: declaration 'l_main___boxed' cannot lower natively (lnir_unsupported_entry_or_construct)) | n/a | n/a | n/a | n/a | n/a | n/a | fail | exploratory |
| `WL-NUM-HOTPOLY` | `optimize-pipeline` | optimize | `lake-llvm` → `hybrid` | 339.616 / 534.022 | 6.57 ms / 6.61 ms | 6 | 7.22 ms / 7.12 ms | 12 | 1.013x | fail (optimize_cli gate failed: ab_gain_permille 2 < 2 * aa_spread_permille 44) | exploratory |
| `WL-HASH-XXH64` | `csimp-stock` | csimp_stock | `strip_csimp` → `source` | 2302.556 / 2330.318 | 32.28 ms / 31.82 ms | 14 | 32.34 ms / 18.51 ms | 427 | 1.747x | pass | promotion_grade |
| `WL-CODEC-JSONTAPE` | `csimp-stock` | csimp_stock | `strip_csimp` → `source` | 1956.826 / 1837.844 | 98.52 ms / 98.85 ms | 3 | 99.49 ms / 77.42 ms | 221 | 1.285x | pass | promotion_grade |
| `WL-UI-SDF` | `csimp-stock` | csimp_stock | `strip_csimp` → `source` | 1271.161 / 1377.328 | 78.93 ms / 78.89 ms | 0 | 78.29 ms / 46.22 ms | 409 | 1.694x | pass | promotion_grade |
| `WL-CRYPTO-SIPROUND` | `backend-hybrid` | backend | `lake-llvm` → `hybrid` | 369.111 / 624.755 | 12.77 ms / 12.65 ms | 9 | 12.81 ms / 12.85 ms | 0 | 0.997x | fail (ab_gain_permille = 0) | promotion_grade |
| `WL-CRYPTO-SIPROUND` | `backend-lnir` | backend | n/a (optimized backend lnir failed closed: [lean-native] --backend=lnir fail-closed: declaration 'l_rotl32Chacha___boxed' cannot lower natively (lnir_unsupported_entry_or_construct)) | n/a | n/a | n/a | n/a | n/a | n/a | fail | exploratory |
| `WL-CRYPTO-SIPROUND` | `optimize-pipeline` | optimize | n/a (not_benchmarked: no fast-checked changed scalar cone) | n/a | n/a | n/a | n/a | n/a | n/a | fail | exploratory |

## Correctness, cost and size

| Workload | Pair | error_count | work_units matched | digest matched | digest_u64 | RSS ref/opt (KiB) | Binary ref/opt (bytes) | Text ref/opt (bytes) | cert_check (ms) | validator_smoke (ms) |
|---|---|---:|---|---|---:|---:|---:|---:|---:|---:|
| `WL-NUM-HOTPOLY` | `backend-hybrid` | 0 | True | True | `10211761356198449153` | 19428 / 19464 | 14896 / 16488 | 10755 (c) / 7576 (ll) | None | 29.797 |
| `WL-NUM-HOTPOLY` | `optimize-pipeline` | 0 | True | True | `10211761356198449153` | 19428 / 19460 | 14784 / 12552 | 10755 (c) / 7576 (ll) | None | 30.304 |
| `WL-HASH-XXH64` | `csimp-stock` | 0 | True | True | `14426894524807665714` | 5628 / 5660 | 5507872 / 5519744 | 233808 (c) / 231149 (c) | None | 29.8 |
| `WL-CODEC-JSONTAPE` | `csimp-stock` | 0 | True | True | `13948681426310292037` | 7000 / 6724 | 5488264 / 5494088 | 235364 (c) / 204402 (c) | None | 52.175 |
| `WL-UI-SDF` | `csimp-stock` | 0 | True | True | `16670035283432416697` | 5848 / 5600 | 5507208 / 5507912 | 183449 (c) / 183449 (c) | None | 29.498 |
| `WL-CRYPTO-SIPROUND` | `backend-hybrid` | 0 | True | True | `3886207224923293643` | 19432 / 19460 | 18048 / 19272 | 19804 (c) / 41488 (ll) | None | 28.635 |

## Raw sample files

- `WL-NUM-HOTPOLY.backend-hybrid.json`
- `WL-NUM-HOTPOLY.backend-lnir.json`
- `WL-NUM-HOTPOLY.optimize-pipeline.json`
- `WL-HASH-XXH64.csimp-stock.json`
- `WL-CODEC-JSONTAPE.csimp-stock.json`
- `WL-UI-SDF.csimp-stock.json`
- `WL-CRYPTO-SIPROUND.backend-hybrid.json`
- `WL-CRYPTO-SIPROUND.backend-lnir.json`
- `WL-CRYPTO-SIPROUND.optimize-pipeline.json`

## Reproduction

```sh
timeout 300 env LEAN_NUM_THREADS=4 SANDBOXED_ALLOW_RAW_LAKE=1 turbo-lean build   # or: lake build
python3 benchmarks/lab/run_bench.py --self-test
python3 benchmarks/lab/run_bench.py --suite baseline --runs 11
```

All build artifacts and generated harnesses are written under `/tmp/benchlab-work/` (override with `--work-dir`). Sources outside `benchmarks/lab/**` are never modified.
