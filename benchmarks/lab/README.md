# Reproducible Benchmark Laboratory & Baseline Suite (G4 + M1)

A pinned, self-contained harness for measuring `lean-native` against stock Lean
on reproducible workloads. Everything this lab writes lives under
`benchmarks/lab/**` in the repository and under `/tmp/benchlab-work/` on disk;
no source outside `benchmarks/lab/**` is ever modified.

## Layout

- `workloads.json`: the pinned suite — five workloads, each with its source
  path (read-only) and comparison pairs.
- `run_bench.py`: measurement driver (Python 3.11+ standard library only).
  Builds every binary into a scratch directory, runs the interleaved protocol
  below, validates each record against `lean-native.benchmark_result.v1`, and
  renders `BASELINE_SUMMARY.md`.
- `results/`: per-pair JSON records (`<WORKLOAD>.<PAIR>.json`), the aggregate
  `baseline.json`, and `BASELINE_SUMMARY.md`.

## Workloads and pairs

| Workload | Source (read-only) | Pairs |
|---|---|---|
| `WL-NUM-HOTPOLY` | `benchmarks/HotPolyBenchmark.lean` | `backend-hybrid`, `backend-lnir`, `optimize-pipeline` |
| `WL-HASH-XXH64` | `benchmarks/Wave3Dogfood/Xxh64Slice.lean` | `csimp-stock` |
| `WL-CODEC-JSONTAPE` | `benchmarks/Wave3Dogfood/JsonTape.lean` | `csimp-stock` |
| `WL-UI-SDF` | `benchmarks/Wave3Dogfood/SdfLayout.lean` | `csimp-stock` |
| `WL-CRYPTO-SIPROUND` | `verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean` | `backend-hybrid`, `backend-lnir`, `optimize-pipeline` |

Pair kinds:

- **`csimp-stock`** — stock Lean `lean -> C -> leanc -O3` with every
  `@[csimp] theorem` attribute stripped (reference) versus the unchanged source
  (optimized kernel). Both are compiled from temp copies; the original file is
  untouched.
- **`backend`** — `lean-native build-exe --backend=lake-llvm` (stock reference)
  versus `--backend=hybrid` (LNIR0 -> LLVMAst) or `--backend=lnir` (zero-EmitC,
  which fails closed with a nonzero exit when a declaration cannot lower
  natively; such a pair is recorded as `applicable: false` with the error text).
- **`optimize`** — the real `lean-native optimize --out-dir <tmp>/opt --runs N`
  CLI, whose JSON receipt is embedded under `optimize_cli` / `optimize_receipt`,
  plus an interleaved rebuild of the same `-O2` lake-llvm (lto off) vs
  hybrid (lto thin) binaries so the raw samples are retained.

The `WL-CRYPTO-SIPROUND` harness is the verbatim `SipRound.lean` concatenated in
the temp work directory with the pinned loop from `SIPROUND_HARNESS_SUFFIX` in
`run_bench.py` (no edits to the source file).

## Measurement protocol (Wave 3 / G4 gate)

1. One warm-up pair (ref, opt), excluded from medians.
2. `N` interleaved A/A control pairs (ref, ref), alternating order.
3. `N` alternating A/B pairs (even rounds ref first, odd rounds opt first).

Every binary execution is timed and its stdout parsed fail-closed as
`<work_units> <error_count> <digest>`. Medians are exact `xs[len(xs)//2]` after
sorting, mirroring `LeanNative.Driver.Optimize.medianNat`. The gate holds when:

- `N >= 11` in both pair sets and every run exited 0 with valid stdout,
- `error_count == 0` and every observation matched `work_units` and `digest`,
- `ab_gain_permille > 0` and `ab_gain_permille >= 2 * aa_spread_permille`.

`evidence_quality` is `promotion_grade` only when `N >= 11` and the pinned input
paths are clean in git; otherwise `exploratory`.

Recorded alongside timing: compile wall time, peak RSS (`/usr/bin/time -f %M`),
binary size, emitted text size (C or LLVM IR), `lean-native fast-check --json`
validator time, and the backend receipts where applicable.

## Reproduction

```sh
# 1. Build lean-native (same toolchain pin as the repo: leanprover/lean4:v4.36.0)
timeout 300 env LEAN_NUM_THREADS=4 SANDBOXED_ALLOW_RAW_LAKE=1 turbo-lean build

# 2. Unit checks (math helpers, gate, stdout parser, workloads, toolchain)
python3 benchmarks/lab/run_bench.py --self-test

# 3. Baseline suite (5 workloads, 9 pairs, N = 11)
python3 benchmarks/lab/run_bench.py --suite baseline --runs 11

# Other entry points
python3 benchmarks/lab/run_bench.py --suite quick --runs 3
python3 benchmarks/lab/run_bench.py --suite single --workload WL-NUM-HOTPOLY --runs 11
```

Options: `--work-dir` (default `/tmp/benchlab-work`), `--out-dir` (default
`benchmarks/lab/results`), `--workloads`, `--lean-native`.

Benchmark child processes are pinned to the first allowed CPU with `taskset -c`
(set `BENCHLAB_NO_PIN=1` to disable) to remove scheduler-migration noise on
short kernels; the chosen CPU is recorded as `environment.bench_pin_cpu`.
Because `HotPolyBenchmark` runs in ~5 ms, its backend/optimize pairs sit close
to the `gain >= 2 * spread` gate and can flip across runs; the raw samples are
committed so this can be re-evaluated without trusting a single verdict.

A single exiting nonzero from `lean-native fast-check --json` or any failed
build/pair is reported in the JSON; the process exit code is 0 only when every
pair's gate passes.

## Record schema (`lean-native.benchmark_result.v1`)

Each `results/<WORKLOAD>.<PAIR>.json` carries: schema/suite/runs identifiers,
workload id/name/source path + sha256, pair kind/description, `applicable`,
`gate_passed`, `evidence_quality`, `tree_clean`, git HEAD, `harness_sha256`,
`reproduction_command`, public hardware and toolchain class (CPU model, arch,
kernel, cores, Lean/leanc/clang/lean-native versions + binary sha256; no machine
IDs, IPs or tokens), ref/opt descriptors, compile ms, A/A and A/B medians,
spread/gain permille, speedup, RSS, code size, `cert_check_ms` (`null` when no
per-workload certificates were emitted), `validator_smoke_ms` (synthetic
`lean-native fast-check --json` smoke timing), `correctness`, `raw_samples`, and
`gate`. For `optimize` pairs, `gate_passed` requires both the independent
interleaved A/A + A/B gate and `optimize_receipt.gate_passed` (downgrading
`evidence_quality` to `exploratory` when the `lean-native optimize` receipt gate
failed). Inapplicable pairs (e.g. `lnir` fail-closed or `optimize`
`not_benchmarked`) record `reason`, `stage`, and `opt_backend_error` /
`ref_backend_error`; they are never counted as passes.

## Baseline snapshot

`results/BASELINE_SUMMARY.md` is the rendered table for the committed run. At
git HEAD `15c3f5c`, AMD EPYC (x86_64, 16 logical cores), benchmark children
pinned to CPU 0, `N = 11`:

| Pair | Gain (‰) | A/A spread (‰) | Speedup | Gate |
|---|---:|---:|---:|---|
| `WL-HASH-XXH64` / `csimp-stock` | 427 | 14 | 1.747x | pass |
| `WL-CODEC-JSONTAPE` / `csimp-stock` | 221 | 3 | 1.285x | pass |
| `WL-UI-SDF` / `csimp-stock` | 409 | 0 | 1.694x | pass |
| `WL-NUM-HOTPOLY` / `backend-hybrid` | 29 | 6 | 1.03x | pass |
| `WL-NUM-HOTPOLY` / `optimize-pipeline` | 12 | 6 | 1.013x | fail (`optimize_cli` gate failed, `exploratory`) |
| `WL-CRYPTO-SIPROUND` / `backend-hybrid` | 0 | 9 | 0.997x | fail |

`backend-lnir` failed closed on both workloads (`l_main___boxed` and
`l_rotl32Chacha___boxed` cannot lower natively), and `optimize` reported
`not_benchmarked: no fast-checked changed scalar cone` on SipRound. Earlier
unpinned runs of the same suite saw the two ~5 ms `WL-NUM-HOTPOLY` rows flip
across the `gain >= 2 * spread` boundary (e.g. backend-hybrid 51‰/24‰ pass then
0‰/83‰ fail), so treat their verdicts as noise-sensitive at `N = 11`; the
committed raw samples and `optimize` receipt let anyone re-derive the gate.
