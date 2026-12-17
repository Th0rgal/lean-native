# `lean-native` Reproducible Benchmark Laboratory (`G4`)

This document specifies the performance measurement methodology, workload taxonomy, statistical acceptance policy, and evidence format used across `lean-native`.

---

## 1. Measurement Principles

1. **Semantic Invariance First**: Every benchmark binary in `benchmarks/lab/` prints 3 fields `<work_units> <error_count> <digest_u64>` (note: the existing CLI parser in `LeanNative/Driver/Optimize.lean:180-183` also accepts legacy 2-field `<work_units> <error_count>` stdout by setting `digest = 0`, so 3-field stdout is mandatory whenever non-zero output digest checking is required). Any run with `error_count != 0` or a mismatched `work_units` or `digest_u64` between reference and candidate fails closed immediately; speedups obtained by altering workload semantics are invalid.
2. **Separate Metric Dimensions**: Never collapse compiler and runtime performance into one number. Every benchmark record (`lean-native.benchmark_result.v1`) measures separately:
   - **Compilation time** (`compile_ref_ms`, `compile_opt_ms`)
   - **Generated program runtime** (`ab_ref_median_ns`, `ab_opt_median_ns`, `ab_gain_permille`, `speedup_ratio`)
   - **A/A control noise** (`aa_ref1_median_ns`, `aa_ref2_median_ns`, `aa_spread_permille`)
   - **Peak resident memory** (`peak_rss_ref_kb`, `peak_rss_opt_kb`)
   - **Artifact / code size** (`code_size_ref_bytes`, `code_size_opt_bytes`)
   - **Verification / certificate-checking overhead** (`cert_check_ms`)
3. **Interleaved A/A + A/B Protocol (`benchmarkGate`)**:
   To control thermal drift, turbo boost transients, and background OS jitter:
   - Run **1 warmup pair** (`ref`, `opt`) discarded from statistics.
   - Run **`N >= 11` interleaved A/A control pairs** (`ref_1`, `ref_2`) to measure empirical floor noise (using integer floor division and `medianNat` `sorted[n / 2]`: exact middle for odd `N`, upper middle for even `N`, matching `LeanNative/Driver/Optimize.lean:163-167, 809-817` and `registry/validate_registry.py`):
     `aa_spread_permille = |median(ref_1) - median(ref_2)| * 1000 // max(1, min(median(ref_1), median(ref_2)))`.
   - Run **`N >= 11` alternating A/B pairs** (`(ref, opt)` on even rounds, `(opt, ref)` on odd rounds):
     `ab_gain_permille = (median(ref) - median(opt)) * 1000 // max(1, median(ref))` when `median(opt) < median(ref)` (clamped to `0` otherwise).
   - **Promotion Statistical Gate** (`LeanNative/Driver/Optimize.lean:benchmarkGate`):
     - `runs >= 11`, `aa_pairs >= 11`, `ab_pairs >= 11`
     - `error_count == 0`, `work_units_matched == true`, `digests_matched == true`
     - `ab_gain_permille > 0` and **`ab_gain_permille >= 2 * aa_spread_permille`**.
4. **Parallel Schedule Protocol (`G10`, proposed)**:
   Data-parallel and schedule-synthesis candidates are measured with the same `N >= 11` interleaved protocol plus a **worker-count sweep** `W = 1..16` (or up to `hardware_concurrency` when smaller) and an **input-size scaling protocol** (for example `n in {1024, 65536, 4194304}` for `WL-PAR-SUMSQ`):
   - For each `(W, n)` cell, run `N >= 11` interleaved A/A and A/B pairs against the sequential `LNIR0` reference with identical `work_units` and `digest`; report cell medians, `aa_spread_permille`, and gain separately (never averaged across cells into one score).
   - Partitions and machine occupancy differ across hosts: record the physical/logical core count and the exact `W` per record, and never treat a result at one `W` as evidence for another.
   - **Automatic sequential fallback** is part of the contract, not a failure: record the input-size or `W` threshold below which the compiler emits sequential `LNIR0`, and a fallback receipt proving identical `work_units`/`digest` when a schedule is rejected or unprofitable.
   - Nested parallel regions (`TASK-G10-003`) must be measured with `W_inner` and `W_outer` recorded; results with oversubscription are not promotion-grade.

5. **Exploratory vs. Promotion-Grade Evidence**:
   - `promotion_grade`: `N >= 11` interleaved trials on a clean pinned git revision with raw per-trial nanosecond samples retained in JSON.
   - `exploratory`: `< 11` trials, dirty working tree, or micro-probes used during candidate discovery (never sufficient for production promotion).

---

## 2. Workload Suite & Baselines

Workloads are registered in `registry/workloads/*.json` (`lean-native.workload.v1`) and executed by `benchmarks/lab/run_bench.py` *(active `M1` Benchmark Lab track in `ROADMAP.md` Section 1)*:

| Workload ID | Category | Source | What It Exercises |
| :--- | :--- | :--- | :--- |
| `WL-NUM-HOTPOLY` | Numerical / bitwise scalar | `benchmarks/HotPolyBenchmark.lean` | Tight 64-bit polynomial / bitwise loop (`lean-native optimize` + `--backend=lnir` vs. stock `leanc`). |
| `WL-HASH-XXH64` | Systems hashing | `benchmarks/Wave3Dogfood/Xxh64Slice.lean` | `LeanSys.Hash.xxh64Slice` 32-byte block loop & `ByteArray.uget` proof-indexed loads (`1.98x` `@[csimp]`). |
| `WL-CODEC-JSONTAPE` | Parsing & SWAR | `benchmarks/Wave3Dogfood/JsonTape.lean` | `LeanSys.Codec.JsonTape` 8-byte SWAR quoted-string scanner over 40 x 256 JSON-RPC objects (`1.38x` `@[csimp]`). |
| `WL-UI-SDF` | Graphics / fixed-point math | `benchmarks/Wave3Dogfood/SdfLayout.lean` | `LeanUI.Vulkan.sdfRoundedRect16` rasterization + exact Newton `isqrt` fast path (`1.61x` `@[csimp]`). |
| `WL-CRYPTO-SIPROUND` | Crypto ARX + boxed ABI | `verification/c2-lake-packages/C2CryptoSipHash/.../SipRound.lean` | Unconditional `Lean.Expr -> LNIR0 -> LLVM -> x86-64` scalar `sipRoundV1` plus conditional `ObjShims`-parameterized boxed `sipRoundV1Boxed` (`L2` until Wave Next-3 lands). |
| `WL-COMPILER-PPMODULE` | Compiler throughput | `LeanNative/Backend/LLVMAst/PP.lean` | Multi-function `LLVMModule` serialization throughput and allocation pressure (`LN-G8-02`, queued behind Wave Next-2). |
| `WL-ALLOC-RC` *(open `LN-G4-07`)* | Allocation & Perceus RC | `benchmarks/workloads/AllocRcBench.lean` | Tree rebuild vs. in-place `reset`/`reuse`, shared-alias fanout, and higher-order closure pipelines. |
| `WL-PAR-SUMSQ` *(proposed `G10`)* | Parallel reduction / schedule | `benchmarks/lab/workloads.json` (planned) | Associative `UInt64` sum-of-squares loop used for the `W = 1..16` worker sweep, input-size scaling, and sequential fallback receipts (`registry/workloads/WL-PAR-SUMSQ.json`, [`ADR-0004`](DECISIONS/ADR-0004-semantic-dataflow-and-schedule-synthesis.md)). |

### Pinned Comparison Baselines
- `stock_leanc_O3`: Stock Lean 4.36.0 `lean -> C -> leanc -O3` (note: `lean-native optimize` currently invokes `--backend=lake-llvm` at `-O2` vs. `--backend=hybrid` at `-O2 + ThinLTO`, whereas `benchmarks/lab/` measures explicit matched-flag `-O3` and matched-flag candidate-vs-reference pairs).
- `lean_native_lnir`: Pure verified `LCNF -> LNIR0 -> LLVMAst -> clang` (`--backend=lnir`, zero stock `EmitC` fallback).
- `lean_native_hybrid`: Native `LNIR0` call-cone with stock fallback (`--backend=hybrid`).
- `candidate_vs_ref`: Direct A/B comparison of a proposed optimization or `@[csimp]` replacement against the unoptimized reference on identical flags and hardware.

---

## 3. Environment Capture & Privacy Hygiene

Every JSON result file under `benchmarks/lab/results/` records public, reproducible hardware and toolchain metadata:
- `git_revision` (exact 40-character SHA)
- CPU model name, architecture (`x86_64` / `aarch64`), logical core count
- OS kernel release, `lean --version`, `clang --version`
- Exact `reproduction_command` and raw per-round A/A and A/B nanosecond arrays

Private hostnames, internal cloud machine IDs, IP addresses, and credentials must **never** appear in committed benchmark artifacts.

---

## 4. Reproducing Benchmarks Locally

```bash
# 1. Validate registry benchmark schemas & recomputed spread/gate rules (on main)
python3 registry/validate_registry.py --self-test

# 2. Reproduce Wave 3 dogfood @[csimp] benchmarks directly (on main)
lean --run benchmarks/Wave3Dogfood/Runner.lean /tmp/wave3-dogfood 11

# 3. Run offline lean-native optimize A/A + A/B gate on HotPoly (on main)
./.lake/build/bin/lean-native optimize benchmarks/HotPolyBenchmark.lean --out-dir /tmp/ln-opt --runs 11

# 4. Validate & run the M1 Benchmark Lab suite (once active M1 benchmarks/lab/ track merges)
python3 benchmarks/lab/run_bench.py --self-test
python3 benchmarks/lab/run_bench.py --suite baseline --runs 11
```
