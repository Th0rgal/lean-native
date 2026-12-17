#!/usr/bin/env python3
"""Reproducible Benchmark Laboratory & Baseline Suite (G4 + M1).

Measures pinned benchmark workloads on this machine without touching any source
outside ``benchmarks/lab/**``: every build artifact and every generated harness
is written to a scratch directory (default ``/tmp/benchlab-work``).

Comparison pairs
----------------
* ``csimp_stock``: stock Lean (``lean -> C -> leanc -O3``) reference with every
  ``@[csimp] theorem`` attribute stripped versus the optimized kernel left
  unchanged (Wave3Dogfood kernels).
* ``backend``: stock Lean codepath through ``lean-native build-exe
  --backend=lake-llvm`` versus ``lean-native build-exe --backend=hybrid`` (and
  ``--backend=lnir``, which fails closed on declarations it cannot lower).
* ``optimize``: ``lean-native optimize --runs N`` (its extra ``certs/`` receipt
  is embedded), with interleaved raw samples captured by rebuilding the same
  ``-O2`` lake-llvm (lto off) vs hybrid (lto thin) binaries in Python.

Protocol (Wave 3 / G4 acceptance gate)
--------------------------------------
1 warm-up pair (ref, opt), then ``N`` interleaved A/A control pairs (ref, ref)
and ``N`` alternating A/B pairs (even rounds ref first, odd rounds opt first).
Medians are exact lower/upper middle values (``xs[len(xs)//2]`` after sort,
matching ``LeanNative.Driver.Optimize.medianNat``). The gate holds when
``N >= 11`` for both pair sets, ``error_count == 0``, every run matched
``work_units`` and ``digest``, ``ab_gain_permille > 0`` and
``ab_gain_permille >= 2 * aa_spread_permille``.

``evidence_quality`` is ``"promotion_grade"`` only when ``N >= 11`` and the
pinned tree is clean (no modifications to the workload sources or the compiler
sources); otherwise it is ``"exploratory"``.

Usage
-----
    python3 benchmarks/lab/run_bench.py --self-test
    python3 benchmarks/lab/run_bench.py --suite baseline --runs 11
    python3 benchmarks/lab/run_bench.py --suite quick
    python3 benchmarks/lab/run_bench.py --suite single --workload WL-NUM-HOTPOLY --runs 11

Python 3.11+ standard library only.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import json
import math
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Iterable, Sequence

SCHEMA_VERSION = "lean-native.benchmark_result.v1"
WORKLOADS_SCHEMA_VERSION = "lean-native.benchmark_lab.workloads.v1"
DEFAULT_WORK_DIR = "/tmp/benchlab-work"
DEFAULT_OUT_DIR = "benchmarks/lab/results"
MIN_PROMOTION_RUNS = 11

REPO_ROOT = Path(__file__).resolve().parents[2]

# Inputs whose git status must be clean for promotion-grade evidence. The lab
# outputs themselves (benchmarks/lab/**) are new/untracked during a baseline
# run and are deliberately excluded.
CLEAN_TREE_PATHS = [
    "benchmarks/HotPolyBenchmark.lean",
    "benchmarks/Wave3Dogfood",
    "verification/c2-lake-packages/C2CryptoSipHash",
    "LeanNative",
    "runtime",
    "lakefile.lean",
    "lean-manifest.json",
    "lake-manifest.json",
    "lean-toolchain",
]

# Pinned harness appended to verification/.../SipRound.lean. It exercises the
# verbatim SipRound kernels plus the Mac.lean SipHash/ChaCha compositions and
# prints "<work_units> <error_count> <digest>" over 2,000,000 iterations.
SIPROUND_HARNESS_SUFFIX = """
-- BEGIN benchmarks/lab pinned SipRound harness (no SipRound.lean edits) --
def sipCompressWord (k0 k1 msg : UInt64) : UInt64 :=
  let v0 := k0 ^^^ 0x736F6D6570736575
  let v1 := (k1 ^^^ 0x646F72616E646F6D) ^^^ msg
  let r1v0 := sipRoundV0 v0 v1
  let r1v1 := sipRoundV1 v0 v1
  let r2v0 := sipRoundV0 (r1v0 ^^^ msg) (r1v1 ^^^ 0xFF)
  let r2v1 := sipRoundV1 (r1v0 ^^^ msg) (r1v1 ^^^ 0xFF)
  r2v0 ^^^ r2v1

def chachaQuarterFold (a b c d : UInt32) : UInt64 :=
  let a1 := a + b
  let d1 := rotl32Chacha (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := rotl32Chacha (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := rotl32Chacha (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotl32Chacha (b1 ^^^ c2) 7
  ((a2 ^^^ c2).toUInt64 <<< 32) ||| (b2 ^^^ d2).toUInt64

def runSipLoop : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let m := acc ^^^ n.toUInt64
    let s := sipCompressWord 0x0706050403020100 0x0F0E0D0C0B0A0908 m
    let lo := m.toUInt32
    let hi := (m >>> 32).toUInt32
    let c := chachaQuarterFold lo hi (lo ^^^ 0x61707865) (hi ^^^ 0x3320646E)
    runSipLoop n (acc ^^^ s ^^^ c)

def main : IO Unit := do
  let iters : Nat := 2000000
  let digest := runSipLoop iters 1
  let errCount : Nat := if digest == 0 then 1 else 0
  IO.println s!"{iters} {errCount} {digest}"
-- END benchmarks/lab pinned SipRound harness --
"""


class BenchError(RuntimeError):
    """Raised when a benchmark step fails in a way that must not be hidden."""


# ---------------------------------------------------------------------------
# Small pure helpers (unit-tested by --self-test)
# ---------------------------------------------------------------------------

def median_nat(xs: Sequence[int]) -> int:
    """Exact ``medianNat`` from ``LeanNative.Driver.Optimize``: sort, take ``xs[len(xs)//2]``."""
    if not xs:
        return 0
    ordered = sorted(xs)
    return int(ordered[len(ordered) // 2])


def abs_diff(a: int, b: int) -> int:
    return a - b if a >= b else b - a


def aa_spread_permille(aa1: int, aa2: int) -> int:
    """Exact ``aaSpreadPermille`` from LeanNative.Driver.Optimize (lines 811-813).

    ``aaBase = max 1 (min aa1Med aa2Med); spread = (abs aa1Med aa2Med * 1000) / aaBase``
    with integer floor division — asymmetric, so the smaller median is the denominator.
    """
    aa_base = max(1, min(aa1, aa2))
    return abs_diff(aa1, aa2) * 1000 // aa_base


def ab_gain_permille(ab_ref: int, ab_opt: int) -> int:
    if ab_ref > ab_opt:
        return (ab_ref - ab_opt) * 1000 // max(1, ab_ref)
    return 0


def speedup_ratio(ab_ref: int, ab_opt: int) -> float | None:
    if ab_opt <= 0:
        return None
    return round(ab_ref / ab_opt, 3)


def parse_bench_stdout(stdout: str, returncode: int = 0) -> tuple[int, int, int, int]:
    """Parse ``"<work_units> <error_count> <digest>"``, failing closed.

    Returns ``(work_units, error_count, digest, total_errors_extra)`` where
    ``total_errors_extra`` is 1 when the process exited non-zero or the output
    was malformed. Mirrors ``Wave3Dogfood.Runner.parseBenchStdout``: tokens must
    be strict ASCII decimal digits ``[0-9]+`` within ``UInt64`` bounds.
    """
    tokens = stdout.strip().split()
    if len(tokens) != 3 or not all(re.fullmatch(r"[0-9]+", t) for t in tokens):
        return 0, 1, 0, 1
    if any(len(t.lstrip("0")) > 20 for t in tokens):
        return 0, 1, 0, 1
    try:
        w, e, d = (int(t) for t in tokens)
    except ValueError:
        return 0, 1, 0, 1
    u64_max = (1 << 64) - 1
    if w > u64_max or e > u64_max or d > u64_max:
        return 0, 1, 0, 1
    extra = 0 if returncode == 0 else 1
    return w, e, d, extra


def gate_decision(
    runs: int,
    aa_pair_count: int,
    ab_sample_count: int,
    error_count: int,
    work_units_matched: bool,
    digests_matched: bool,
    ab_gain: int,
    aa_spread: int,
) -> dict[str, Any]:
    """Wave 3 / G4 benchmark gate, mirroring ``LeanNative.Driver.Optimize.benchmarkGate``."""
    runs_ok = runs >= MIN_PROMOTION_RUNS and aa_pair_count >= MIN_PROMOTION_RUNS and ab_sample_count >= MIN_PROMOTION_RUNS
    beats = (
        error_count == 0
        and work_units_matched
        and digests_matched
        and ab_gain > 0
        and ab_gain >= 2 * aa_spread
    )
    if not runs_ok:
        reason = f"runs {runs} < {MIN_PROMOTION_RUNS}"
    elif error_count != 0:
        reason = f"error_count {error_count} != 0"
    elif not work_units_matched:
        reason = "work_units mismatch"
    elif not digests_matched:
        reason = "digest mismatch"
    elif ab_gain == 0:
        reason = "ab_gain_permille = 0"
    elif ab_gain < 2 * aa_spread:
        reason = f"ab_gain_permille {ab_gain} < 2 * aa_spread_permille {aa_spread}"
    else:
        reason = "ok"
    return {
        "runs_ok": runs_ok,
        "beats_control_2x": beats,
        "passed": runs_ok and beats,
        "reason": reason,
    }


def strip_csimp(source: str) -> str:
    """Remove ``@[csimp]`` attributes from theorem lines (same transform as Wave3Dogfood Runner)."""
    out = []
    for line in source.split("\n"):
        if line.startswith("@[csimp] theorem"):
            line = line[len("@[csimp]"):].lstrip()
        out.append(line)
    return "\n".join(out)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def validate_result_record(record: dict[str, Any]) -> list[str]:
    """Return a list of schema problems for one benchmark result record (empty == valid)."""
    problems: list[str] = []
    if record.get("schema_version") != SCHEMA_VERSION:
        problems.append("schema_version mismatch")
    for key in (
        "workload_id",
        "pair_id",
        "pair_kind",
        "runs",
        "evidence_quality",
        "gate_passed",
        "harness_sha256",
        "reproduction_command",
    ):
        if key not in record:
            problems.append(f"missing {key}")
    if not isinstance(record.get("runs"), int):
        problems.append("runs must be int")
    if record.get("evidence_quality") not in ("promotion_grade", "exploratory"):
        problems.append("evidence_quality must be promotion_grade or exploratory")
    applicable = record.get("applicable", True)
    if applicable:
        for key in (
            "compile_ref_ms",
            "compile_opt_ms",
            "aa_ref1_median_ns",
            "aa_ref2_median_ns",
            "aa_spread_permille",
            "ab_ref_median_ns",
            "ab_opt_median_ns",
            "ab_gain_permille",
            "speedup_ratio",
            "peak_rss_ref_kb",
            "peak_rss_opt_kb",
            "code_size_ref_bytes",
            "code_size_opt_bytes",
            "cert_check_ms",
            "validator_smoke_ms",
        ):
            if key not in record:
                problems.append(f"missing {key}")
        corr = record.get("correctness")
        if not isinstance(corr, dict):
            problems.append("missing correctness object")
        else:
            for key in ("error_count", "work_units_matched", "digests_matched", "digest_u64"):
                if key not in corr:
                    problems.append(f"missing correctness.{key}")
        raw = record.get("raw_samples")
        if not isinstance(raw, dict):
            problems.append("missing raw_samples object")
        else:
            for key in ("aa_pairs_ns", "ab_pairs_ns"):
                if not isinstance(raw.get(key), list):
                    problems.append(f"missing raw_samples.{key}")
    return problems


# ---------------------------------------------------------------------------
# Process / environment helpers
# ---------------------------------------------------------------------------

def run_cmd(
    argv: Sequence[str],
    *,
    cwd: Path | str | None = None,
    env: dict[str, str] | None = None,
    timeout: float | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run a command capturing text output; never raises on a nonzero exit code."""
    return subprocess.run(
        list(argv),
        cwd=str(cwd) if cwd is not None else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def run_cmd_checked(
    argv: Sequence[str],
    *,
    cwd: Path | str | None = None,
    env: dict[str, str] | None = None,
    timeout: float | None = None,
    what: str = "",
) -> subprocess.CompletedProcess[str]:
    proc = run_cmd(argv, cwd=cwd, env=env, timeout=timeout)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()
        raise BenchError(f"{what or argv[0]} failed (exit {proc.returncode}): {detail[:2000]}")
    return proc


def tool_version(argv: Sequence[str], cwd: Path | str | None = None, env: dict[str, str] | None = None) -> str:
    try:
        proc = run_cmd(argv, cwd=cwd, env=env, timeout=30)
        text = (proc.stdout or proc.stderr or "").strip()
        return text.splitlines()[0] if text else ""
    except (OSError, subprocess.TimeoutExpired):
        return ""


def read_text_if_exists(path: Path) -> str | None:
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None


def collect_environment(repo_root: Path, lean_native: Path) -> dict[str, Any]:
    """Public hardware/software class only (no private machine IDs, IPs or tokens)."""
    cpu_model = ""
    try:
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
            if line.lower().startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass

    governor = read_text_if_exists(Path("/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor"))
    mem_total_kb = None
    try:
        for line in Path("/proc/meminfo").read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("MemTotal:"):
                mem_total_kb = int(line.split()[1])
                break
    except (OSError, ValueError, IndexError):
        pass

    # Tool versions. `lean`/`leanc` are resolved in the repository root so the
    # elan shim honours the repo `lean-toolchain` (v4.36.0).
    lean_version = tool_version(["lean", "--version"], cwd=repo_root)
    leanc_version = tool_version(["leanc", "--version"], cwd=repo_root)
    sysroot_proc = run_cmd(["lean", "--print-prefix"], cwd=repo_root, timeout=30)
    lean_sysroot = sysroot_proc.stdout.strip() if sysroot_proc.returncode == 0 else ""
    bundled_clang = Path(lean_sysroot) / "bin" / "clang"
    clang_version = tool_version([str(bundled_clang), "--version"]) if bundled_clang.exists() else tool_version(["clang", "--version"])
    lean_native_version = tool_version([str(lean_native), "--version"])

    return {
        "cpu_model": cpu_model,
        "arch": platform.machine(),
        "os": platform.system(),
        "kernel": platform.release(),
        "core_count": os.cpu_count(),
        "governor": governor.strip() if governor else None,
        "mem_total_kb": mem_total_kb,
        "python_version": platform.python_version(),
        "lean_version": lean_version,
        "lean_toolchain_pin": read_text_if_exists(repo_root / "lean-toolchain").strip() if (repo_root / "lean-toolchain").exists() else None,
        "leanc_version": leanc_version,
        "clang_version": clang_version,
        "lean_sysroot_present": bool(lean_sysroot) and Path(lean_sysroot).exists(),
        "lean_native_version": lean_native_version,
        "lean_native_binary_sha256": sha256_file(lean_native) if lean_native.exists() else None,
    }


def git_clean_tree(repo_root: Path) -> tuple[bool, str]:
    """True when no pinned input path has tracked modifications or untracked files."""
    try:
        proc = run_cmd(["git", "status", "--porcelain", "--", *CLEAN_TREE_PATHS], cwd=repo_root, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return False, "git status unavailable"
    if proc.returncode != 0:
        return False, (proc.stderr or "git status failed").strip()[:500]
    dirty = [(line[3:] if len(line) > 3 else line) for line in proc.stdout.splitlines() if line.strip()]
    if dirty:
        return False, "dirty pinned paths: " + ", ".join(dirty[:10])
    return True, "clean"


def git_head(repo_root: Path) -> str:
    proc = run_cmd(["git", "rev-parse", "HEAD"], cwd=repo_root, timeout=30)
    return proc.stdout.strip() if proc.returncode == 0 else ""


# ---------------------------------------------------------------------------
# Measurement primitives
# ---------------------------------------------------------------------------

def pick_cpu() -> str | None:
    """Pick one CPU from this process's allowed set and pin benchmark children to it.

    Pinning removes scheduler migration noise on short (~5 ms) kernels; when
    ``taskset`` is unavailable or ``BENCHLAB_NO_PIN=1`` is set, runs unpinned.
    """
    if os.environ.get("BENCHLAB_NO_PIN") == "1" or shutil.which("taskset") is None:
        return None
    try:
        allowed = sorted(os.sched_getaffinity(0))
    except OSError:
        return None
    return str(allowed[0]) if allowed else None


def _pin_prefix(pin_cpu: str | None) -> list[str]:
    return ["taskset", "-c", pin_cpu] if pin_cpu else []


def timed_run_binary(bin_path: Path, pin_cpu: str | None = None) -> dict[str, Any]:
    """Time one execution of a benchmark binary and parse its stdout."""
    t0 = time.perf_counter_ns()
    proc = run_cmd(_pin_prefix(pin_cpu) + [str(bin_path)], timeout=600)
    t1 = time.perf_counter_ns()
    wu, err, digest, extra = parse_bench_stdout(proc.stdout or "", proc.returncode)
    return {
        "elapsed_ns": t1 - t0,
        "work_units": wu,
        "error_count": err,
        "digest": digest,
        "exit_error": extra,
        "returncode": proc.returncode,
        "stderr": (proc.stderr or "")[:500],
    }


def measure_peak_rss_kb(bin_path: Path, pin_cpu: str | None = None) -> int | None:
    """Peak RSS of one child execution via ``/usr/bin/time -f %M`` (KiB)."""
    time_bin = Path("/usr/bin/time")
    if not time_bin.exists():
        return None
    proc = run_cmd(_pin_prefix(pin_cpu) + [str(time_bin), "-f", "%M", str(bin_path)], timeout=600)
    for line in reversed((proc.stderr or "").splitlines()):
        line = line.strip()
        if line.isdigit():
            return int(line)
    return None


def interleaved_benchmark(ref_bin: Path, opt_bin: Path, runs: int, pin_cpu: str | None = None) -> dict[str, Any]:
    """Warmup, then ``runs`` A/A control pairs and ``runs`` alternating A/B pairs.

    Returns raw pairs plus parsed correctness observation across every run.
    """
    # Warm-up pair (excluded from medians).
    warm_ref = timed_run_binary(ref_bin, pin_cpu)
    warm_opt = timed_run_binary(opt_bin, pin_cpu)

    aa_pairs: list[list[int]] = []
    ab_pairs: list[list[int]] = []
    errors = warm_ref["error_count"] + warm_ref["exit_error"] + warm_opt["error_count"] + warm_opt["exit_error"]
    observations: list[tuple[int, int]] = [(warm_ref["work_units"], warm_ref["digest"]), (warm_opt["work_units"], warm_opt["digest"])]
    stderr_notes: list[str] = []

    for _ in range(runs):
        r1 = timed_run_binary(ref_bin, pin_cpu)
        r2 = timed_run_binary(ref_bin, pin_cpu)
        mismatch = 0 if (r1["work_units"] == r2["work_units"] and r1["digest"] == r2["digest"]) else 1
        errors += r1["error_count"] + r1["exit_error"] + r2["error_count"] + r2["exit_error"] + mismatch
        aa_pairs.append([r1["elapsed_ns"], r2["elapsed_ns"]])
        observations.extend([(r1["work_units"], r1["digest"]), (r2["work_units"], r2["digest"])])
        for r in (r1, r2):
            if r["stderr"]:
                stderr_notes.append(r["stderr"])

    for round_idx in range(runs):
        if round_idx % 2 == 0:
            rr = timed_run_binary(ref_bin, pin_cpu)
            ro = timed_run_binary(opt_bin, pin_cpu)
        else:
            ro = timed_run_binary(opt_bin, pin_cpu)
            rr = timed_run_binary(ref_bin, pin_cpu)
        errors += rr["error_count"] + rr["exit_error"] + ro["error_count"] + ro["exit_error"]
        ab_pairs.append([rr["elapsed_ns"], ro["elapsed_ns"]])
        observations.extend([(rr["work_units"], rr["digest"]), (ro["work_units"], ro["digest"])])
        for r in (rr, ro):
            if r["stderr"]:
                stderr_notes.append(r["stderr"])

    w0, d0 = observations[0] if observations else (0, 0)
    work_units_matched = bool(observations) and all(w == w0 for w, _ in observations)
    digests_matched = bool(observations) and all(d == d0 for _, d in observations)

    aa1_samples = [p[0] for p in aa_pairs]
    aa2_samples = [p[1] for p in aa_pairs]
    ab_ref_samples = [p[0] for p in ab_pairs]
    ab_opt_samples = [p[1] for p in ab_pairs]

    aa1 = median_nat(aa1_samples)
    aa2 = median_nat(aa2_samples)
    aa_spread = aa_spread_permille(aa1, aa2)
    ab_ref = median_nat(ab_ref_samples)
    ab_opt = median_nat(ab_opt_samples)
    gain = ab_gain_permille(ab_ref, ab_opt)
    gate = gate_decision(
        runs=runs,
        aa_pair_count=len(aa_pairs),
        ab_sample_count=len(ab_pairs),
        error_count=errors,
        work_units_matched=work_units_matched,
        digests_matched=digests_matched,
        ab_gain=gain,
        aa_spread=aa_spread,
    )

    return {
        "aa_ref1_median_ns": aa1,
        "aa_ref2_median_ns": aa2,
        "aa_spread_permille": aa_spread,
        "ab_ref_median_ns": ab_ref,
        "ab_opt_median_ns": ab_opt,
        "ab_gain_permille": gain,
        "speedup_ratio": speedup_ratio(ab_ref, ab_opt),
        "correctness": {
            "error_count": errors,
            "work_units_matched": work_units_matched,
            "digests_matched": digests_matched,
            "digest_u64": d0,
            "work_units": w0,
            "observation_count": len(observations),
        },
        "raw_samples": {
            "aa_pairs_ns": aa_pairs,
            "ab_pairs_ns": ab_pairs,
            "warmup_ns": [warm_ref["elapsed_ns"], warm_opt["elapsed_ns"]],
        },
        "gate": gate,
        "stderr_notes": stderr_notes[:5],
    }


# ---------------------------------------------------------------------------
# Compilers / builders
# ---------------------------------------------------------------------------

def make_tool_env(repo_root: Path, base: dict[str, str] | None = None) -> dict[str, str]:
    env = dict(base if base is not None else os.environ)
    env["LEAN_NUM_THREADS"] = "4"
    proc = run_cmd(["lean", "--print-prefix"], cwd=repo_root, timeout=30, env=env)
    if proc.returncode == 0 and proc.stdout.strip():
        env["LEAN_SYSROOT"] = proc.stdout.strip()
    return env


def write_toolchain_pin(directory: Path, repo_root: Path) -> None:
    """Pin the temp workdir to the repo toolchain so elan resolves the same Lean version."""
    pin = read_text_if_exists(repo_root / "lean-toolchain") or "leanprover/lean4:v4.36.0\n"
    (directory / "lean-toolchain").write_text(pin if pin.endswith("\n") else pin + "\n", encoding="utf-8")


def compile_stock_lean(work: Path, stem: str, src_name: str) -> dict[str, Any]:
    """``lean <src> -c <stem>.c && leanc -O3 -mbranches-within-32B-boundaries <stem>.c -o <bin>``."""
    c_path = work / f"{stem}.c"
    bin_path = work / stem
    t0 = time.perf_counter_ns()
    run_cmd_checked(["lean", src_name, "-c", c_path.name], cwd=work, timeout=600, what=f"lean {src_name}")
    run_cmd_checked(
        ["leanc", "-O3", "-mbranches-within-32B-boundaries", c_path.name, "-o", bin_path.name],
        cwd=work,
        timeout=600,
        what=f"leanc {stem}",
    )
    t1 = time.perf_counter_ns()
    return {
        "bin": bin_path,
        "compile_ms": round((t1 - t0) / 1_000_000, 3),
        "binary_bytes": bin_path.stat().st_size,
        "text_bytes": c_path.stat().st_size,
        "text_kind": "c",
    }


def build_lean_native_exe(
    repo_root: Path,
    lean_native: Path,
    env: dict[str, str],
    src_path: Path,
    out_bin: Path,
    *,
    backend: str,
    opt_flag: str = "-O3",
    lto: str = "off",
    keep_dir: Path | None = None,
    timeout: float = 600,
) -> dict[str, Any]:
    """Run ``lean-native build-exe`` and capture compile wall time, receipt and emitted text size."""
    out_bin.parent.mkdir(parents=True, exist_ok=True)
    # Remove stale emitted IR/binary so sizes are from this build only.
    for stale in (out_bin, Path(f"{out_bin}.lnir.ll")):
        try:
            stale.unlink()
        except FileNotFoundError:
            pass
    receipt_path = out_bin.with_suffix(out_bin.suffix + ".receipt.json")
    build_env = dict(env)
    if keep_dir is not None:
        if keep_dir.exists():
            shutil.rmtree(keep_dir)
        build_env["LEAN_NATIVE_KEEP_WORK_DIR"] = str(keep_dir)
    argv = [
        str(lean_native),
        "build-exe",
        str(src_path),
        "-o",
        str(out_bin),
        f"--backend={backend}",
        "--backend-receipt",
        str(receipt_path),
        "--opt",
        opt_flag,
        "--lto",
        lto,
    ]
    t0 = time.perf_counter_ns()
    proc = run_cmd(argv, cwd=repo_root, env=build_env, timeout=timeout)
    t1 = time.perf_counter_ns()
    compile_ms = round((t1 - t0) / 1_000_000, 3)
    receipt = None
    if receipt_path.exists():
        try:
            receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            receipt = None
    if proc.returncode != 0 and not out_bin.exists():
        return {
            "ok": False,
            "compile_ms": compile_ms,
            "returncode": proc.returncode,
            "receipt": receipt,
            "fin_mode": None,
            "error": (proc.stderr or proc.stdout or "").strip()[:2000],
            "bin": out_bin,
        }
    # A fail-closed `--backend=lnir` prints a message and exits nonzero; do not
    # mistake that for a built binary.
    if proc.returncode != 0 or not out_bin.exists():
        return {
            "ok": False,
            "compile_ms": compile_ms,
            "returncode": proc.returncode,
            "receipt": receipt,
            "fin_mode": None,
            "error": (proc.stderr or proc.stdout or "").strip()[:2000],
            "bin": out_bin,
        }
    ll_path = Path(f"{out_bin}.lnir.ll")
    text_bytes = None
    text_kind = None
    if ll_path.exists():
        text_bytes = ll_path.stat().st_size
        text_kind = "ll"
    elif keep_dir is not None and (keep_dir / "stock.c").exists():
        text_bytes = (keep_dir / "stock.c").stat().st_size
        text_kind = "c"
    return {
        "ok": True,
        "compile_ms": compile_ms,
        "returncode": proc.returncode,
        "receipt": receipt,
        "bin": out_bin,
        "binary_bytes": out_bin.stat().st_size,
        "text_bytes": text_bytes,
        "text_kind": text_kind,
        "error": None,
    }


def fast_check_ms(repo_root: Path, lean_native: Path, env: dict[str, str]) -> dict[str, Any]:
    """Time the ``lean-native fast-check --json`` validator check."""
    t0 = time.perf_counter_ns()
    proc = run_cmd([str(lean_native), "fast-check", "--json"], cwd=repo_root, env=env, timeout=120)
    t1 = time.perf_counter_ns()
    elapsed = round((t1 - t0) / 1_000_000, 3)
    passed = False
    samples = None
    try:
        parsed = json.loads((proc.stdout or "").strip().splitlines()[-1])
        passed = bool(parsed.get("passed"))
        samples = parsed.get("samples")
    except (json.JSONDecodeError, IndexError, AttributeError):
        passed = False
    return {
        "ms": elapsed,
        "passed": passed,
        "samples": samples,
        "returncode": proc.returncode,
    }


# ---------------------------------------------------------------------------
# Workload preparation
# ---------------------------------------------------------------------------

def materialize_workload(repo_root: Path, work_root: Path, workload: dict[str, Any]) -> dict[str, Any]:
    """Write the (possibly transformed) workload source(s) into a temp directory.

    Returns a dict with ``src_path`` (opt/original source in temp), ``ref_src_path``
    (csimp-stripped source when applicable), and source hashes. Nothing outside
    the temp work directory is ever written.
    """
    wl_dir = work_root / workload["id"]
    wl_dir.mkdir(parents=True, exist_ok=True)
    write_toolchain_pin(wl_dir, repo_root)
    source_path = repo_root / workload["source"]
    if not source_path.exists():
        raise BenchError(f"workload source not found: {source_path}")
    original = source_path.read_text(encoding="utf-8")
    harness = workload.get("harness", "source")

    if harness == "sipround":
        combined = original.rstrip("\n") + "\n" + SIPROUND_HARNESS_SUFFIX
        stem = "SipRoundHarness"
        opt_src = wl_dir / f"{stem}.lean"
        opt_src.write_text(combined, encoding="utf-8")
        return {
            "source_path": source_path,
            "original_sha256": sha256_text(original),
            "opt_src": opt_src,
            "opt_src_sha256": sha256_text(combined),
            "ref_src": None,
            "ref_src_sha256": None,
            "stem": stem,
            "note": "harness generated by concatenating SipRound.lean with the pinned benchmarks/lab loop (source file untouched)",
        }

    stem = source_path.stem
    opt_src = wl_dir / f"{stem}Opt.lean"
    opt_src.write_text(original, encoding="utf-8")
    ref_text = strip_csimp(original)
    ref_src = wl_dir / f"{stem}Ref.lean"
    ref_src.write_text(ref_text, encoding="utf-8")
    return {
        "source_path": source_path,
        "original_sha256": sha256_text(original),
        "opt_src": opt_src,
        "opt_src_sha256": sha256_text(original),
        "ref_src": ref_src,
        "ref_src_sha256": sha256_text(ref_text),
        "stem": stem,
        "note": None,
    }


# ---------------------------------------------------------------------------
# Pair runners
# ---------------------------------------------------------------------------

def _base_record(
    *,
    suite: str,
    runs: int,
    workload: dict[str, Any],
    pair: dict[str, Any],
    env_info: dict[str, Any],
    clean_tree: bool,
    clean_reason: str,
    head: str,
    materialized: dict[str, Any],
) -> dict[str, Any]:
    evidence = "promotion_grade" if (runs >= MIN_PROMOTION_RUNS and clean_tree) else "exploratory"
    return {
        "schema_version": SCHEMA_VERSION,
        "generated_at_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "suite": suite,
        "runs": runs,
        "workload_id": workload["id"],
        "workload_name": workload["name"],
        "source_path": workload["source"],
        "source_sha256": materialized["original_sha256"],
        "pair_id": pair["id"],
        "pair_kind": pair["kind"],
        "description": pair.get("description", ""),
        "applicable": True,
        "gate_passed": False,
        "evidence_quality": evidence,
        "tree_clean": clean_tree,
        "tree_clean_detail": clean_reason,
        "git_head": head,
        "harness_sha256": sha256_file(Path(__file__).resolve()),
        "reproduction_command": f"python3 benchmarks/lab/run_bench.py --suite single --workload {workload['id']} --runs {runs}",
        "environment": env_info,
    }


def run_csimp_pair(
    *,
    repo_root: Path,
    work_root: Path,
    lean_native: Path,
    env: dict[str, str],
    suite: str,
    runs: int,
    workload: dict[str, Any],
    pair: dict[str, Any],
    env_info: dict[str, Any],
    clean_tree: bool,
    clean_reason: str,
    head: str,
    materialized: dict[str, Any],
    pin_cpu: str | None = None,
) -> dict[str, Any]:
    record = _base_record(
        suite=suite, runs=runs, workload=workload, pair=pair, env_info=env_info,
        clean_tree=clean_tree, clean_reason=clean_reason, head=head, materialized=materialized,
    )
    record["ref"] = {"label": "stock Lean (lean -> C -> leanc -O3), @[csimp] stripped", "variant": "strip_csimp"}
    record["opt"] = {"label": "stock Lean (lean -> C -> leanc -O3), source with @[csimp]", "variant": "source"}
    record["compile_command_ref"] = "lean <Stem>Ref.lean -c <Stem>Ref.c && leanc -O3 -mbranches-within-32B-boundaries <Stem>Ref.c -o <Stem>Ref"
    record["compile_command_opt"] = "lean <Stem>Opt.lean -c <Stem>Opt.c && leanc -O3 -mbranches-within-32B-boundaries <Stem>Opt.c -o <Stem>Opt"

    wl_dir = work_root / workload["id"]
    stem = materialized["stem"]
    try:
        ref_build = compile_stock_lean(wl_dir, f"{stem}Ref", materialized["ref_src"].name)
        opt_build = compile_stock_lean(wl_dir, f"{stem}Opt", materialized["opt_src"].name)
    except (BenchError, subprocess.TimeoutExpired, OSError) as exc:
        record.update({"applicable": False, "gate_passed": False, "gate": {"passed": False, "reason": str(exc)[:1500]}, "error": str(exc)[:2000]})
        return record

    bench = interleaved_benchmark(ref_build["bin"], opt_build["bin"], runs, pin_cpu)
    rss_ref = measure_peak_rss_kb(ref_build["bin"], pin_cpu)
    rss_opt = measure_peak_rss_kb(opt_build["bin"], pin_cpu)
    fc = fast_check_ms(repo_root, lean_native, env)

    record.update({
        "compile_ref_ms": ref_build["compile_ms"],
        "compile_opt_ms": opt_build["compile_ms"],
        "aa_ref1_median_ns": bench["aa_ref1_median_ns"],
        "aa_ref2_median_ns": bench["aa_ref2_median_ns"],
        "aa_spread_permille": bench["aa_spread_permille"],
        "ab_ref_median_ns": bench["ab_ref_median_ns"],
        "ab_opt_median_ns": bench["ab_opt_median_ns"],
        "ab_gain_permille": bench["ab_gain_permille"],
        "speedup_ratio": bench["speedup_ratio"],
        "peak_rss_ref_kb": rss_ref,
        "peak_rss_opt_kb": rss_opt,
        "code_size_ref_bytes": ref_build["binary_bytes"],
        "code_size_opt_bytes": opt_build["binary_bytes"],
        "code_size": {
            "ref_binary_bytes": ref_build["binary_bytes"],
            "opt_binary_bytes": opt_build["binary_bytes"],
            "ref_text_bytes": ref_build["text_bytes"],
            "opt_text_bytes": opt_build["text_bytes"],
            "ref_text_kind": ref_build["text_kind"],
            "opt_text_kind": opt_build["text_kind"],
        },
        "cert_check_ms": None,
        "cert_check_kind": None,
        "validator_smoke_ms": fc["ms"],
        "validator_smoke_kind": "lean-native fast-check --json",
        "validator_smoke_passed": fc["passed"],
        "correctness": bench["correctness"],
        "raw_samples": bench["raw_samples"],
        "gate": bench["gate"],
        "gate_passed": bench["gate"]["passed"],
        "evidence_quality": "promotion_grade" if (runs >= MIN_PROMOTION_RUNS and clean_tree) else "exploratory",
        "ref_compiled_source_sha256": materialized["ref_src_sha256"],
        "opt_compiled_source_sha256": materialized["opt_src_sha256"],
        "stderr_notes": bench["stderr_notes"],
    })
    return record


def _inapplicable(
    record: dict[str, Any],
    *,
    reason: str,
    stage: str,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    record.update({
        "applicable": False,
        "gate_passed": False,
        "evidence_quality": "exploratory",
        "gate": {"passed": False, "reason": reason},
        "reason": reason,
        "stage": stage,
        "compile_ref_ms": None,
        "compile_opt_ms": None,
        "aa_ref1_median_ns": None,
        "aa_ref2_median_ns": None,
        "aa_spread_permille": None,
        "ab_ref_median_ns": None,
        "ab_opt_median_ns": None,
        "ab_gain_permille": None,
        "speedup_ratio": None,
        "peak_rss_ref_kb": None,
        "peak_rss_opt_kb": None,
        "code_size_ref_bytes": None,
        "code_size_opt_bytes": None,
        "cert_check_ms": None,
        "validator_smoke_ms": None,
        "correctness": {
            "error_count": 0,
            "work_units_matched": False,
            "digests_matched": False,
            "digest_u64": None,
        },
        "raw_samples": {"aa_pairs_ns": [], "ab_pairs_ns": []},
    })
    if extra:
        record.update(extra)
    return record


def run_backend_pair(
    *,
    repo_root: Path,
    work_root: Path,
    lean_native: Path,
    env: dict[str, str],
    suite: str,
    runs: int,
    workload: dict[str, Any],
    pair: dict[str, Any],
    env_info: dict[str, Any],
    clean_tree: bool,
    clean_reason: str,
    head: str,
    materialized: dict[str, Any],
    pin_cpu: str | None = None,
) -> dict[str, Any]:
    record = _base_record(
        suite=suite, runs=runs, workload=workload, pair=pair, env_info=env_info,
        clean_tree=clean_tree, clean_reason=clean_reason, head=head, materialized=materialized,
    )
    ref_backend = pair["ref_backend"]
    opt_backend = pair["opt_backend"]
    opt_flag = pair.get("opt_flag", "-O3")
    lto_ref = pair.get("lto_ref", "off")
    lto_opt = pair.get("lto_opt", "off")
    record["ref"] = {"label": f"stock Lean --backend={ref_backend}", "backend": ref_backend, "opt_flag": opt_flag, "lto": lto_ref}
    record["opt"] = {"label": f"lean-native --backend={opt_backend}", "backend": opt_backend, "opt_flag": opt_flag, "lto": lto_opt}

    wl_dir = work_root / workload["id"]
    pair_dir = wl_dir / f"pair_{pair['id']}"
    pair_dir.mkdir(parents=True, exist_ok=True)
    src_path = materialized["opt_src"]

    ref_build = build_lean_native_exe(
        repo_root, lean_native, env, src_path, pair_dir / "ref_bin",
        backend=ref_backend, opt_flag=opt_flag, lto=lto_ref,
        keep_dir=pair_dir / "ref_keep",
    )
    opt_build = build_lean_native_exe(
        repo_root, lean_native, env, src_path, pair_dir / "opt_bin",
        backend=opt_backend, opt_flag=opt_flag, lto=lto_opt,
        keep_dir=pair_dir / "opt_keep",
    )
    record["ref_backend_receipt"] = ref_build.get("receipt")
    record["opt_backend_receipt"] = opt_build.get("receipt")

    if not ref_build["ok"]:
        return _inapplicable(record, reason=f"reference backend {ref_backend} build failed: {ref_build.get('error')}", stage="compile_ref")
    if not opt_build["ok"]:
        return _inapplicable(
            record,
            reason=f"optimized backend {opt_backend} failed closed: {opt_build.get('error')}",
            stage="compile_opt",
            extra={
                "compile_ref_ms": ref_build["compile_ms"],
                "opt_backend_error": opt_build.get("error"),
                "opt_backend_returncode": opt_build.get("returncode"),
            },
        )

    bench = interleaved_benchmark(ref_build["bin"], opt_build["bin"], runs, pin_cpu)
    rss_ref = measure_peak_rss_kb(ref_build["bin"], pin_cpu)
    rss_opt = measure_peak_rss_kb(opt_build["bin"], pin_cpu)
    fc = fast_check_ms(repo_root, lean_native, env)

    record.update({
        "compile_ref_ms": ref_build["compile_ms"],
        "compile_opt_ms": opt_build["compile_ms"],
        "aa_ref1_median_ns": bench["aa_ref1_median_ns"],
        "aa_ref2_median_ns": bench["aa_ref2_median_ns"],
        "aa_spread_permille": bench["aa_spread_permille"],
        "ab_ref_median_ns": bench["ab_ref_median_ns"],
        "ab_opt_median_ns": bench["ab_opt_median_ns"],
        "ab_gain_permille": bench["ab_gain_permille"],
        "speedup_ratio": bench["speedup_ratio"],
        "peak_rss_ref_kb": rss_ref,
        "peak_rss_opt_kb": rss_opt,
        "code_size_ref_bytes": ref_build["binary_bytes"],
        "code_size_opt_bytes": opt_build["binary_bytes"],
        "code_size": {
            "ref_binary_bytes": ref_build["binary_bytes"],
            "opt_binary_bytes": opt_build["binary_bytes"],
            "ref_text_bytes": ref_build.get("text_bytes"),
            "opt_text_bytes": opt_build.get("text_bytes"),
            "ref_text_kind": ref_build.get("text_kind"),
            "opt_text_kind": opt_build.get("text_kind"),
        },
        "cert_check_ms": None,
        "cert_check_kind": None,
        "validator_smoke_ms": fc["ms"],
        "validator_smoke_kind": "lean-native fast-check --json",
        "validator_smoke_passed": fc["passed"],
        "correctness": bench["correctness"],
        "raw_samples": bench["raw_samples"],
        "gate": bench["gate"],
        "gate_passed": bench["gate"]["passed"],
        "evidence_quality": "promotion_grade" if (runs >= MIN_PROMOTION_RUNS and clean_tree) else "exploratory",
        "stderr_notes": bench["stderr_notes"],
    })
    return record


def run_optimize_pair(
    *,
    repo_root: Path,
    work_root: Path,
    lean_native: Path,
    env: dict[str, str],
    suite: str,
    runs: int,
    workload: dict[str, Any],
    pair: dict[str, Any],
    env_info: dict[str, Any],
    clean_tree: bool,
    clean_reason: str,
    head: str,
    materialized: dict[str, Any],
    pin_cpu: str | None = None,
) -> dict[str, Any]:
    record = _base_record(
        suite=suite, runs=runs, workload=workload, pair=pair, env_info=env_info,
        clean_tree=clean_tree, clean_reason=clean_reason, head=head, materialized=materialized,
    )
    record["ref"] = {"label": "lean-native optimize reference (lake-llvm -O2, lto off)", "backend": "lake-llvm", "opt_flag": "-O2", "lto": "off"}
    record["opt"] = {"label": "lean-native optimize candidate (hybrid -O2, lto thin)", "backend": "hybrid", "opt_flag": "-O2", "lto": "thin"}
    record["compile_command"] = f"lean-native optimize <source> --out-dir <tmp>/opt --runs {runs}"

    wl_dir = work_root / workload["id"]
    opt_dir = wl_dir / "optimize"
    opt_dir.mkdir(parents=True, exist_ok=True)
    src_path = materialized["opt_src"]

    if runs < MIN_PROMOTION_RUNS:
        return _inapplicable(
            record,
            reason=f"lean-native optimize requires --runs >= {MIN_PROMOTION_RUNS} (Wave 3 gate); suite runs={runs}",
            stage="optimize_cli",
        )

    # 1. Run the real `lean-native optimize` CLI and capture its JSON receipt.
    t0 = time.perf_counter_ns()
    proc = run_cmd(
        [str(lean_native), "optimize", str(src_path), "--out-dir", str(opt_dir), "--runs", str(runs)],
        cwd=repo_root, env=env, timeout=900,
    )
    t1 = time.perf_counter_ns()
    optimize_wall_ms = round((t1 - t0) / 1_000_000, 3)
    receipt: dict[str, Any] | None = None
    for line in reversed((proc.stdout or "").splitlines()):
        line = line.strip()
        if line.startswith("{"):
            try:
                receipt = json.loads(line)
                break
            except json.JSONDecodeError:
                continue
    if receipt is None and (opt_dir / "certs" / "receipts.json").exists():
        try:
            receipt = json.loads((opt_dir / "certs" / "receipts.json").read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            receipt = None
    record["optimize_cli"] = {
        "wall_ms": optimize_wall_ms,
        "returncode": proc.returncode,
        "stderr_tail": (proc.stderr or "").strip()[-1000:],
        "receipt": receipt,
        "certs_emitted": bool(receipt.get("certs_emitted")) if receipt else False,
    }

    if not receipt:
        return _inapplicable(
            record,
            reason=f"lean-native optimize produced no JSON receipt (exit {proc.returncode}): {(proc.stderr or '').strip()[:500]}",
            stage="optimize_cli",
        )
    # `not_benchmarked` receipts report zero medians and digests_matched=false.
    is_not_benchmarked = str(receipt.get("gate_reason", "")).startswith("not_benchmarked")
    if is_not_benchmarked:
        return _inapplicable(
            record,
            reason=str(receipt.get("gate_reason", "not_benchmarked")),
            stage="optimize_cli",
            extra={
                "optimize_receipt": {
                    "runs": receipt.get("runs"),
                    "gate_passed": receipt.get("gate_passed"),
                    "gate_reason": receipt.get("gate_reason"),
                    "cert_candidate_count": receipt.get("cert_candidate_count"),
                    "certified_cone_count": receipt.get("certified_cone_count"),
                },
            },
        )

    # 2. Rebuild the exact pipeline binaries (`-O2` lake-llvm lto off vs `-O2`
    #    hybrid lto thin) so the raw interleaved samples are retained in JSON.
    pair_dir = wl_dir / "pair_optimize-pipeline"
    pair_dir.mkdir(parents=True, exist_ok=True)
    ref_build = build_lean_native_exe(
        repo_root, lean_native, env, src_path, pair_dir / "ref_bin",
        backend="lake-llvm", opt_flag="-O2", lto="off", keep_dir=pair_dir / "ref_keep",
    )
    opt_build = build_lean_native_exe(
        repo_root, lean_native, env, src_path, pair_dir / "opt_bin",
        backend="hybrid", opt_flag="-O2", lto="thin", keep_dir=pair_dir / "opt_keep",
    )
    if not ref_build["ok"] or not opt_build["ok"]:
        return _inapplicable(
            record,
            reason=f"pipeline binary rebuild failed: ref={ref_build.get('error')} opt={opt_build.get('error')}",
            stage="compile_pair",
        )

    bench = interleaved_benchmark(ref_build["bin"], opt_build["bin"], runs, pin_cpu)
    rss_ref = measure_peak_rss_kb(ref_build["bin"], pin_cpu)
    rss_opt = measure_peak_rss_kb(opt_build["bin"], pin_cpu)
    fc = fast_check_ms(repo_root, lean_native, env)

    # The pipeline receipt is authoritative for its own gate; BOTH the
    # optimize CLI gate AND the independent interleaved A/A + A/B check must
    # pass for optimize-pipeline to pass and qualify as promotion_grade.
    opt_cli_passed = bool(receipt.get("gate_passed"))
    combined_passed = bool(bench["gate"]["passed"] and opt_cli_passed)
    combined_gate = dict(bench["gate"])
    combined_gate["optimize_cli_gate_passed"] = opt_cli_passed
    combined_gate["passed"] = combined_passed
    if bench["gate"]["passed"] and not opt_cli_passed:
        combined_gate["reason"] = f"optimize_cli gate failed: {receipt.get('gate_reason', 'gate_passed=false')}"
    certs_emitted = bool(receipt.get("certs_emitted"))
    record.update({
        "compile_ref_ms": ref_build["compile_ms"],
        "compile_opt_ms": opt_build["compile_ms"],
        "aa_ref1_median_ns": bench["aa_ref1_median_ns"],
        "aa_ref2_median_ns": bench["aa_ref2_median_ns"],
        "aa_spread_permille": bench["aa_spread_permille"],
        "ab_ref_median_ns": bench["ab_ref_median_ns"],
        "ab_opt_median_ns": bench["ab_opt_median_ns"],
        "ab_gain_permille": bench["ab_gain_permille"],
        "speedup_ratio": bench["speedup_ratio"],
        "peak_rss_ref_kb": rss_ref,
        "peak_rss_opt_kb": rss_opt,
        "code_size_ref_bytes": ref_build["binary_bytes"],
        "code_size_opt_bytes": opt_build["binary_bytes"],
        "code_size": {
            "ref_binary_bytes": ref_build["binary_bytes"],
            "opt_binary_bytes": opt_build["binary_bytes"],
            "ref_text_bytes": ref_build.get("text_bytes"),
            "opt_text_bytes": opt_build.get("text_bytes"),
            "ref_text_kind": ref_build.get("text_kind"),
            "opt_text_kind": opt_build.get("text_kind"),
        },
        "cert_check_ms": None,
        "cert_check_kind": "per_workload_certificates" if certs_emitted else None,
        "validator_smoke_ms": fc["ms"],
        "validator_smoke_kind": "lean-native fast-check --json",
        "validator_smoke_passed": fc["passed"],
        "correctness": bench["correctness"],
        "raw_samples": bench["raw_samples"],
        "gate": combined_gate,
        "gate_passed": combined_passed,
        "evidence_quality": "promotion_grade" if (runs >= MIN_PROMOTION_RUNS and clean_tree and opt_cli_passed) else "exploratory",
        "optimize_receipt": {
            "runs": receipt.get("runs"),
            "aa_ref1_median_ns": receipt.get("aa_ref1_median_ns"),
            "aa_ref2_median_ns": receipt.get("aa_ref2_median_ns"),
            "aa_spread_permille": receipt.get("aa_spread_permille"),
            "ab_ref_median_ns": receipt.get("ab_ref_median_ns"),
            "ab_opt_median_ns": receipt.get("ab_opt_median_ns"),
            "ab_gain_permille": receipt.get("ab_gain_permille"),
            "work_units": receipt.get("work_units"),
            "digest": receipt.get("digest"),
            "error_count": receipt.get("error_count"),
            "work_units_matched": receipt.get("work_units_matched"),
            "digests_matched": receipt.get("digests_matched"),
            "gate_runs_ok": receipt.get("gate_runs_ok"),
            "gate_passed": receipt.get("gate_passed"),
            "gate_reason": receipt.get("gate_reason"),
            "cert_candidate_count": receipt.get("cert_candidate_count"),
            "certified_cone_count": receipt.get("certified_cone_count"),
            "certs_emitted": receipt.get("certs_emitted"),
            "dag_proposed_count": receipt.get("dag_proposed_count"),
            "dag_landed_count": receipt.get("dag_landed_count"),
        },
        "stderr_notes": bench["stderr_notes"],
    })
    return record


PAIR_RUNNERS = {
    "csimp_stock": run_csimp_pair,
    "backend": run_backend_pair,
    "optimize": run_optimize_pair,
}


# ---------------------------------------------------------------------------
# Suite orchestration and output
# ---------------------------------------------------------------------------

def load_workloads(path: Path) -> list[dict[str, Any]]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if data.get("schema_version") != WORKLOADS_SCHEMA_VERSION:
        raise BenchError(f"workloads file schema_version must be {WORKLOADS_SCHEMA_VERSION!r}")
    workloads = data.get("workloads")
    if not isinstance(workloads, list) or not workloads:
        raise BenchError("workloads file has no workloads list")
    return workloads


def write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=False) + "\n", encoding="utf-8")


def format_ns(ns: int | None) -> str:
    if ns is None:
        return "n/a"
    if ns >= 1_000_000:
        return f"{ns / 1_000_000:.2f} ms"
    if ns >= 1_000:
        return f"{ns / 1_000:.1f} us"
    return f"{ns} ns"


def render_summary_markdown(
    *,
    suite: str,
    runs: int,
    env_info: dict[str, Any],
    records: list[dict[str, Any]],
    clean_tree: bool,
    clean_reason: str,
    head: str,
) -> str:
    lines: list[str] = []
    lines.append("# Benchmark Laboratory Baseline Summary")
    lines.append("")
    lines.append(f"- Suite: `{suite}`")
    lines.append(f"- Runs (interleaved A/A + A/B pairs): `{runs}`")
    lines.append(f"- Schema: `{SCHEMA_VERSION}`")
    lines.append(f"- Generated (UTC): `{_dt.datetime.now(_dt.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')}`")
    lines.append(f"- Git HEAD: `{head}`")
    lines.append(f"- Pinned inputs clean: `{clean_tree}` ({clean_reason})")
    lines.append(f"- CPU: `{env_info.get('cpu_model')}` ({env_info.get('arch')}, {env_info.get('core_count')} logical cores)")
    lines.append(f"- OS kernel: `{env_info.get('kernel')}`")
    lines.append(f"- Lean: `{env_info.get('lean_version')}` (pin `{env_info.get('lean_toolchain_pin')}`)")
    lines.append(f"- leanc: `{env_info.get('leanc_version')}`")
    lines.append(f"- clang: `{env_info.get('clang_version')}`")
    lines.append(f"- governor: `{env_info.get('governor')}`")
    lines.append(f"- lean-native: `{env_info.get('lean_native_version')}` (binary sha256 `{env_info.get('lean_native_binary_sha256')}`)")
    lines.append("")
    lines.append("## Results")
    lines.append("")
    lines.append("| Workload | Pair | Kind | Ref / Opt | Compile ref/opt (ms) | A/A ref1 / ref2 (median) | A/A spread (‰) | A/B ref / opt (median) | A/B gain (‰) | Speedup | Gate | Evidence |")
    lines.append("|---|---|---|---|---:|---:|---:|---:|---:|---:|---|---|")
    for rec in records:
        app = rec.get("applicable", True)
        if not app:
            refopt = f"n/a ({rec.get('reason', 'inapplicable')})"
            lines.append(
                f"| `{rec['workload_id']}` | `{rec['pair_id']}` | {rec['pair_kind']} | {refopt} | n/a | n/a | n/a | n/a | n/a | n/a | fail | {rec['evidence_quality']} |"
            )
            continue
        ref_label = rec.get("ref", {}).get("backend") or rec.get("ref", {}).get("variant") or "ref"
        opt_label = rec.get("opt", {}).get("backend") or rec.get("opt", {}).get("variant") or "opt"
        gate = rec.get("gate", {})
        lines.append(
            "| `{}` | `{}` | {} | `{}` → `{}` | {} / {} | {} / {} | {} | {} / {} | {} | {}x | {} | {} |".format(
                rec["workload_id"],
                rec["pair_id"],
                rec["pair_kind"],
                ref_label,
                opt_label,
                rec.get("compile_ref_ms"),
                rec.get("compile_opt_ms"),
                format_ns(rec.get("aa_ref1_median_ns")),
                format_ns(rec.get("aa_ref2_median_ns")),
                rec.get("aa_spread_permille"),
                format_ns(rec.get("ab_ref_median_ns")),
                format_ns(rec.get("ab_opt_median_ns")),
                rec.get("ab_gain_permille"),
                rec.get("speedup_ratio"),
                "pass" if rec.get("gate_passed") else f"fail ({gate.get('reason', 'n/a')})",
                rec["evidence_quality"],
            )
        )
    lines.append("")
    lines.append("## Correctness, cost and size")
    lines.append("")
    lines.append("| Workload | Pair | error_count | work_units matched | digest matched | digest_u64 | RSS ref/opt (KiB) | Binary ref/opt (bytes) | Text ref/opt (bytes) | cert_check (ms) | validator_smoke (ms) |")
    lines.append("|---|---|---:|---|---|---:|---:|---:|---:|---:|---:|")
    for rec in records:
        if not rec.get("applicable", True):
            continue
        corr = rec["correctness"]
        code = rec.get("code_size", {})
        lines.append(
            "| `{}` | `{}` | {} | {} | {} | `{}` | {} / {} | {} / {} | {} ({}) / {} ({}) | {} | {} |".format(
                rec["workload_id"],
                rec["pair_id"],
                corr.get("error_count"),
                corr.get("work_units_matched"),
                corr.get("digests_matched"),
                corr.get("digest_u64"),
                rec.get("peak_rss_ref_kb"),
                rec.get("peak_rss_opt_kb"),
                rec.get("code_size_ref_bytes"),
                rec.get("code_size_opt_bytes"),
                code.get("ref_text_bytes"),
                code.get("ref_text_kind"),
                code.get("opt_text_bytes"),
                code.get("opt_text_kind"),
                rec.get("cert_check_ms"),
                rec.get("validator_smoke_ms"),
            )
        )
    lines.append("")
    lines.append("## Raw sample files")
    lines.append("")
    for rec in records:
        lines.append(f"- `{rec['workload_id']}.{rec['pair_id']}.json`")
    lines.append("")
    lines.append("## Reproduction")
    lines.append("")
    lines.append("```sh")
    lines.append("timeout 300 env LEAN_NUM_THREADS=4 SANDBOXED_ALLOW_RAW_LAKE=1 turbo-lean build   # or: lake build")
    lines.append(f"python3 benchmarks/lab/run_bench.py --self-test")
    lines.append(f"python3 benchmarks/lab/run_bench.py --suite {suite} --runs {runs}")
    lines.append("```")
    lines.append("")
    lines.append("All build artifacts and generated harnesses are written under `/tmp/benchlab-work/` (override with `--work-dir`). Sources outside `benchmarks/lab/**` are never modified.")
    lines.append("")
    return "\n".join(lines)


def run_suite(args: argparse.Namespace) -> int:
    repo_root = REPO_ROOT
    lean_native = Path(args.lean_native).resolve() if args.lean_native else repo_root / ".lake" / "build" / "bin" / "lean-native"
    if not lean_native.exists():
        print(f"[benchlab] lean-native binary not found: {lean_native}", file=sys.stderr)
        print("[benchlab] build it first: timeout 300 env LEAN_NUM_THREADS=4 SANDBOXED_ALLOW_RAW_LAKE=1 turbo-lean build", file=sys.stderr)
        return 2

    workloads_path = Path(args.workloads) if args.workloads else repo_root / "benchmarks" / "lab" / "workloads.json"
    workload_defs = load_workloads(workloads_path)
    if args.suite == "quick":
        runs = args.runs if args.runs != 0 else 3
    else:
        runs = args.runs
    if runs < 1:
        print("[benchlab] --runs must be >= 1", file=sys.stderr)
        return 2

    selected = workload_defs
    if args.suite == "single":
        if not args.workload:
            print("[benchlab] --suite single requires --workload WL-...", file=sys.stderr)
            return 2
        selected = [w for w in workload_defs if w["id"] == args.workload]
        if not selected:
            print(f"[benchlab] unknown workload: {args.workload}", file=sys.stderr)
            return 2

    work_root = Path(args.work_dir)
    work_root.mkdir(parents=True, exist_ok=True)
    out_dir = Path(args.out_dir) if args.out_dir else repo_root / DEFAULT_OUT_DIR
    out_dir.mkdir(parents=True, exist_ok=True)

    env = make_tool_env(repo_root)
    env_info = collect_environment(repo_root, lean_native)
    clean_tree, clean_reason = git_clean_tree(repo_root)
    head = git_head(repo_root)
    pin_cpu = pick_cpu()
    env_info["bench_pin_cpu"] = pin_cpu
    if pin_cpu is not None:
        print(f"[benchlab] pinning benchmark binaries to CPU {pin_cpu}", flush=True)

    records: list[dict[str, Any]] = []
    for workload in selected:
        print(f"[benchlab] workload {workload['id']}: {workload['name']}", flush=True)
        materialized = materialize_workload(repo_root, work_root, workload)
        for pair in workload["pairs"]:
            runner = PAIR_RUNNERS.get(pair["kind"])
            if runner is None:
                print(f"[benchlab]   pair {pair['id']}: unknown kind {pair['kind']!r}, skipped", file=sys.stderr)
                continue
            print(f"[benchlab]   pair {pair['id']} ({pair['kind']}) ...", flush=True)
            record = runner(
                repo_root=repo_root,
                work_root=work_root,
                lean_native=lean_native,
                env=env,
                suite=args.suite,
                runs=runs,
                workload=workload,
                pair=pair,
                env_info=env_info,
                clean_tree=clean_tree,
                clean_reason=clean_reason,
                head=head,
                materialized=materialized,
                pin_cpu=pin_cpu,
            )
            problems = validate_result_record(record)
            record["schema_errors"] = problems
            records.append(record)
            pair_file = out_dir / f"{record['workload_id']}.{record['pair_id']}.json"
            write_json(pair_file, record)
            if not record.get("applicable", True):
                print(f"[benchlab]     inapplicable: {record.get('reason', '')[:160]}", flush=True)
            else:
                print(
                    f"[benchlab]     gate={'pass' if record['gate_passed'] else 'fail'} "
                    f"ab_gain_permille={record['ab_gain_permille']} aa_spread_permille={record['aa_spread_permille']} "
                    f"speedup={record['speedup_ratio']}x evidence={record['evidence_quality']}",
                    flush=True,
                )

    aggregate = {
        "schema_version": SCHEMA_VERSION,
        "kind": "lean-native.benchmark_suite",
        "suite": args.suite,
        "runs": runs,
        "generated_at_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "workloads_file": str(workloads_path.relative_to(repo_root)) if workloads_path.is_relative_to(repo_root) else str(workloads_path),
        "git_head": head,
        "tree_clean": clean_tree,
        "environment": env_info,
        "results": records,
        "gate_summary": {
            "total_pairs": len(records),
            "applicable_pairs": sum(1 for r in records if r.get("applicable", True)),
            "inapplicable_pairs": sum(1 for r in records if not r.get("applicable", True)),
            "passed_pairs": sum(1 for r in records if r.get("gate_passed")),
            "promotion_grade_pairs": sum(1 for r in records if r.get("evidence_quality") == "promotion_grade"),
        },
    }
    aggregate_name = "baseline.json" if args.suite in ("baseline", "quick") else f"single_{args.workload or 'unknown'}.json"
    write_json(out_dir / aggregate_name, aggregate)
    summary_md = render_summary_markdown(
        suite=args.suite, runs=runs, env_info=env_info, records=records,
        clean_tree=clean_tree, clean_reason=clean_reason, head=head,
    )
    (out_dir / "BASELINE_SUMMARY.md").write_text(summary_md, encoding="utf-8")
    print(f"[benchlab] wrote {len(records)} pair result(s) and {aggregate_name} to {out_dir}")
    return 0 if all(r.get("gate_passed") for r in records) else 1


# ---------------------------------------------------------------------------
# --self-test
# ---------------------------------------------------------------------------

def self_test(require_binary: bool = False) -> int:
    failures: list[str] = []

    def check(cond: bool, label: str) -> None:
        if not cond:
            failures.append(label)
        print(f"[self-test] {'ok' if cond else 'FAIL'} {label}")

    # 1. Math helpers match LeanNative.Driver.Optimize semantics.
    check(median_nat([5, 1, 3]) == 3, "median_nat odd")
    check(median_nat([4, 1, 3, 2]) == 3, "median_nat even upper-middle")
    check(median_nat([]) == 0, "median_nat empty")
    check(abs_diff(7, 3) == 4 and abs_diff(2, 9) == 7, "abs_diff")
    check(aa_spread_permille(1000, 1010) == 10, "aa_spread_permille")
    check(aa_spread_permille(1100, 1000) == 100, "aa_spread_permille asymmetric (min denominator)")
    check(aa_spread_permille(1000, 1100) == 100, "aa_spread_permille asymmetric swapped")
    check(aa_spread_permille(2001, 2000) == 0, "aa_spread_permille floor division")
    check(aa_spread_permille(0, 0) == 0, "aa_spread_permille zero")
    check(ab_gain_permille(2000, 1000) == 500, "ab_gain_permille")
    check(ab_gain_permille(1000, 2000) == 0, "ab_gain_permille negative clamps to 0")

    # 2. Gate logic.
    g = gate_decision(runs=11, aa_pair_count=11, ab_sample_count=11, error_count=0,
                      work_units_matched=True, digests_matched=True, ab_gain=500, aa_spread=10)
    check(g["passed"] and g["reason"] == "ok", "gate pass")
    g2 = gate_decision(runs=10, aa_pair_count=10, ab_sample_count=10, error_count=0,
                       work_units_matched=True, digests_matched=True, ab_gain=500, aa_spread=10)
    check(not g2["passed"] and "runs" in g2["reason"], "gate rejects runs < 11")
    g3 = gate_decision(runs=11, aa_pair_count=11, ab_sample_count=11, error_count=0,
                       work_units_matched=True, digests_matched=True, ab_gain=15, aa_spread=10)
    check(not g3["passed"] and "< 2 * aa_spread" in g3["reason"], "gate rejects gain < 2*spread")
    g4 = gate_decision(runs=11, aa_pair_count=11, ab_sample_count=11, error_count=1,
                       work_units_matched=True, digests_matched=True, ab_gain=500, aa_spread=10)
    check(not g4["passed"] and "error_count" in g4["reason"], "gate rejects error_count != 0")
    g5 = gate_decision(runs=11, aa_pair_count=11, ab_sample_count=11, error_count=0,
                       work_units_matched=False, digests_matched=True, ab_gain=500, aa_spread=10)
    check(not g5["passed"] and "work_units" in g5["reason"], "gate rejects work_units mismatch")
    g6 = gate_decision(runs=11, aa_pair_count=11, ab_sample_count=11, error_count=0,
                       work_units_matched=True, digests_matched=False, ab_gain=500, aa_spread=10)
    check(not g6["passed"] and "digest" in g6["reason"], "gate rejects digest mismatch")

    # 3. parse_bench_stdout fail-closed.
    check(parse_bench_stdout("123 0 456\n", 0) == (123, 0, 456, 0), "parse valid stdout")
    check(parse_bench_stdout("garbage", 0)[1] == 1, "parse malformed fails closed")
    check(parse_bench_stdout("1 0 2", 1)[3] == 1, "nonzero exit adds error")
    check(parse_bench_stdout("1 0 2 3", 0)[1] == 1, "parse rejects fourth field")
    check(parse_bench_stdout("1 0", 0)[1] == 1, "parse rejects two fields")
    check(parse_bench_stdout("1 0 -3", 0)[1] == 1, "parse rejects negative digest")
    check(parse_bench_stdout("+1 0 3", 0)[1] == 1, "parse rejects leading plus sign")
    check(parse_bench_stdout("1_000 0 3", 0)[1] == 1, "parse rejects python underscore digits")
    check(parse_bench_stdout(f"1 0 {1 << 64}", 0)[1] == 1, "parse rejects digest > UInt64.max")
    check(parse_bench_stdout("1 0 " + ("9" * 4301), 0) == (0, 1, 0, 1), "parse fails closed on >4300-digit token without ValueError")

    # 4. strip_csimp removes only the attribute, keeps theorem bodies.
    stripped = strip_csimp("@[csimp] theorem foo : a = b := by rfl\n@[other] theorem bar : c = d := by rfl\n")
    check("theorem foo : a = b" in stripped and "@[csimp]" not in stripped and "@[other]" in stripped, "strip_csimp")

    # 5. Synthetic record satisfies the schema validator.
    synth = {
        "schema_version": SCHEMA_VERSION,
        "workload_id": "WL-SELF-TEST",
        "pair_id": "synthetic",
        "pair_kind": "csimp_stock",
        "runs": 11,
        "evidence_quality": "exploratory",
        "gate_passed": False,
        "harness_sha256": "0" * 64,
        "reproduction_command": "python3 benchmarks/lab/run_bench.py --suite single --workload WL-SELF-TEST --runs 11",
        "compile_ref_ms": 1.0,
        "compile_opt_ms": 1.0,
        "aa_ref1_median_ns": 100,
        "aa_ref2_median_ns": 100,
        "aa_spread_permille": 0,
        "ab_ref_median_ns": 100,
        "ab_opt_median_ns": 90,
        "ab_gain_permille": 100,
        "speedup_ratio": 1.111,
        "peak_rss_ref_kb": 1,
        "peak_rss_opt_kb": 1,
        "code_size_ref_bytes": 1,
        "code_size_opt_bytes": 1,
        "cert_check_ms": None,
        "validator_smoke_ms": 1.0,
        "correctness": {"error_count": 0, "work_units_matched": True, "digests_matched": True, "digest_u64": 42},
        "raw_samples": {"aa_pairs_ns": [[1, 1]], "ab_pairs_ns": [[1, 1]]},
    }
    check(validate_result_record(synth) == [], "schema validator accepts synthetic record")
    bad = dict(synth)
    bad.pop("raw_samples")
    check(validate_result_record(bad) != [], "schema validator rejects missing raw_samples")

    # 6. Pinned workload definitions load and cover all five ids.
    workloads_path = REPO_ROOT / "benchmarks" / "lab" / "workloads.json"
    try:
        workloads = load_workloads(workloads_path)
        ids = {w["id"] for w in workloads}
        expected = {"WL-NUM-HOTPOLY", "WL-HASH-XXH64", "WL-CODEC-JSONTAPE", "WL-UI-SDF", "WL-CRYPTO-SIPROUND"}
        check(expected <= ids, f"workloads.json defines all five ids ({sorted(ids)})")
        kinds = {p["kind"] for w in workloads for p in w["pairs"]}
        check({"csimp_stock", "backend", "optimize"} <= kinds, f"workloads cover all pair kinds ({sorted(kinds)})")
    except BenchError as exc:
        check(False, f"workloads.json load failed: {exc}")

    # 6b. Validate every committed JSON result artifact under benchmarks/lab/results/.
    results_dir = REPO_ROOT / "benchmarks" / "lab" / "results"
    if results_dir.is_dir():
        committed_jsons = sorted(p for p in results_dir.glob("WL-*.json"))
        check(len(committed_jsons) >= 5, f"committed per-pair result JSONs present ({len(committed_jsons)})")
        forbidden_tokens = ("/" + "var/lib/orb-" + "node", "/" + "var/lib/sandboxed-" + "node", "ghp_", "github_pat_")
        for rpath in committed_jsons:
            raw_txt = rpath.read_text(encoding="utf-8")
            check(not any(tok in raw_txt for tok in forbidden_tokens), f"{rpath.name} free of internal paths/tokens")
            rec = json.loads(raw_txt)
            rerrs = validate_result_record(rec)
            check(rerrs == [], f"{rpath.name} conforms to benchmark_result.v1 ({rerrs[:2]})")
            check("ref_backend_error" not in rec or rec.get("stage") == "compile_ref", f"{rpath.name} has no misattributed ref_backend_error")
            if rec.get("applicable", True):
                aa_pairs = rec["raw_samples"]["aa_pairs_ns"]
                ab_pairs = rec["raw_samples"]["ab_pairs_ns"]
                aa1 = median_nat([p[0] for p in aa_pairs])
                aa2 = median_nat([p[1] for p in aa_pairs])
                spread = aa_spread_permille(aa1, aa2)
                ab_r = median_nat([p[0] for p in ab_pairs])
                ab_o = median_nat([p[1] for p in ab_pairs])
                gain = ab_gain_permille(ab_r, ab_o)
                corr = rec["correctness"]
                g_re = gate_decision(
                    runs=rec["runs"],
                    aa_pair_count=len(aa_pairs),
                    ab_sample_count=len(ab_pairs),
                    error_count=corr["error_count"],
                    work_units_matched=corr["work_units_matched"],
                    digests_matched=corr["digests_matched"],
                    ab_gain=gain,
                    aa_spread=spread,
                )
                expected_pass = g_re["passed"]
                if rec.get("pair_kind") == "optimize":
                    opt_ok = bool((rec.get("optimize_receipt") or {}).get("gate_passed"))
                    expected_pass = bool(expected_pass and opt_ok)
                    if not opt_ok:
                        check(rec.get("evidence_quality") == "exploratory", f"{rpath.name} downgraded to exploratory when optimize_receipt fails")
                check(
                    (aa1, aa2, spread, ab_r, ab_o, gain, rec.get("gate_passed")) ==
                    (rec["aa_ref1_median_ns"], rec["aa_ref2_median_ns"], rec["aa_spread_permille"],
                     rec["ab_ref_median_ns"], rec["ab_opt_median_ns"], rec["ab_gain_permille"], expected_pass),
                    f"{rpath.name} medians/spread/gain/gate match raw_samples",
                )
                if not bool((rec.get("optimize_receipt") or {}).get("certs_emitted")):
                    check(rec.get("cert_check_ms") is None, f"{rpath.name} cert_check_ms is None when no per-workload certs emitted")
        base_agg_path = results_dir / "baseline.json"
        if base_agg_path.is_file():
            agg = json.loads(base_agg_path.read_text(encoding="utf-8"))
            gs = agg.get("gate_summary", {})
            recs = agg.get("results", [])
            check(
                gs.get("passed_pairs") == sum(1 for r in recs if r.get("gate_passed"))
                and gs.get("promotion_grade_pairs") == sum(1 for r in recs if r.get("evidence_quality") == "promotion_grade"),
                f"baseline.json gate_summary matches per-pair records ({gs})",
            )

    # 7. Real tool availability checks against the built binary and pinned tree.
    lean_native = REPO_ROOT / ".lake" / "build" / "bin" / "lean-native"
    if lean_native.exists():
        v = tool_version([str(lean_native), "--version"])
        check(v.startswith("lean-native v"), f"lean-native --version ({v})")
        env = make_tool_env(REPO_ROOT)
        fc = fast_check_ms(REPO_ROOT, lean_native, env)
        check(fc["passed"] and fc["returncode"] == 0, f"lean-native fast-check --json passed ({fc['samples']} samples)")
        check(Path(env.get("LEAN_SYSROOT", "/nonexistent")).exists(), f"LEAN_SYSROOT resolved ({env.get('LEAN_SYSROOT')})")
    elif require_binary:
        check(False, "lean-native binary exists at .lake/build/bin/lean-native")
    else:
        print("[self-test] skip lean-native binary check (not built in Python-only env; pass --require-binary after build)")

    if shutil.which("lean") is not None:
        lean_v = tool_version(["lean", "--version"], cwd=REPO_ROOT)
        check("4.36.0" in lean_v, f"lean resolves to pinned toolchain ({lean_v})")
    elif require_binary:
        check(False, "lean toolchain binary present on PATH")

    check((REPO_ROOT / "benchmarks" / "HotPolyBenchmark.lean").exists(), "HotPolyBenchmark.lean present")
    check((REPO_ROOT / "benchmarks" / "Wave3Dogfood" / "Xxh64Slice.lean").exists(), "Wave3Dogfood present")
    check((REPO_ROOT / "verification" / "c2-lake-packages" / "C2CryptoSipHash" / "C2CryptoSipHash" / "SipRound.lean").exists(), "SipRound.lean present")

    if failures:
        print(f"[self-test] FAILED: {len(failures)} check(s): {failures}")
        return 1
    print("[self-test] PASSED")
    return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="run_bench.py",
        description="Reproducible Benchmark Laboratory & Baseline Suite (G4 + M1) for lean-native.",
    )
    parser.add_argument("--self-test", action="store_true", help="run fast self-tests and exit")
    parser.add_argument("--require-binary", action="store_true", help="require .lake/build/bin/lean-native during --self-test")
    parser.add_argument("--suite", choices=["baseline", "quick", "single"], default="baseline")
    parser.add_argument("--runs", type=int, default=11, help="interleaved A/A and A/B pair count (default 11)")
    parser.add_argument("--workload", help="workload id for --suite single (e.g. WL-NUM-HOTPOLY)")
    parser.add_argument("--work-dir", default=DEFAULT_WORK_DIR, help=f"scratch directory for builds (default {DEFAULT_WORK_DIR})")
    parser.add_argument("--out-dir", default=None, help=f"results directory (default benchmarks/lab/results)")
    parser.add_argument("--workloads", default=None, help="path to pinned workloads.json (default benchmarks/lab/workloads.json)")
    parser.add_argument("--lean-native", default=None, help="path to lean-native binary (default .lake/build/bin/lean-native)")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test(require_binary=args.require_binary)
    try:
        return run_suite(args)
    except BenchError as exc:
        print(f"[benchlab] error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
