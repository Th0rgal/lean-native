#!/usr/bin/env python3
"""Reproducible compile-time, code-size and runtime receipt for LN-G8-02.

`LeanNative.Backend.LLVMAst.PP.ppModule` is fused into `ppModuleFast` at
compile time by `@[csimp] theorem ppModule_eq_fast : PP.ppModule = ppModuleFast`
(LeanNative/Backend/LLVMAst/PP.lean). This harness pins both sides of the
comparison inside one in-repo fixture (`benchmarks/PPModuleBench.lean`) and
compares two single-entry wrappers derived from it:

* `RefEntry.lean` calls `PPModuleBench.ppModuleUnfusedRef`, the original
  `String.intercalate` printer written inline in the fixture. Its generated C
  must call `l_String_intercalate` and must not call `ppModuleFast`.
* `OptEntry.lean` calls `PPModuleBench.ppModuleFusedOpt` which is `PP.ppModule`.
  Its generated C must call `...LeanNative_Backend_LLVMAst_ppModuleFast` and
  must not call `...LeanNative_Backend_LLVMAst_PP_ppModule`.

Both wrappers are compiled exactly like stock Lean code (`lean <Entry>.lean -c`
then `leanc -O3 -mbranches-within-32B-boundaries <Entry>.c PP.o Syntax.o
TargetIR.o -o <Entry>`), where the three dependency objects are the ones the
repository toolchain itself emits for the PR commit. Compile time is the sum of
the `lean -c` and `leanc` steps; code size is the resulting executable size.

Runtime uses the Wave 3 / G4 protocol from `benchmarks/lab/run_bench.py`:
one warm-up pair, `N` interleaved A/A control pairs and `N` alternating A/B
pairs (even rounds ref first, odd rounds opt first), pinned to one CPU via
`taskset`. The gate holds when `N >= 11`, `error_count == 0`, every run matched
`work_units` and `digest`, `ab_gain_permille > 0` and
`ab_gain_permille >= 2 * aa_spread_permille`.

Build artifacts and generated wrappers live in a scratch directory (default
`/tmp/ppbench-build`); the only repository output is the JSON receipt.

Usage
-----
    python3 benchmarks/run_pp_fusion_bench.py --runs 11 --out benchmarks/results/LN-G8-02_bench_receipt.json
    python3 benchmarks/run_pp_fusion_bench.py --self-test

Python 3.11+ standard library only.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import os
import re
import sys
import time
from pathlib import Path
from typing import Any, Sequence

sys.path.insert(0, str(Path(__file__).resolve().parent / "lab"))
import run_bench as rb  # noqa: E402

REPO_ROOT = rb.REPO_ROOT
BENCH_SOURCE = Path("benchmarks/PPModuleBench.lean")
PP_SOURCE = Path("LeanNative/Backend/LLVMAst/PP.lean")
DEFAULT_OUT = Path("benchmarks/results/LN-G8-02_bench_receipt.json")
DEFAULT_WORK_DIR = Path("/tmp/ppbench-build")

MODE_SHARED = "shared"
MODE_REF = "ref"
MODE_OPT = "opt"

MARKER = "-- ppbench:{mode}:{edge}"
EXPECTED_REPRO = "python3 benchmarks/run_pp_fusion_bench.py --runs 11 --out benchmarks/results/LN-G8-02_bench_receipt.json"

PP_SYMBOL = "LeanNative_Backend_LLVMAst_ppModuleFast"
PP_OLD_SYMBOL = "LeanNative_Backend_LLVMAst_PP_ppModule"
INTERCALATE_SYMBOL = "l_String_intercalate"

# Link closure of the two wrappers (everything PP.ppModule reaches), relative
# to `.lake/build/ir`.
CLOSURE_SOURCES = {
    "PP": "LeanNative/Backend/LLVMAst/PP.c",
    "Syntax": "LeanNative/Backend/LLVMAst/Syntax.c",
    "TargetIR": "LeanNative/Backend/TargetIR.c",
}
C_OBJECTS = {name: f"{name}.o" for name in CLOSURE_SOURCES}

# Flags Lean's `leanc` passes when compiling generated C on this x86_64 Linux
# host (lean --print-prefix gives the sysroot).
CLANG_C_FLAGS = [
    "-c",
    "-fstack-clash-protection",
    "-ffp-contract=off",
    "-fdata-sections",
    "-ffunction-sections",
    "-fPIC",
    "-fvisibility=hidden",
    "-O3",
    "-DNDEBUG",
    "-DLEAN_EXPORTING",
]
LEANC_LINK_FLAGS = ["-O3", "-mbranches-within-32B-boundaries"]


class BenchError(RuntimeError):
    """Raised when a benchmark step fails in a way that must not be hidden."""


# ---------------------------------------------------------------------------
# Pure helpers (unit-tested by --self-test)
# ---------------------------------------------------------------------------

def splice_entries(bench_source: str) -> dict[str, str]:
    """Split the fixture at `ppbench:*` markers into Ref and Opt wrapper modules."""
    lines = bench_source.splitlines()
    preamble: list[str] = []
    blocks: dict[str, list[str]] = {MODE_SHARED: [], MODE_REF: [], MODE_OPT: []}
    active: str | None = None
    seen: set[str] = set()
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("-- ppbench:") and stripped.endswith(":begin"):
            mode = stripped.split(":", 2)[1]
            if mode not in blocks or active is not None:
                raise BenchError(f"malformed marker: {stripped}")
            active = mode
            seen.add(mode)
            continue
        if stripped.startswith("-- ppbench:") and stripped.endswith(":end"):
            mode = stripped.split(":", 2)[1]
            if active != mode:
                raise BenchError(f"unbalanced marker: {stripped}")
            active = None
            continue
        if active is not None:
            blocks[active].append(line)
        elif not seen:
            preamble.append(line)
        elif stripped.startswith("end PPModuleBench"):
            continue
    if active is not None:
        raise BenchError(f"unterminated block {active}")
    if seen != set(blocks):
        raise BenchError(f"missing marker block(s): {sorted(set(blocks) - seen)}")

    def body(lines_: list[str]) -> str:
        return "\n".join(lines_).strip("\n") + "\n"

    shared = body(blocks[MODE_SHARED])
    imports = [line for line in preamble if line.startswith("import ")]
    rest = [line for line in preamble if not line.startswith("import ")]
    if not imports:
        raise BenchError("fixture preamble has no import line")
    out: dict[str, str] = {}
    for mode, printer, header in (
        (MODE_REF, "ppModuleUnfusedRef", "RefEntry"),
        (MODE_OPT, "ppModuleFusedOpt", "OptEntry"),
    ):
        text = (
            "\n".join(imports).rstrip("\n") + "\n\n"
            + "\n".join(rest).strip("\n") + "\n\n"
            + shared + "\n"
            + body(blocks[mode])
            + "end PPModuleBench\n\n"
            + f"def main (_args : List String) : IO UInt32 := do\n"
            + f"  let d := PPModuleBench.runRounds PPModuleBench.{printer} PPModuleBench.fixture PPModuleBench.rounds\n"
            + '  IO.println s!"1 0 {d}"\n'
            + "  return 0\n"
        )
        out[header] = text
    return out


def pp_object_declares(pp_c: str, symbol: str) -> bool:
    """True when the PP translation unit exports a Lean symbol whose name ends in `symbol`."""
    pattern = re.compile(r"LEAN_EXPORT\s+lean_object\*\s+(\w*" + re.escape(symbol) + r")\s*\(")
    return bool(pattern.search(pp_c))


def check_opt_c(c_text: str) -> list[str]:
    """CSIMP rewrite assertions for OptEntry.c: calls ppModuleFast, never PP.ppModule."""
    problems: list[str] = []
    if PP_SYMBOL not in c_text:
        problems.append(f"OptEntry.c does not reference {PP_SYMBOL}")
    if PP_OLD_SYMBOL in c_text:
        problems.append(f"OptEntry.c still references {PP_OLD_SYMBOL}")
    if INTERCALATE_SYMBOL in c_text:
        problems.append(f"OptEntry.c unexpectedly references {INTERCALATE_SYMBOL}")
    return problems


def check_ref_c(c_text: str) -> list[str]:
    """Reference assertions for RefEntry.c: calls String.intercalate, never ppModuleFast."""
    problems: list[str] = []
    if INTERCALATE_SYMBOL not in c_text:
        problems.append(f"RefEntry.c does not reference {INTERCALATE_SYMBOL}")
    if PP_SYMBOL in c_text:
        problems.append(f"RefEntry.c was rewritten to {PP_SYMBOL}")
    return problems


# ---------------------------------------------------------------------------
# Build helpers
# ---------------------------------------------------------------------------

def lean_env(repo_root: Path, build_dir: Path) -> dict[str, str]:
    """Environment for running `lean`/`leanc` from the scratch directory."""
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "4"
    proc = rb.run_cmd(["lean", "--print-prefix"], cwd=repo_root, timeout=30, env=env)
    if proc.returncode != 0 or not proc.stdout.strip():
        raise BenchError("lean --print-prefix failed; is the Lean toolchain on PATH?")
    sysroot = proc.stdout.strip()
    env["LEAN_SYSROOT"] = sysroot
    lib_paths = [str(repo_root / ".lake/build/lib/lean")]
    packages = repo_root / ".lake/packages"
    if packages.is_dir():
        for pkg in sorted(packages.iterdir()):
            lib = pkg / ".lake/build/lib/lean"
            if lib.is_dir():
                lib_paths.insert(0, str(lib))
    env["LEAN_PATH"] = ":".join(lib_paths)
    return env


def compile_dependency_object(
    *,
    build_dir: Path,
    ir_dir: Path,
    repo_root: Path,
    name: str,
    env: dict[str, str],
) -> dict[str, Any]:
    """Compile the module's generated C exactly as leanc would, into `<name>.o`."""
    src = ir_dir / CLOSURE_SOURCES[name]
    if not src.exists():
        raise BenchError(
            f"missing {src}. Build the library first: "
            "lake build LeanNative.Backend.LLVMAst.PP (from the repository root)."
        )
    out = build_dir / C_OBJECTS[name]
    sysroot = env["LEAN_SYSROOT"]
    bundled = Path(sysroot) / "bin" / "clang"
    clang = str(bundled) if bundled.exists() else "clang"
    argv = [
        clang,
        "--sysroot",
        sysroot,
        "-nostdinc",
        "-isystem",
        str(Path(sysroot) / "include/clang"),
        *CLANG_C_FLAGS,
        "-I",
        str(Path(sysroot) / "include"),
        str(src),
        "-o",
        str(out),
    ]
    t0 = time.perf_counter_ns()
    rb.run_cmd_checked(argv, cwd=build_dir, env=env, timeout=600, what=f"clang {src.name}")
    t1 = time.perf_counter_ns()
    return {
        "object": out.name,
        "source": CLOSURE_SOURCES[name],
        "source_sha256": rb.sha256_file(src),
        "compile_ms": round((t1 - t0) / 1_000_000, 3),
    }


def compile_entry(
    *,
    build_dir: Path,
    stem: str,
    source_text: str,
    env: dict[str, str],
) -> dict[str, Any]:
    """`lean <Stem>.lean -c <Stem>.c` then `leanc -O3 ... <Stem>.c <objects> -o <Stem>`."""
    lean_src = build_dir / f"{stem}.lean"
    c_name = f"{stem}.c"
    bin_name = f"{stem}"
    lean_src.write_text(source_text, encoding="utf-8")
    t0 = time.perf_counter_ns()
    rb.run_cmd_checked(["lean", lean_src.name, "-c", c_name], cwd=build_dir, env=env, timeout=600, what=f"lean {stem}.lean")
    t_lean = time.perf_counter_ns()
    c_path = build_dir / c_name
    bin_path = build_dir / bin_name
    objects = [C_OBJECTS[name] for name in CLOSURE_SOURCES]
    rb.run_cmd_checked(
        ["leanc", *LEANC_LINK_FLAGS, c_name, *objects, "-o", bin_name],
        cwd=build_dir,
        env=env,
        timeout=600,
        what=f"leanc {stem}",
    )
    t1 = time.perf_counter_ns()
    return {
        "bin": bin_path,
        "c_path": c_path,
        "c_text": c_path.read_text(encoding="utf-8", errors="replace"),
        "lean_ms": round((t_lean - t0) / 1_000_000, 3),
        "leanc_ms": round((t1 - t_lean) / 1_000_000, 3),
        "compile_ms": round((t1 - t0) / 1_000_000, 3),
        "binary_bytes": bin_path.stat().st_size,
        "entry_c_bytes": c_path.stat().st_size,
    }


def peak_rss_kb(bin_path: Path, pin_cpu: str | None) -> int | None:
    """Peak RSS of one child execution in KiB.

    Uses `/usr/bin/time -f %M` via `run_bench.measure_peak_rss_kb` when present,
    otherwise falls back to `os.wait4` (ru_maxrss, also KiB on Linux).
    """
    measured = rb.measure_peak_rss_kb(bin_path, pin_cpu)
    if measured is not None:
        return measured
    argv = rb._pin_prefix(pin_cpu) + [str(bin_path)]
    pid = os.fork()
    if pid == 0:  # pragma: no cover - child
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, 1)
        os.dup2(devnull, 2)
        try:
            os.execvp(argv[0], argv)
        finally:
            os._exit(127)
    _, status, usage = os.wait4(pid, 0)
    if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
        raise BenchError(f"peak RSS run of {bin_path.name} failed (status {status})")
    return int(usage.ru_maxrss)


# ---------------------------------------------------------------------------
# Receipt
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="LN-G8-02 PP.ppModule fusion benchmark receipt")
    parser.add_argument("--runs", type=int, default=11, help="number of A/A and A/B rounds (gate needs >= 11)")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="receipt JSON path, relative to the repository root")
    parser.add_argument("--work-dir", type=Path, default=DEFAULT_WORK_DIR, help="scratch build directory")
    parser.add_argument("--self-test", action="store_true", help="run built-in unit checks and exit")
    return parser


def self_test() -> int:
    problems = rb.validate_result_record(
        {
            "schema_version": rb.SCHEMA_VERSION,
            "workload_id": "WL",
            "pair_id": "p",
            "pair_kind": "csimp_stock",
            "runs": 11,
            "evidence_quality": "promotion_grade",
            "gate_passed": True,
            "harness_sha256": "x",
            "reproduction_command": EXPECTED_REPRO,
            "applicable": False,
        }
    )
    if problems:
        print("self-test: schema helper broken:", problems)
        return 1
    sample = (
        "import X\n\n"
        "namespace PPModuleBench\n\n"
        "-- ppbench:shared:begin\n"
        "def shared := 1\n"
        "-- ppbench:shared:end\n"
        "-- ppbench:ref:begin\n"
        "def ref := 2\n"
        "-- ppbench:ref:end\n"
        "-- ppbench:opt:begin\n"
        "def opt := 3\n"
        "-- ppbench:opt:end\n"
        "end PPModuleBench\n"
        "def main := 4\n"
    )
    out = splice_entries(sample)
    ref = out["RefEntry"]
    opt = out["OptEntry"]
    if "def ref := 2" not in ref or "def opt := 3" in ref or "def main := 4" in ref:
        print("self-test: RefEntry splice wrong")
        return 1
    if "def opt := 3" not in opt or "def ref := 2" in opt:
        print("self-test: OptEntry splice wrong")
        return 1
    if "namespace PPModuleBench" not in ref or "end PPModuleBench" not in opt:
        print("self-test: namespace frame missing")
        return 1
    if check_opt_c("lp_LeanNative_Backend_LLVMAst_ppModuleFast(m)") or not check_opt_c("lp_LeanNative_Backend_LLVMAst_PP_ppModule(m)"):
        print("self-test: check_opt_c wrong")
        return 1
    if check_ref_c("l_String_intercalate(a, b)") or not check_ref_c("lp_LeanNative_Backend_LLVMAst_ppModuleFast(m)"):
        print("self-test: check_ref_c wrong")
        return 1
    print("self-test: PASSED")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.self_test:
        return self_test()
    if args.runs < rb.MIN_PROMOTION_RUNS:
        raise BenchError(f"--runs must be >= {rb.MIN_PROMOTION_RUNS} for a gate-passing receipt")

    repo_root = REPO_ROOT
    bench_path = repo_root / BENCH_SOURCE
    pp_path = repo_root / PP_SOURCE
    if not bench_path.exists() or not pp_path.exists():
        raise BenchError("run from a lean-native checkout that contains benchmarks/PPModuleBench.lean")

    bench_source = bench_path.read_text(encoding="utf-8")
    entries = splice_entries(bench_source)

    build_dir = args.work_dir
    build_dir.mkdir(parents=True, exist_ok=True)
    rb.write_toolchain_pin(build_dir, repo_root)
    env = lean_env(repo_root, build_dir)
    sysroot = env["LEAN_SYSROOT"]

    ir_dir = repo_root / ".lake/build/ir"
    pp_c = (ir_dir / CLOSURE_SOURCES["PP"]).read_text(encoding="utf-8", errors="replace") if (ir_dir / CLOSURE_SOURCES["PP"]).exists() else ""
    csimp = {
        "theorem": "ppModule_eq_fast",
        "pp_source_sha256": rb.sha256_file(pp_path),
        "pp_c_declares_ppModuleFast": pp_object_declares(pp_c, PP_SYMBOL),
        "pp_c_declares_old_ppModule": pp_object_declares(pp_c, "_PP_ppModule"),
    }

    deps = [
        compile_dependency_object(build_dir=build_dir, ir_dir=ir_dir, repo_root=repo_root, name=name, env=env)
        for name in CLOSURE_SOURCES
    ]

    ref_build = compile_entry(build_dir=build_dir, stem="RefEntry", source_text=entries["RefEntry"], env=env)
    opt_build = compile_entry(build_dir=build_dir, stem="OptEntry", source_text=entries["OptEntry"], env=env)

    ref_problems = check_ref_c(ref_build["c_text"])
    opt_problems = check_opt_c(opt_build["c_text"])
    csimp_check = {
        "ref_entry_calls_intercalate": INTERCALATE_SYMBOL in ref_build["c_text"],
        "ref_entry_rewritten_to_ppModuleFast": PP_SYMBOL in ref_build["c_text"],
        "opt_entry_calls_ppModuleFast": PP_SYMBOL in opt_build["c_text"],
        "opt_entry_calls_unfused_ppModule": PP_OLD_SYMBOL in opt_build["c_text"],
        "ref_problems": ref_problems,
        "opt_problems": opt_problems,
        "passed": not ref_problems and not opt_problems,
    }
    if ref_problems or opt_problems:
        raise BenchError("CSIMP rewrite check failed: " + "; ".join(ref_problems + opt_problems))

    # Fixture CLI self-check: the repository fixture module, compiled as-is,
    # must report the same digest for `ref` and `opt`.
    fixture_build = compile_entry(build_dir=build_dir, stem="PPModuleBench", source_text=bench_source, env=env)
    cli_proc_ref = rb.run_cmd([str(fixture_build["bin"]), "ref"], cwd=build_dir, env=env, timeout=600)
    cli_proc_opt = rb.run_cmd([str(fixture_build["bin"]), "opt"], cwd=build_dir, env=env, timeout=600)
    cli_ref = rb.parse_bench_stdout(cli_proc_ref.stdout or "", cli_proc_ref.returncode)
    cli_opt = rb.parse_bench_stdout(cli_proc_opt.stdout or "", cli_proc_opt.returncode)
    if cli_ref != cli_opt or cli_ref[1] != 0 or cli_ref[0] != 1:
        raise BenchError(f"fixture CLI self-check failed: ref={cli_ref} opt={cli_opt}")

    pin_cpu = rb.pick_cpu()
    bench = rb.interleaved_benchmark(ref_build["bin"], opt_build["bin"], args.runs, pin_cpu)
    rss_ref = peak_rss_kb(ref_build["bin"], pin_cpu)
    rss_opt = peak_rss_kb(opt_build["bin"], pin_cpu)

    env_info = rb.collect_environment(repo_root, repo_root / ".lake/build/bin/lean-native")
    clean_tree, clean_reason = rb.git_clean_tree(repo_root)
    if clean_tree:
        extra_proc = rb.run_cmd(
            ["git", "status", "--porcelain", "--", str(BENCH_SOURCE), "benchmarks/run_pp_fusion_bench.py"],
            cwd=repo_root,
            timeout=30,
        )
        if extra_proc.returncode != 0 or (extra_proc.stdout or "").strip():
            clean_tree = False
            clean_reason = "dirty or untracked benchmark input: " + ((extra_proc.stdout or "").strip() or "git status failed")
        else:
            tracked_proc = rb.run_cmd(
                ["git", "ls-files", "--error-unmatch", "--", str(BENCH_SOURCE), "benchmarks/run_pp_fusion_bench.py"],
                cwd=repo_root,
                timeout=30,
            )
            if tracked_proc.returncode != 0:
                clean_tree = False
                clean_reason = "untracked benchmark fixture or harness"
    head = rb.git_head(repo_root)
    base_proc = rb.run_cmd(["git", "merge-base", "HEAD", "origin/main"], cwd=repo_root, timeout=30)
    git_base = base_proc.stdout.strip() if base_proc.returncode == 0 else None

    observed_work_units = bench["correctness"].get("work_units")
    observed_digest = bench["correctness"].get("digest_u64")
    if observed_work_units != 1:
        raise BenchError(f"timed work_units must be 1, got {observed_work_units}")
    if observed_digest != cli_ref[2]:
        raise BenchError(f"timed digest {observed_digest} != fixture CLI digest {cli_ref[2]}")

    record: dict[str, Any] = {
        "schema_version": rb.SCHEMA_VERSION,
        "generated_at_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "suite": "single",
        "runs": args.runs,
        "workload_id": "WL-COMPILER-PPMODULE",
        "workload_name": "LLVMAst.PP.ppModule printer round-trip workload",
        "source_path": str(PP_SOURCE),
        "source_sha256": csimp["pp_source_sha256"],
        "pair_id": "pp-fusion-csimp",
        "pair_kind": "csimp_stock",
        "description": "PP.ppModule (@[csimp] ppModule_eq_fast -> ppModuleFast accumulator fusion) versus the inline String.intercalate reference printer, 5000-function LLVMModule fixture, 50 render+digest rounds per invocation",
        "applicable": True,
        "gate_passed": bench["gate"]["passed"],
        "evidence_quality": "promotion_grade" if (args.runs >= rb.MIN_PROMOTION_RUNS and clean_tree) else "exploratory",
        "tree_clean": clean_tree,
        "tree_clean_detail": clean_reason,
        "git_head": head,
        "git_base": git_base,
        "environment": env_info,
        "ref": {"label": "inline String.intercalate reference printer (PPModuleBench.ppModuleUnfusedRef)", "variant": "RefEntry"},
        "opt": {"label": "PP.ppModule rewritten by @[csimp] ppModule_eq_fast to ppModuleFast", "variant": "OptEntry"},
        "compile_command_ref": "lean RefEntry.lean -c RefEntry.c && leanc -O3 -mbranches-within-32B-boundaries RefEntry.c PP.o Syntax.o TargetIR.o -o RefEntry",
        "compile_command_opt": "lean OptEntry.lean -c OptEntry.c && leanc -O3 -mbranches-within-32B-boundaries OptEntry.c PP.o Syntax.o TargetIR.o -o OptEntry",
        "compile_ref_ms": ref_build["compile_ms"],
        "compile_opt_ms": opt_build["compile_ms"],
        "compile_breakdown_ms": {
            "ref_lean_ms": ref_build["lean_ms"],
            "ref_leanc_ms": ref_build["leanc_ms"],
            "opt_lean_ms": opt_build["lean_ms"],
            "opt_leanc_ms": opt_build["leanc_ms"],
            "dependency_objects": deps,
        },
        "code_size_ref_bytes": ref_build["binary_bytes"],
        "code_size_opt_bytes": opt_build["binary_bytes"],
        "code_size": {
            "ref_binary_bytes": ref_build["binary_bytes"],
            "opt_binary_bytes": opt_build["binary_bytes"],
            "ref_entry_c_bytes": ref_build["entry_c_bytes"],
            "opt_entry_c_bytes": opt_build["entry_c_bytes"],
            "fact": "code size is the linked single-entry executable; the shared PP.o/Syntax.o/TargetIR.o closure is identical for both entries",
        },
        "peak_rss_ref_kb": rss_ref,
        "peak_rss_opt_kb": rss_opt,
        "aa_ref1_median_ns": bench["aa_ref1_median_ns"],
        "aa_ref2_median_ns": bench["aa_ref2_median_ns"],
        "aa_spread_permille": bench["aa_spread_permille"],
        "ab_ref_median_ns": bench["ab_ref_median_ns"],
        "ab_opt_median_ns": bench["ab_opt_median_ns"],
        "ab_gain_permille": bench["ab_gain_permille"],
        "speedup_ratio": bench["speedup_ratio"],
        "work_units": observed_work_units,
        "digest_u64": observed_digest,
        "cert_check_ms": None,
        "cert_check_kind": None,
        "validator_smoke_ms": None,
        "validator_smoke_kind": None,
        "correctness": {
            **bench["correctness"],
            "fixture_cli_ref": {"work_units": cli_ref[0], "error_count": cli_ref[1], "digest_u64": cli_ref[2]},
            "fixture_cli_opt": {"work_units": cli_opt[0], "error_count": cli_opt[1], "digest_u64": cli_opt[2]},
            "fixture_output_bytes_per_round": 3684344,
        },
        "raw_samples": bench["raw_samples"],
        "gate": bench["gate"],
        "stderr_notes": bench["stderr_notes"],
        "harness_sha256": rb.sha256_file(Path(__file__).resolve()),
        "benchmark_source_sha256": rb.sha256_text(bench_source),
        "reproduction_command": EXPECTED_REPRO,
        "csimp_check": csimp_check,
        "csimp_verification": csimp,
        "fixture": {
            "functions": 5000,
            "globals": 3,
            "externs": 1,
            "blocks_per_function": 3,
            "rounds_per_invocation": 50,
            "digest": "64-bit FNV-1a over every rendered byte, XOR-mixed with the round index times 0x9E3779B97F4A7C15",
        },
        "build": {
            "toolchain": "lean / leanc from lean-toolchain; clang --sysroot $LEAN_SYSROOT -O3 -DNDEBUG -DLEAN_EXPORTING",
            "shared_objects": list(C_OBJECTS.values()),
            "work_dir": str(build_dir),
            "pin_cpu": pin_cpu,
        },
    }

    if record["correctness"].get("work_units") != 1:
        raise BenchError("work_units must be 1")

    out_path = args.out if args.out.is_absolute() else repo_root / args.out
    rb.write_json(out_path, record)
    print(f"wrote {out_path}")
    print(
        f"ref {rb.format_ns(record['ab_ref_median_ns'])} opt {rb.format_ns(record['ab_opt_median_ns'])} "
        f"gain {record['ab_gain_permille']} permille speedup {record['speedup_ratio']} "
        f"gate {'PASSED' if record['gate_passed'] else 'FAILED'} ({record['gate']['reason']})"
    )
    return 0 if record["gate_passed"] else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except BenchError as exc:
        print(f"error: {exc}", file=sys.stderr)
        raise SystemExit(2)
