#!/usr/bin/env python3
"""Declarative single-guard mutation harness over fail-closed boundaries (LN-B2).

Every catalog entry weakens exactly one fail-closed guard in `LCNFIngest`, `RuntimeAbi`,
`VeIRValidator`, or `Lint/TrustedGate`. Each mutant is compiled in an isolated temp-dir overlay
(the working tree is never written) on top of the prebuilt `.lake` oleans, then
`LeanNative/Tests/GuardMutation/FailClosedGuards.lean` is elaborated against it: some `#guard`
must fail. A surviving mutant, a mutant that no longer compiles, or a stale/ambiguous guard
pattern fails the run.

Usage:
  python3 scripts/check_guard_mutation.py [--json] [-j N]
  python3 scripts/check_guard_mutation.py --self-test
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = "LeanNative/Tests/GuardMutation/FailClosedGuards.lean"
INGEST = "LeanNative/IR/LCNFIngest.lean"
ABI = "LeanNative/Backend/RuntimeAbi.lean"
VEIR = "LeanNative/Backend/VeIRValidator.lean"
GATE = "LeanNative/Lint/TrustedGate.lean"
TARGETS = (INGEST, ABI, VEIR, GATE)


@dataclass(frozen=True)
class Mutant:
    ident: str
    path: str
    find: str
    replace: str


ABI_CHECK = "abi.paramTys == argTys && abi.retTy == retTy"
SHIFT_OK = "if (clampWidth w b).ult (widthBound64 w) then\n          some (bindVeIR env dst (.bits w (clampWidth w "
SORRY_CHECK = 'if hasStrictWord line "sorry" || hasWord line "admit" || hasSubstr line "sorryAx" then'

CATALOG: tuple[Mutant, ...] = (
    Mutant("ingest-float-accepted", INGEST, "n == `Float || n == `Float32 then", "false then"),
    Mutant("ingest-float32-accepted", INGEST, "n == `Float || n == `Float32 then", "n == `Float then"),
    Mutant("ingest-policy-decl-accepted", INGEST, "if !decl.safe then", "if false then"),
    Mutant("ingest-large-nat-truncated", INGEST, "if n < 2 ^ 31 then", "if true then"),
    Mutant("ingest-nat-bound-off-by-one", INGEST, "if n < 2 ^ 31 then", "if n ≤ 2 ^ 31 then"),
    Mutant("abi-unregistered-accepted", ABI, "| none => false", "| none => true"),
    Mutant("abi-params-unchecked", ABI, ABI_CHECK, "abi.retTy == retTy"),
    Mutant("abi-arity-only", ABI, ABI_CHECK, "abi.paramTys.length == argTys.length && abi.retTy == retTy"),
    Mutant("abi-ret-unchecked", ABI, ABI_CHECK, "abi.paramTys == argTys"),
    Mutant("veir-shl-overshift-wraps", VEIR, SHIFT_OK + "(a <<<", "if true then\n          some (bindVeIR env dst (.bits w (clampWidth w (a <<<"),
    Mutant("veir-lshr-overshift-wraps", VEIR, SHIFT_OK + "((clampWidth w a) >>>", "if true then\n          some (bindVeIR env dst (.bits w (clampWidth w ((clampWidth w a) >>>"),
    Mutant("veir-ashr-overshift-wraps", VEIR, SHIFT_OK + "((signExtendWidth", "if true then\n          some (bindVeIR env dst (.bits w (clampWidth w ((signExtendWidth"),
    Mutant("veir-poison-reg-defined", VEIR, "| .poison => some .poison", "| .poison => some (.bits w 0#64)"),
    Mutant("veir-poison-const-defined", VEIR, "if w.bits ≤ 64 then some .poison else none", "if w.bits ≤ 64 then some (.bits w 0#64) else none"),
    Mutant("veir-binop-poison-dropped", VEIR, "(f a b))))\n      | _, _ => some (bindVeIR env dst .poison)", "(f a b))))\n      | _, _ => some (bindVeIR env dst (.bits w 0#64))"),
    Mutant("veir-udiv-zero-defined", VEIR, "if clampWidth w b == 0#64 then none -- division by 0", "if false then none -- division by 0"),
    Mutant("veir-udiv-poison-divisor", VEIR, "| _, .poison => none --", "| _, .poison => some (bindVeIR env dst .poison) --"),
    Mutant("veir-urem-zero-defined", VEIR, "if clampWidth w b == 0#64 then none\n", "if false then none\n"),
    Mutant("gate-bare-sorry-missed", GATE, SORRY_CHECK, 'if hasWord line "admit" || hasSubstr line "sorryAx" then'),
    Mutant("gate-sorryax-missed", GATE, SORRY_CHECK, 'if hasStrictWord line "sorry" || hasWord line "admit" then'),
    Mutant("gate-forbidden-tcb-emptied", GATE, '["native_decide", "ofReduceBool", "ofReduceNat", "trustCompiler"]', "[]"),
    Mutant("gate-word-markers-dropped", GATE, '["partial", "unsafe", "axiom", "opaque", "extern", "implemented_by"]', '["axiom", "extern", "implemented_by"]'),
    Mutant("gate-bv-decide-unmarked", GATE, '["panic!", "panic", "unreachable!", "bv_decide"]', '["panic!", "panic", "unreachable!"]'),
    Mutant("gate-layering-disabled", GATE, "if !isCoreModulePath relPath then return []", "if true then return []"),
    Mutant("gate-layering-exact-only", GATE, 'modName == p || modName.startsWith (p ++ ".")', "modName == p"),
    Mutant("gate-cuda-import-allowed", GATE, '  , "LeanNative.CUDA"\n', ""),
)


def pattern_issues(root: Path, catalog: tuple[Mutant, ...]) -> list[str]:
    """Every guard pattern must match exactly one site, else the catalog is stale or ambiguous."""
    issues = []
    for m in catalog:
        src = root / m.path
        hits = src.read_text().count(m.find) if src.is_file() else 0
        if hits != 1:
            issues.append(f"{m.ident}: pattern matches {hits} sites in {m.path} (expected exactly 1)")
        elif m.find == m.replace:
            issues.append(f"{m.ident}: replacement is identical to the guard")
    return issues


def lean_toolchain(root: Path) -> tuple[str, str]:
    def lake_env(*cmd: str) -> str:
        return subprocess.run(["lake", "env", *cmd], cwd=root, check=True,
                              capture_output=True, text=True).stdout.strip()
    return lake_env("which", "lean"), lake_env("printenv", "LEAN_PATH")


def check_overlay(root: Path, lean: str, lean_path: str, overrides: dict[str, str]) -> tuple[str, str]:
    """Compile `overrides` into a temp overlay, then elaborate the fixture against it.

    Returns `(status, log)` with status `pass`, `fail` (some `#guard` failed), or `invalid`
    (the overlay module itself does not compile).
    """
    build = root / ".lake/build/lib/lean"
    with tempfile.TemporaryDirectory(prefix="ln-guard-mut-") as tmp:
        src, out = Path(tmp, "src"), Path(tmp, "out")
        # Lean resolves a package root from one search-path entry, so mirror the prebuilt
        # `LeanNative` oleans as symlinks and shadow only the overridden modules.
        for dirpath, _, names in os.walk(build):
            rel_dir = Path(dirpath).relative_to(build)
            (out / rel_dir).mkdir(parents=True, exist_ok=True)
            for name in names:
                (out / rel_dir / name).symlink_to(Path(dirpath, name))
        rest = [p for p in lean_path.split(os.pathsep) if Path(p).resolve() != build.resolve()]
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(out), *rest]))
        for rel, text in overrides.items():
            mod = src / rel
            mod.parent.mkdir(parents=True, exist_ok=True)
            mod.write_text(text)
            olean = (out / rel).with_suffix(".olean")
            for stale in olean.parent.glob(olean.stem + ".*"):
                stale.unlink()
            res = subprocess.run([lean, f"--root={src}", "-o", str(olean), str(mod)],
                                 env=env, capture_output=True, text=True)
            if res.returncode != 0:
                return "invalid", (res.stdout + res.stderr)[-2000:]
        res = subprocess.run([lean, str(root / FIXTURE)], env=env, capture_output=True, text=True)
        return ("pass" if res.returncode == 0 else "fail"), (res.stdout + res.stderr)[-2000:]


def run_mutant(root: Path, lean: str, lean_path: str, m: Mutant) -> dict:
    start = time.monotonic()
    original = (root / m.path).read_text()
    status, log = check_overlay(root, lean, lean_path, {m.path: original.replace(m.find, m.replace, 1)})
    verdict = {"fail": "killed", "pass": "survived", "invalid": "invalid"}[status]
    return {"id": m.ident, "path": m.path, "verdict": verdict,
            "seconds": round(time.monotonic() - start, 2), "log": "" if verdict == "killed" else log}


def summarize(total: int, stale: list[str], baseline: str, results: list[dict]) -> dict:
    """Single verdict rule: baseline passes, no stale pattern, and every mutant killed."""
    killed = sum(r["verdict"] == "killed" for r in results)
    survivors = [r["id"] for r in results if r["verdict"] != "killed"]
    ok = baseline == "pass" and not stale and killed == total and not survivors
    return {"ok": ok, "total": total, "killed": killed, "survivors": survivors,
            "stale": stale, "baseline": baseline, "mutants": results}


def sweep(root: Path, catalog: tuple[Mutant, ...], jobs: int) -> dict:
    start = time.monotonic()
    stale = pattern_issues(root, catalog)
    lean, lean_path = lean_toolchain(root)
    base_status, base_log = check_overlay(root, lean, lean_path, {p: (root / p).read_text() for p in TARGETS})
    results: list[dict] = []
    if base_status == "pass" and not stale:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(lambda m: run_mutant(root, lean, lean_path, m), catalog))
    report = summarize(len(catalog), stale, base_status, results)
    if base_status != "pass":
        report["baseline_log"] = base_log
    report["seconds"] = round(time.monotonic() - start, 2)
    return report


def self_test(root: Path) -> list[str]:
    errors = []
    files = {m.path for m in CATALOG}
    if len(CATALOG) < 12 or files != set(TARGETS):
        errors.append(f"catalog must hold >= 12 mutants over {TARGETS}; has {len(CATALOG)} over {sorted(files)}")
    if len({m.ident for m in CATALOG}) != len(CATALOG):
        errors.append("mutant identifiers are not unique")
    errors += pattern_issues(root, CATALOG)
    absent = Mutant("synthetic-stale", ABI, "-- guard pattern absent from the tree", "")
    ambiguous = Mutant("synthetic-ambiguous", ABI, "lean_native_rt_", "")
    if len(pattern_issues(root, (absent, ambiguous))) != 2:
        errors.append("stale/ambiguous guard patterns were not rejected")
    lean, lean_path = lean_toolchain(root)
    base_status, base_log = check_overlay(root, lean, lean_path, {p: (root / p).read_text() for p in TARGETS})
    if base_status != "pass":
        errors.append(f"baseline overlay does not pass: {base_status}\n{base_log}")
    survivor = Mutant("synthetic-survivor", ABI, "def toLLVMExtern", "-- inert edit\ndef toLLVMExtern")
    killer = next(m for m in CATALOG if m.ident == "abi-unregistered-accepted")
    results = [run_mutant(root, lean, lean_path, m) for m in (survivor, killer)]
    verdicts = [r["verdict"] for r in results]
    if verdicts != ["survived", "killed"]:
        errors.append(f"synthetic survivor/killer misclassified: {verdicts}")
    if exit_code(summarize(2, [], "pass", results)) == 0:
        errors.append("a surviving mutant did not produce a non-zero exit code")
    if exit_code(summarize(1, [], "pass", results[1:])) != 0:
        errors.append("an all-killed catalog did not produce a zero exit code")
    return errors


def exit_code(report: dict) -> int:
    return 0 if report["ok"] else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true", help="validate catalog, baseline, and survivor detection")
    ap.add_argument("--json", action="store_true", help="emit a JSON report")
    ap.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))
    args = ap.parse_args()
    if args.self_test:
        errors = self_test(ROOT)
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        print("guard-mutation self-test:", "FAIL" if errors else "OK")
        return 1 if errors else 0
    report = sweep(ROOT, CATALOG, max(1, args.jobs))
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for issue in report["stale"]:
            print(f"STALE {issue}")
        for r in report["mutants"]:
            print(f"{r['verdict'].upper():8} {r['id']:30} {r['path']} ({r['seconds']}s)")
        print(f"baseline: {report['baseline']}; killed {report['killed']}/{report['total']}; "
              f"survivors: {report['survivors'] or 'none'}; {report['seconds']}s")
    return exit_code(report)


if __name__ == "__main__":
    sys.exit(main())
