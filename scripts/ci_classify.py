#!/usr/bin/env python3
"""Classify CI path sets: docs-only allowlist and transitive opt-in cones.

Stdlib only. Changed paths come from
``git diff -z --no-renames --name-only <base> HEAD`` so a rename reports both
the old and the new path (NUL-separated, so names are never workflow commands).
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from collections import deque
from pathlib import Path

IMPORT_RE = re.compile(r"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_'.]+)", re.MULTILINE)

OPTIN_ROOTS = {
    "amdgpu": "LeanNativeAMDGPU",
    "cuda": "LeanNativeCUDA",
    "metal": "LeanNativeMetal",
    "tpu": "LeanNativeTPU",
    "embedded": "LeanNativeEmbedded",
    "spirv": "LeanNativeSPIRV",
    "gpu": "LeanNativeGPU",
}

OPTIN_PREFIXES = {
    "amdgpu": "LeanNative/AMDGPU/",
    "cuda": "LeanNative/CUDA/",
    "metal": "LeanNative/Metal/",
    "tpu": "LeanNative/TPU/",
    "embedded": "LeanNative/Embedded/",
    "spirv": "LeanNative/SPIRV/",
    "gpu": "LeanNative/GPU/",
}

GLOBAL_OPTIN = {
    "lakefile.lean",
    "lean-toolchain",
    "lake-manifest.json",
    ".github/workflows/ci.yml",
    "scripts/ci_classify.py",
}

BRIDGE_EXACT = {
    "LeanNative/Semantics/ExprDenote.lean",
    "scripts/check_amdgpu_isa_sync.py",
    "LeanNative/Backend/TargetIR.lean",
    "LeanNative/Backend/LLVMAst.lean",
    "LeanNative/IR/Types.lean",
    "LeanNative/Backend/Semantics.lean",
    "LeanNative/Spec.lean",
}

DOCS_EXT = {".md", ".svg", ".png"}
CODE_EXT = {".lean", ".c", ".h", ".py", ".yml", ".yaml", ".toml", ".json", ".sh"}


def log_path(path: str) -> None:
    """Log a filename without raw ``::`` (workflow-command injection)."""
    safe = path.replace("::", ": :")
    print(f"classify-path: {safe}")


def module_to_rel(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def load_import_graph(root: Path) -> dict[str, list[str]]:
    """Map each ``*.lean`` path to the repo-relative paths it imports."""
    graph: dict[str, list[str]] = {}
    for path in root.rglob("*.lean"):
        rel = path.relative_to(root).as_posix()
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            graph[rel] = []
            continue
        deps = []
        for match in IMPORT_RE.finditer(text):
            dep = module_to_rel(match.group(1))
            deps.append(dep)
        graph[rel] = deps
    return graph


def transitive_closure(graph: dict[str, list[str]], starts: list[str]) -> set[str]:
    seen: set[str] = set(starts)
    queue: deque[str] = deque(starts)
    while queue:
        current = queue.popleft()
        for dep in graph.get(current, []):
            if dep not in seen:
                seen.add(dep)
                queue.append(dep)
    return seen


def is_docs_only_path(path: str) -> bool:
    name = Path(path).name
    if name == "TRUSTED.md" or path == "TRUSTED.md":
        return False
    suffix = Path(path).suffix.lower()
    if suffix in CODE_EXT:
        return False
    if path == "logo.svg":
        return True
    if "/" not in path and suffix == ".md":
        return True
    top = path.split("/", 1)[0]
    if top in {"docs", "SPEC_CARDS"} and suffix in DOCS_EXT:
        return True
    return False


def is_bridge_path(path: str) -> bool:
    name = Path(path).name
    if path.startswith("scripts/") and name.startswith("check_") and name.endswith("_bridge_sync.py"):
        return True
    if path == "verification" or path.startswith("verification/"):
        return True
    if path in BRIDGE_EXACT:
        return True
    if path.startswith(("LeanNative/Backend/LLVMAst/", "LeanNative/AMDGPU/")):
        return True
    return False


def is_benchmark_path(path: str) -> bool:
    if path == "LeanNative/Driver/Optimize.lean":
        return True
    return path == "benchmarks" or path.startswith("benchmarks/")


def classify(files: list[str], event_name: str, graph: dict[str, list[str]]) -> dict[str, bool]:
    nonempty = [f for f in files if f]
    docs_only = (
        event_name == "pull_request"
        and len(nonempty) > 0
        and all(is_docs_only_path(f) for f in nonempty)
    )
    cones = {
        key: transitive_closure(
            graph,
            [f"{mod}.lean"] + [rel for rel in graph if rel.startswith(OPTIN_PREFIXES[key])],
        )
        for key, mod in OPTIN_ROOTS.items()
    }
    optin = {key: False for key in OPTIN_ROOTS}
    bridges = False
    benchmark = False
    force_all = False
    for path in nonempty:
        if path in GLOBAL_OPTIN:
            force_all = True
        for key, cone in cones.items():
            if path in cone or path.startswith(OPTIN_PREFIXES[key]):
                optin[key] = True
        if is_bridge_path(path):
            bridges = True
        if is_benchmark_path(path):
            benchmark = True
    if force_all:
        optin = {key: True for key in OPTIN_ROOTS}
    optin_any = any(optin.values())
    tier1 = event_name in {"push", "schedule", "workflow_dispatch"} or optin_any or bridges or benchmark
    if event_name != "pull_request":
        docs_only = False
    return {
        "docs_only": docs_only,
        "optin_cuda": optin["cuda"],
        "optin_amdgpu": optin["amdgpu"],
        "optin_metal": optin["metal"],
        "optin_tpu": optin["tpu"],
        "optin_embedded": optin["embedded"],
        "optin_spirv": optin["spirv"],
        "optin_gpu": optin["gpu"],
        "optin_any": optin_any,
        "bridges": bridges,
        "benchmark": benchmark,
        "tier1": tier1,
    }


def git_nul_paths(argv: list[str]) -> list[str]:
    proc = subprocess.run(argv, check=True, capture_output=True)
    return [part.decode("utf-8", errors="surrogateescape") for part in proc.stdout.split(b"\0") if part]


def git_changed_paths(base: str) -> list[str]:
    return git_nul_paths(["git", "diff", "-z", "--no-renames", "--name-only", base, "HEAD"])


def emit_github_output(result: dict[str, bool]) -> None:
    out_path = os.environ.get("GITHUB_OUTPUT")
    lines = [f"{key}={'true' if value else 'false'}" for key, value in result.items()]
    text = "\n".join(lines) + "\n"
    if out_path:
        with open(out_path, "a", encoding="utf-8") as handle:
            handle.write(text)
    else:
        sys.stdout.write(text)


def self_test(root: Path) -> None:
    graph = load_import_graph(root)
    embedded = transitive_closure(graph, ["LeanNativeEmbedded.lean"])
    for required in (
        "LeanNative/Embedded/Freestanding.lean",
        "LeanNative/Backend/LLVMAst.lean",
        "LeanNative/Backend/TargetIR.lean",
    ):
        if required not in embedded:
            raise SystemExit(f"embedded cone missing {required}")

    cases = [
        (["TRUSTED.md", "docs/TRUSTED_MOVED.md"], {"docs_only": False}),
        (["SPEC_CARDS/Evil.lean"], {"docs_only": False}),
        (["docs/evil.c"], {"docs_only": False}),
        ([".github/workflows/roadmap-conformance.yml", "docs/rc.md"], {"docs_only": False}),
        (
            [
                "README.md",
                "SPEC_CARDS/WAVE1B_LNIR0_OMNIEVAL.md",
                "docs/TRUSTED_BASE.md",
                "logo.svg",
            ],
            {"docs_only": True},
        ),
        (
            ["LeanNative/Backend/LLVMAst.lean"],
            {"optin_embedded": True, "bridges": True},
        ),
        (["LeanNative/Spec.lean"], {"bridges": True}),
        (["LeanNative/Semantics/ExprDenote.lean"], {"bridges": True, "tier1": True}),
        (["LeanNative/AMDGPU/AMDGCNMachine.lean"], {"optin_amdgpu": True, "bridges": True}),
        (["scripts/check_amdgpu_isa_sync.py"], {"bridges": True}),
    ]
    for files, expect in cases:
        got = classify(files, "pull_request", graph)
        for key, value in expect.items():
            if got[key] is not value:
                raise SystemExit(f"{files}: {key}={got[key]!r} expected {value!r} full={got}")
    # Non-PR events are never docs-only, even for an allowlisted path set.
    push = classify(["README.md"], "push", graph)
    if push["docs_only"]:
        raise SystemExit("push event must not be docs_only")
    empty = classify([], "pull_request", graph)
    if empty["docs_only"]:
        raise SystemExit("empty file set must not be docs_only")
    unimported = classify(["LeanNative/CUDA/NewUnimported.lean"], "pull_request", graph)
    if not (unimported["optin_cuda"] and unimported["tier1"]):
        raise SystemExit(f"unimported cuda file: {unimported}")
    deleted_root = classify(["LeanNativeCUDA.lean"], "pull_request", {})
    if not deleted_root["optin_cuda"]:
        raise SystemExit(f"deleted cuda root: {deleted_root}")
    spirv_unimported = classify(["LeanNative/SPIRV/NewUnimported.lean"], "pull_request", graph)
    if not (spirv_unimported["optin_spirv"] and spirv_unimported["tier1"]
            and not spirv_unimported["optin_cuda"]):
        raise SystemExit(f"unimported spirv file: {spirv_unimported}")
    gpu_unimported = classify(["LeanNative/GPU/NewUnimported.lean"], "pull_request", graph)
    if not (gpu_unimported["optin_gpu"] and gpu_unimported["tier1"]
            and not gpu_unimported["optin_spirv"]):
        raise SystemExit(f"unimported gpu file: {gpu_unimported}")
    spirv_root = classify(["LeanNativeSPIRV.lean"], "pull_request", {})
    if not spirv_root["optin_spirv"]:
        raise SystemExit(f"spirv root: {spirv_root}")
    gpu_root = classify(["LeanNativeGPU.lean"], "pull_request", {})
    if not gpu_root["optin_gpu"]:
        raise SystemExit(f"gpu root: {gpu_root}")
    spirv_dep = classify(
        ["LeanNative/GPU/Tile/NewDep.lean"],
        "pull_request",
        {"LeanNativeGPU.lean": ["LeanNative/GPU/Tile/NewDep.lean"]},
    )
    if not spirv_dep["optin_gpu"]:
        raise SystemExit(f"deleted gpu imported dep: {spirv_dep}")
    deleted_dep = classify(
        ["LeanNative/Backend/DeletedDep.lean"],
        "pull_request",
        {"LeanNativeEmbedded.lean": ["LeanNative/Backend/DeletedDep.lean"]},
    )
    if not deleted_dep["optin_embedded"]:
        raise SystemExit(f"deleted imported dep: {deleted_dep}")
    sample = "public import Foo.Bar\nprivate meta import all Foo.Baz\n"
    extracted = [module_to_rel(m.group(1)) for m in IMPORT_RE.finditer(sample)]
    if extracted != ["Foo/Bar.lean", "Foo/Baz.lean"]:
        raise SystemExit(f"IMPORT_RE extracted {extracted}")
    print("ci_classify self-test OK")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--root", default=".", help="repository root")
    parser.add_argument("--event", default=os.environ.get("EVENT_NAME", "pull_request"))
    parser.add_argument("--base", default=os.environ.get("BASE_SHA", ""))
    parser.add_argument("--files", nargs="*", help="explicit paths (tests); skips git")
    args = parser.parse_args(argv)
    root = Path(args.root).resolve()
    if args.self_test:
        self_test(root)
        return 0
    graph = load_import_graph(root)
    if args.files is not None and len(args.files) > 0:
        files = args.files
    elif args.event == "pull_request":
        if not args.base:
            print("BASE_SHA is required for pull_request", file=sys.stderr)
            return 2
        files = git_changed_paths(args.base)
    else:
        before = os.environ.get("BEFORE_SHA", "")
        if before and set(before) != {"0"}:
            try:
                files = git_changed_paths(before)
            except subprocess.CalledProcessError:
                files = git_nul_paths(["git", "ls-files", "-z"])
        else:
            files = git_nul_paths(["git", "ls-files", "-z"])
    for path in files:
        log_path(path)
    result = classify(files, args.event, graph)
    emit_github_output(result)
    print(
        "docs_only={docs_only} optin={optin_any} bridges={bridges} "
        "benchmark={benchmark} tier1={tier1}".format(
            **{k: str(v).lower() for k, v in result.items()}
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
