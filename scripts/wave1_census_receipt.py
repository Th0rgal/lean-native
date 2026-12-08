#!/usr/bin/env python3
"""Aggregate `scripts/wave1_census.sh` outputs into `docs/WAVE1_CENSUS_RECEIPT.json`.

usage: wave1_census_receipt.py <out.json> <name>=<census.jsonl>@<repo-url>@<commit> ...

Coverage is `proved / (proved + fallback)` over every declaration the hybrid backend classifies,
summed across modules. A module that timed out or failed to elaborate is listed under `errors`
and contributes nothing to either count; the receipt fails (`ok = false`) if any module errored
or a project is at or below the threshold.
"""
from __future__ import annotations

import collections
import json
import subprocess
import sys
from pathlib import Path

THRESHOLD_PCT = 80.0


def project(name: str, path: str, repo: str, commit: str) -> dict:
    rows = [json.loads(line) for line in Path(path).read_text().splitlines() if line.strip()]
    rows.sort(key=lambda r: r["module"])
    proved = sum(r.get("proved_count", 0) for r in rows)
    fallback = sum(r.get("fallback_count", 0) for r in rows)
    reasons = collections.Counter(f["reason"] for r in rows for f in r.get("fallbacks", []))
    missing = collections.Counter(m for r in rows for m in r.get("missing_shims", []))
    acceptance = sorted({r["acceptance"] for r in rows if "acceptance" in r})
    pct = round(100.0 * proved / max(1, proved + fallback), 2)
    return {
        "project": name,
        "repo": repo,
        "commit": commit,
        "modules": len(rows),
        "proved": proved,
        "fallback": fallback,
        "coverage_pct": pct,
        "above_threshold": pct > THRESHOLD_PCT,
        "acceptance": acceptance,
        "errors": [{"module": r["module"], "error": r["error"]} for r in rows if "error" in r],
        "fallback_reasons": dict(reasons.most_common()),
        "missing_runtime_shims": dict(missing.most_common()),
        "per_module": [
            {
                "module": r["module"],
                "proved": r.get("proved_count", 0),
                "fallback": r.get("fallback_count", 0),
                "seconds": r.get("seconds"),
                **({"retried": True} if r.get("retried") else {}),
                **({"error": r["error"]} if "error" in r else {}),
            }
            for r in rows
        ],
    }


def main(argv: list[str]) -> int:
    out = Path(argv[1])
    projects = []
    for spec in argv[2:]:
        name, rest = spec.split("=", 1)
        path, repo, commit = rest.split("@", 2)
        projects.append(project(name, path, repo, commit))
    root = Path(__file__).resolve().parent.parent
    head = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    receipt = {
        "schema": "lean-native/wave1-census/v1",
        "lean_native_base_commit": head,
        "backend": "hybrid",
        "threshold_pct": THRESHOLD_PCT,
        "command": "scripts/wave1_census.sh <root> <out.jsonl> <src-dirs> (3 jobs, 45 s per module, timeouts retried once alone)",
        "ok": all(p["above_threshold"] and not p["errors"] for p in projects),
        "projects": projects,
    }
    out.write_text(json.dumps(receipt, indent=2) + "\n")
    for p in projects:
        print(f"[census] {p['project']}: {p['proved']}/{p['proved'] + p['fallback']} "
              f"= {p['coverage_pct']}% over {p['modules']} modules, errors={len(p['errors'])}")
    return 0 if receipt["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
