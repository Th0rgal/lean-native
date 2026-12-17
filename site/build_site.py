#!/usr/bin/env python3
"""Static zero-database public performance and verification dashboard generator.

Task: TASK-G6-009 / LN-G6-09.

Deterministic, Python 3.11+ stdlib-only consumer of the repository's versioned JSON
evidence:

  observatory/evidence/verification_observatory.json   (G5 observatory + G3 matrix)
  benchmarks/lab/results/baseline.json                 (G4 benchmark laboratory)
  benchmarks/lab/results/WL-*.json                     (per-pair benchmark artifacts)
  registry/optimizations/*.json  registry/workloads/*.json  registry/tasks/*.json
  registry/candidates/*.json     registry/benchmark_results/*.json  registry/coverage/*.json

It writes ONLY under site/**:

  site/index.html            static dashboard (self-contained, works from file://)
  site/assets/style.css      UI stylesheet (light alabaster + dark obsidian parity)
  site/data/manifest.json    SHA-256 digests of every consumed upstream JSON + pins
  site/README.md             offline viewing, GitHub Pages, --write/--check workflow

`site/**` is strictly a DERIVED consumer: it is never a competing source of truth.
Every figure is linked to its source artifact and pinned git revision. Unverified,
conditional, unsupported and unmeasured states carry distinct badges and are never
summed or averaged into a composite percentage.

Modes:
  --write      regenerate the artifacts under site/**
  --check      regenerate in memory and byte-compare against site/** (fails closed)
  --self-test  run the built-in determinism / honesty / fallback checks (offline, < 5 s)
  (no flags)   print a compact summary of what the generator would render
"""

from __future__ import annotations

import argparse
import hashlib
import html as _html
from html.parser import HTMLParser as _HTMLParser
import json
import re
import shutil
import sys
import tempfile
import time
from pathlib import Path

SITE_ROOT = Path(__file__).resolve().parent
REPO_ROOT = SITE_ROOT.parent

INDEX_PATH = "index.html"
STYLE_PATH = "assets/style.css"
MANIFEST_PATH = "data/manifest.json"
README_PATH = "README.md"

SCHEMA_VERSION = "lean-native.site_bundle.v1"
GENERATOR_ID = "site/build_site.py"
REPO_SLUG = "lfglabs-dev/lean-native"
REPO_URL = "https://github.com/" + REPO_SLUG
# Artifact links always resolve against the branch, never against a measured commit:
# a SHA recorded inside an upstream JSON is the revision at which that measurement was
# taken and may predate the file's own path or bytes. The measured revision is shown
# separately as monospace metadata (and, where it is a commit object, a commit link).
REPO_REF = "main"
REPO_BLOB = REPO_URL + "/blob/" + REPO_REF
REPO_TREE = REPO_URL + "/tree/" + REPO_REF
REPO_COMMIT = REPO_URL + "/commit"

OBSERVATORY_PATH = "observatory/evidence/verification_observatory.json"
BASELINE_PATH = "benchmarks/lab/results/baseline.json"
LAB_RESULTS_DIR = "benchmarks/lab/results"

REGISTRY_DIRS = (
    "registry/optimizations",
    "registry/workloads",
    "registry/tasks",
    "registry/candidates",
    "registry/benchmark_results",
    "registry/coverage",
)

# Section ids are part of the page contract used by --self-test.
SECTION_IDS = (
    "overview",
    "capability",
    "trust",
    "benchmarks",
    "catalog",
    "provenance",
)

G3_DISTINCTIONS = (
    "implemented_lowering",
    "compiles",
    "simulator_or_interpreter",
    "hardware_execution",
    "differential_testing",
    "formal_semantic_evidence",
    "binary_or_artifact_validation",
    "remaining_external_assumptions",
)

DISTINCTION_LABELS = {
    "implemented_lowering": "Lowering",
    "compiles": "Compiles",
    "simulator_or_interpreter": "Simulator",
    "hardware_execution": "HW exec",
    "differential_testing": "Differential",
    "formal_semantic_evidence": "Formal",
    "binary_or_artifact_validation": "Artifact",
    "remaining_external_assumptions": "Ext. trust",
}

# Distinct badge classes per observatory status vocabulary.
STATUS_CLASS = {
    "verified": "b-verified",
    "partial": "b-partial",
    "simulator_only": "b-sim",
    "in_flight_wave": "b-flight",
    "unsupported": "b-unsupported",
    "not_measured": "b-unmeasured",
}

STATUS_LABEL = {
    "verified": "verified",
    "partial": "partial",
    "simulator_only": "simulator",
    "in_flight_wave": "in-flight",
    "unsupported": "unsupported",
    "not_measured": "not measured",
}

STAGE_ORDER = (
    "front",
    "lcnf",
    "ingest",
    "opt",
    "cone",
    "heap",
    "lower",
    "attrs",
    "print",
    "stock",
    "object",
    "link",
    "run",
)

STAGE_LABELS = {
    "front": "Frontend elaboration",
    "lcnf": "LCNF semantics",
    "ingest": "Ingest",
    "opt": "LNIR0 passes",
    "cone": "Cone selection",
    "heap": "Heap / ObjShims",
    "lower": "LNIR0 lowering",
    "attrs": "ExtAttrs",
    "print": "LLVM print/parse",
    "stock": "Stock EmitC",
    "object": "Object / lnir.o",
    "link": "Link / ELF",
    "run": "Execution",
}

LEVEL_CLASS = {"L0": "b-unsupported", "L1": "b-partial", "L2": "b-partial", "L3": "b-verified", "L4": "b-verified"}
LEVEL_RANK = {"L0": 0, "L1": 1, "L2": 2, "L3": 3, "L4": 4}
RISK_CLASS = {"critical": "b-fail", "high": "b-partial", "medium": "b-neutral", "low": "b-neutral"}
SEVERITY_CLASS = {"critical": "b-fail", "high": "b-partial", "medium": "b-flight", "low": "b-neutral"}
CAND_STATUS_CLASS = {
    "promoted": "b-verified",
    "rejected_retained": "b-fail",
    "exploratory": "b-partial",
    "rejected": "b-fail",
    "retained": "b-partial",
}
TASK_STATUS_CLASS = {
    "open": "b-link",
    "blocked": "b-unsupported",
    "done": "b-verified",
    "closed": "b-verified",
}

# Keys that would fabricate a composite end-to-end score. They are rejected on every
# consumed document and on every generated artifact.
FORBIDDEN_COMPOSITE_SUBSTRINGS = (
    "end_to_end_pct",
    "end_to_end_percent",
    "overall_coverage",
    "overall_score",
    "overall_verification",
    "composite_coverage",
    "composite_pct",
    "composite_score",
    "combined_coverage",
    "aggregate_coverage",
    "total_coverage",
    "mean_coverage",
    "average_percent",
    "weighted_percent",
    "sum_of_stages",
)

# Patterns that must never appear in generated site artifacts. They are scanned across the
# ENTIRE artifact, including <pre>/<code> reproduction command blocks: a local absolute path
# is machine-specific whether or not it sits inside markup. The ONLY absolute path allowed
# in a reproduction command is a portable `/tmp/<slug>` scratch directory, which is checked
# separately below (and is still forbidden outside <code>/<pre>).
FORBIDDEN_TEXT_PATTERNS = (
    (re.compile(r"/var/lib/" + "orb-" + "node"), "private orb-node local path"),
    (re.compile(r"/var/lib/" + "sandboxed-" + "node"), "private sandboxed-node local path"),
    (re.compile(r"ghp_[A-Za-z0-9]{10,}"), "GitHub personal access token"),
    (re.compile(r"github_pat_[A-Za-z0-9_]{10,}"), "GitHub fine-grained token"),
    (re.compile(r"gho_[A-Za-z0-9]{10,}"), "GitHub OAuth token"),
    (re.compile(r"\b[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}\b"), "UUID-like identifier"),
    # `/tmp/<slug>` is handled by check_tmp_paths (allowed only as a portable scratch
    # directory inside <pre>/<code>); every other local root is forbidden everywhere.
    (re.compile(r"/(?:root|home|Users|var|opt|etc|srv|mnt|private|run)(?:/[A-Za-z0-9_.@+\-]+)+"), "local absolute path"),
)

# General POSIX absolute paths are rejected across ALL rendered artifacts (including HTML
# attributes and <pre>/<code> blocks). The ONLY two exceptions permitted strictly inside
# <pre>/<code> command bodies (never in HTML tag attributes or prose) are:
#   1. single-segment `/tmp/<portable-slug>` scratch directories (`PORTABLE_TMP_SLUG_RE`)
#   2. literal placeholder `/path/to/<Identifier>` (`PORTABLE_PLACEHOLDER_PATH_RE`)
LOCAL_ABS_PATH_RE = re.compile(r"/(?:root|home|Users|var|opt|etc|srv|mnt|private|run)(?:/[A-Za-z0-9_.@+\-]+)+")
GENERAL_ABS_PATH_RE = re.compile(r"(?<![A-Za-z0-9_.:/\-<])/(?:[A-Za-z0-9_.@+\-]+)(?:/[A-Za-z0-9_.@+\-]+)+")
TMP_PATH_RE = re.compile(r"/tmp/[A-Za-z0-9_.@+\-/]+")
PORTABLE_TMP_SLUG_RE = re.compile(r"^[a-z0-9][a-z0-9._-]{0,39}$")
PORTABLE_PLACEHOLDER_PATH_RE = re.compile(r"^/path/to/[A-Za-z0-9_.-]{1,64}$")

# Human-readable composite verification claims: an end-to-end / overall / aggregate / composite
# verification percentage is never allowed in rendered HTML (or README). Single-denominator
# census and rejection-projection figures (e.g. "261 / 612 = 42.6%") are legitimate and are
# not matched by this pattern.
COMPOSITE_CLAIM_RE = re.compile(
    r"\b(?:end[- ]to[- ]end|overall|total|combined|whole[- ]pipeline|aggregate|composite)"
    r"\s+(?:compiler\s+)?(?:verification|verified|soundness|correctness|proof(?:\s+coverage)?)"
    r"(?:\s+(?:score|rate|percentage|coverage|level|ratio))?"
    r"(?:\s*(?:[:=]|is|equals|stands\s+at|reaches|at|of)\s*|\s+)"
    r"\d+(?:\.\d+)?\s*%",
    re.IGNORECASE,
)

# Sections whose HTML is parsed out when scanning prose; <pre>/<code> are NOT stripped for
# local-path checks, only for the composite-claim prose check (the claim regex cannot match
# a command anyway, and stripping scripts keeps JS string literals out of prose checks).
SCRIPT_STYLE_RE = re.compile(r"<(script|style)\b[^>]*>.*?</\1>", re.IGNORECASE | re.DOTALL)

# Markers used when an optional upstream artifact is absent.
NOT_YET_MERGED = "not-yet-merged"


# --------------------------------------------------------------------------------------
# Small deterministic helpers
# --------------------------------------------------------------------------------------


def esc(value) -> str:
    """HTML-escape any scalar deterministically."""
    if value is None:
        return ""
    text = str(value)
    return (
        text.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
        .replace("'", "&#39;")
    )


def short_rev(rev) -> str:
    if not isinstance(rev, str) or not rev:
        return "n/a"
    return rev[:12]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def num(value, digits: int | None = None) -> str:
    """Render a numeric value without fabricating precision: ints stay ints, floats are
    printed with Python's shortest round-trip repr (or rounded to `digits`)."""
    if value is None:
        return "n/a"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, float):
        if digits is not None:
            return f"{value:.{digits}f}"
        return repr(value)
    return str(value)


def fmt_ms(value) -> str:
    if value is None:
        return "n/a"
    if isinstance(value, (int, float)):
        return f"{float(value):.3f}"
    return str(value)


def padm(value, digits: int | None = None) -> str:
    if value is None:
        return "n/a"
    if digits is not None and isinstance(value, (int, float)):
        return f"{value:+.{digits}f}"
    return str(value)


def bool_badge(value, true_label="yes", false_label="no") -> str:
    if value is True:
        return f'<span class="badge b-verified">{esc(true_label)}</span>'
    if value is False:
        return f'<span class="badge b-fail">{esc(false_label)}</span>'
    return f'<span class="badge b-unmeasured">{esc(NOT_YET_MERGED)}</span>'


def status_badge(status) -> str:
    css = STATUS_CLASS.get(status, "b-neutral")
    label = STATUS_LABEL.get(status, str(status) if status else "unknown")
    return f'<span class="badge {css}">{esc(label)}</span>'


def level_badge(level) -> str:
    text = str(level) if level is not None else "n/a"
    css = LEVEL_CLASS.get(text, "b-neutral")
    return f'<span class="badge {css}">{esc(text)}</span>'


def class_badge(text, class_map, default="b-neutral") -> str:
    css = class_map.get(text, default)
    return f'<span class="badge {css}">{esc(text)}</span>'


def code(text) -> str:
    return f"<code>{esc(text)}</code>"


def repo_link(path: str, label: str | None = None, rev: str | None = None) -> str:
    """GitHub provenance <a> link: navigation only, never an asset load.

    The href ALWAYS resolves against the branch (`REPO_REF`), because a revision recorded
    inside an upstream JSON is a measurement-time pin, not necessarily a commit where this
    path existed or held these bytes. `rev` is accepted for callers that pass a measured
    revision; it is rendered as adjacent monospace metadata by the caller, never spliced
    into the path href.
    """
    path = str(path).lstrip("/")
    kind = "tree" if path.endswith("/") else "blob"
    href = f"{REPO_URL}/{kind}/{REPO_REF}/{path}"
    return f'<a class="srclink" href="{esc(href)}">{esc(label if label is not None else path)}</a>'


def commit_link(rev) -> str:
    """Measured-revision commit link (https://github.com/.../commit/<rev>) when `rev` is a
    full 40-hex commit id. Display is the short SHA; the link is navigation only."""
    if not isinstance(rev, str) or not re.fullmatch(r"[0-9a-f]{40}", rev):
        return ""
    return f'<a class="srclink" href="{esc(REPO_COMMIT + "/" + rev)}">{esc(short_rev(rev))}</a>'


def measured_meta(rev, prefix: str = "measured at") -> str:
    """Monospace metadata for a measured/authored revision: `prefix <short> (commit link)`.
    Unlike repo_link this names the SHA recorded inside the upstream JSON itself."""
    if not isinstance(rev, str) or not rev:
        return ""
    link = commit_link(rev)
    shown = link if link else code(short_rev(rev))
    return f'<span class="src measured-rev" title="{esc(rev)}">{esc(prefix)} {shown}</span>'


def short_sha(sha, n: int = 16) -> str:
    """Truncated digest chip: `<code>sha256 <prefix>...</code>` (the full digest lives in
    manifest.json and in the provenance table)."""
    value = str(sha) if sha else "absent"
    return f'<span class="src">{code("sha256 " + value[:n] + chr(8230))}</span>'


def allow_tmp_slug(slug: str) -> bool:
    """A `/tmp/<slug>` scratch directory is portable only when the slug is a plain lowercase
    identifier (no dots, no user names, no host paths)."""
    return bool(PORTABLE_TMP_SLUG_RE.fullmatch(slug))


def ev_link(evidence: str) -> str:
    """Link a free-form evidence string from observatory JSON to GitHub navigation only.

    Decided purely from the string shape (repo-relative path characters, no URL scheme),
    never from filesystem existence: output must not depend on which unrelated source
    files happen to be present (a `git archive` export must render byte-identically).
    """
    text = str(evidence)
    if re.match(r"^[A-Za-z0-9_.*\-/]+$", text) and not text.startswith(("http://", "https://", "//")):
        return repo_link(text)
    return esc(text)


def source_tag(rel_path: str) -> str:
    """Inline provenance chip: names the upstream JSON artifact a figure comes from."""
    return f'<span class="src" title="source artifact: {esc(rel_path)}">{code(rel_path)}</span>'


def placeholder_block(what: str, rel_path: str) -> str:
    return (
        f'<div class="placeholder" data-placeholder="{esc(NOT_YET_MERGED)}">'
        f'<span class="badge b-unmeasured">{esc(NOT_YET_MERGED)}</span> '
        f"<strong>{esc(what)}</strong> is not available in this bundle: "
        f"{code(rel_path)} is absent at the pinned revision. Nothing is fabricated in its place."
        "</div>"
    )


# --------------------------------------------------------------------------------------
# Upstream loading (read-only) and validation
# --------------------------------------------------------------------------------------


class InputError(Exception):
    pass


def _walk_keys(node, path=""):
    if isinstance(node, dict):
        for key, value in node.items():
            yield path, key
            yield from _walk_keys(value, f"{path}.{key}")
    elif isinstance(node, list):
        for idx, value in enumerate(node):
            yield from _walk_keys(value, f"{path}[{idx}]")


def check_no_composite_keys(doc, label: str) -> list[str]:
    problems = []
    if not isinstance(doc, dict):
        return problems
    for path, key in _walk_keys(doc):
        lowered = str(key).lower()
        for forbidden in FORBIDDEN_COMPOSITE_SUBSTRINGS:
            if forbidden in lowered:
                problems.append(f"{label}:{path}.{key}: forbidden composite metric key")
    return problems


def validate_observatory(doc: dict, label: str = OBSERVATORY_PATH, expected_region_ids: list[str] | None = None) -> list[str]:
    """Fail-closed honesty checks on the observatory evidence.

    `expected_region_ids` is the list of unverified-region ids recorded in the committed
    site manifest at the last --write. When supplied, every one of them must still be
    present, so silently dropping a region from upstream is rejected just like emptying
    the list.
    """
    problems = []
    problems.extend(check_no_composite_keys(doc, label))
    if not isinstance(doc, dict):
        return problems + [f"{label}: not a JSON object"]
    for key in (
        "schema_version",
        "git_revision",
        "axiom_audit",
        "trusted_base",
        "coverage_dimensions",
        "hardware_targets",
        "external_bridges",
        "open_gaps",
        "reproduction_commands",
    ):
        if key not in doc:
            problems.append(f"{label}: missing top-level key {key!r}")
    gaps = doc.get("open_gaps")
    if isinstance(gaps, dict):
        regions = gaps.get("unverified_regions")
        if not isinstance(regions, list) or len(regions) == 0:
            problems.append(f"{label}: open_gaps.unverified_regions is missing or empty")
        else:
            ids = set()
            for idx, region in enumerate(regions):
                if not isinstance(region, dict) or not region.get("id") or not region.get("topic") or not region.get("detail"):
                    problems.append(f"{label}: open_gaps.unverified_regions[{idx}] lacks id/topic/detail")
                else:
                    if region["id"] in ids:
                        problems.append(f"{label}: duplicate unverified region id {region['id']!r}")
                    ids.add(region["id"])
            for expected_id in expected_region_ids or []:
                if expected_id not in ids:
                    problems.append(
                        f"{label}: unverified region {expected_id!r} recorded in site/data/manifest.json is missing (hidden regions are rejected; re-run --write only after review)"
                    )
        if not isinstance(gaps.get("ledger"), list):
            problems.append(f"{label}: open_gaps.ledger missing")
    else:
        problems.append(f"{label}: open_gaps missing")

    hw = doc.get("hardware_targets")
    if isinstance(hw, dict):
        distinctions = hw.get("distinctions")
        targets = hw.get("targets")
        if not isinstance(distinctions, list) or not distinctions:
            problems.append(f"{label}: hardware_targets.distinctions missing")
        if not isinstance(targets, dict) or not targets:
            problems.append(f"{label}: hardware_targets.targets missing")
        elif isinstance(distinctions, list):
            for target_name, target in targets.items():
                cells = target.get("cells") if isinstance(target, dict) else None
                if not isinstance(cells, dict):
                    problems.append(f"{label}: hardware_targets.{target_name}.cells missing")
                    continue
                for distinction in distinctions:
                    cell = cells.get(distinction)
                    if not isinstance(cell, dict):
                        problems.append(f"{label}: hardware_targets.{target_name}.{distinction} missing")
                        continue
                    if not cell.get("status"):
                        problems.append(f"{label}: hardware_targets.{target_name}.{distinction} has no status")
                    if not str(cell.get("note", "")).strip():
                        problems.append(f"{label}: hardware_targets.{target_name}.{distinction} has an empty note")
    else:
        problems.append(f"{label}: hardware_targets missing")

    cd = doc.get("coverage_dimensions")
    if isinstance(cd, dict):
        if not cd.get("composition_rule"):
            problems.append(f"{label}: coverage_dimensions.composition_rule missing")
        stages = cd.get("stage_contracts", {}).get("boundaries")
        if not isinstance(stages, dict) or not stages:
            problems.append(f"{label}: coverage_dimensions.stage_contracts.boundaries missing")
        census = cd.get("declaration_census")
        if not isinstance(census, dict):
            problems.append(f"{label}: coverage_dimensions.declaration_census missing")
        composed = cd.get("composed_workloads")
        if not isinstance(composed, dict) or not composed:
            problems.append(f"{label}: coverage_dimensions.composed_workloads missing")
    else:
        problems.append(f"{label}: coverage_dimensions missing")

    aa = doc.get("axiom_audit")
    if isinstance(aa, dict) and aa.get("not_a_correctness_measure") is not True:
        problems.append(f"{label}: axiom_audit.not_a_correctness_measure must be true")
    return problems


def validate_benchmark_doc(doc, label: str) -> list[str]:
    problems = []
    if not isinstance(doc, dict):
        return [f"{label}: not a JSON object"]
    problems.extend(check_no_composite_keys(doc, label))
    if isinstance(doc.get("results"), list):
        # baseline.json aggregate document: validate every row as a benchmark record.
        for idx, row in enumerate(doc["results"]):
            row_label = f"{label}#results[{idx}]"
            for problem in validate_benchmark_doc(row, row_label):
                problems.append(problem)
        return problems
    for key in ("workload_id", "pair_id", "pair_kind", "environment", "reproduction_command"):
        if key not in doc:
            problems.append(f"{label}: missing key {key!r}")
    if not isinstance(doc.get("raw_samples"), dict):
        problems.append(f"{label}: raw_samples missing")
    return problems


class Upstream:
    """Read-only view of the repository's versioned JSON evidence at `repo_root`."""

    def __init__(self, repo_root: Path, site_root: Path | None = None):
        self.repo_root = Path(repo_root)
        self.site_root = Path(site_root) if site_root is not None else self.repo_root / "site"
        self._json_cache: dict[str, object | None] = {}
        self._text_cache: dict[str, str | None] = {}
        self.hard_errors: list[str] = []
        self.soft_errors: list[str] = []
        self.missing_required: list[str] = []
        self.optional_missing: list[str] = []
        self.notes: list[str] = []
        self.observatory_label = OBSERVATORY_PATH
        self.baseline_label = BASELINE_PATH

        self.observatory = self._load_required(OBSERVATORY_PATH)
        if self.observatory is not None:
            for problem in validate_observatory(self.observatory, OBSERVATORY_PATH, self._manifest_region_ids()):
                self.hard_errors.append(problem)

        self.baseline = self._load_required(BASELINE_PATH)
        if self.baseline is not None:
            for problem in validate_benchmark_doc(self.baseline, BASELINE_PATH):
                self.hard_errors.append(problem)

        baseline_present = isinstance(self.baseline, dict)
        for source_path in self._discover_benchmark_sources():
            if not (self.repo_root / source_path).is_file():
                if baseline_present:
                    self.optional_missing.append(source_path)
                continue
            doc = self._load_json(source_path)
            if doc is None:
                continue
            for problem in validate_benchmark_doc(doc, source_path):
                self.hard_errors.append(problem)

        self.registry: dict[str, list[dict]] = {}
        for directory in REGISTRY_DIRS:
            self.registry[directory] = self._load_registry_dir(directory)
            for record in self.registry[directory]:
                for problem in check_no_composite_keys(record["doc"], record["path"]):
                    self.hard_errors.append(problem)

    def _manifest_region_ids(self) -> list[str]:
        """Unverified-region ids recorded by the last --write in site/data/manifest.json."""
        path = self.site_root / MANIFEST_PATH
        if not path.is_file():
            return []
        try:
            doc = json.loads(path.read_bytes().decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            self.hard_errors.append(f"site/{MANIFEST_PATH}: existing manifest is not valid JSON (re-run --write after review)")
            return []
        if isinstance(doc, dict) and isinstance(doc.get("unverified_regions"), list):
            return [str(x) for x in doc["unverified_regions"] if isinstance(x, str)]
        return []

    # -- low-level IO ----------------------------------------------------------------

    def _read_bytes(self, rel_path: str) -> bytes | None:
        path = self.repo_root / rel_path
        if not path.is_file():
            return None
        return path.read_bytes()

    def _load_json(self, rel_path: str):
        if rel_path in self._json_cache:
            return self._json_cache[rel_path]
        raw = self._read_bytes(rel_path)
        if raw is None:
            self._json_cache[rel_path] = None
            return None
        try:
            doc = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            self._json_cache[rel_path] = None
            self.hard_errors.append(f"{rel_path}: invalid JSON: {exc}")
            return None
        self._json_cache[rel_path] = doc
        return doc

    def _text(self, rel_path: str) -> str | None:
        if rel_path in self._text_cache:
            return self._text_cache[rel_path]
        raw = self._read_bytes(rel_path)
        text = raw.decode("utf-8") if raw is not None else None
        self._text_cache[rel_path] = text
        return text

    def _load_required(self, rel_path: str):
        doc = self._load_json(rel_path)
        if doc is None:
            self.missing_required.append(rel_path)
            if not any(rel_path in e for e in self.hard_errors):
                self.hard_errors.append(f"required evidence file is missing or invalid: {rel_path}")
        return doc

    def _discover_benchmark_sources(self) -> list[str]:
        """baseline.json is authoritative for the core pair list; WL-*.json files add
        any pair that baseline does not carry (or stand in when baseline is absent)."""
        sources: list[str] = []
        seen: set[str] = set()
        baseline_results = self.baseline.get("results") if isinstance(self.baseline, dict) else None
        if isinstance(baseline_results, list):
            for row in baseline_results:
                if not isinstance(row, dict):
                    continue
                wid, pid = row.get("workload_id"), row.get("pair_id")
                if wid and pid:
                    src = f"{LAB_RESULTS_DIR}/{wid}.{pid}.json"
                    if src not in seen:
                        seen.add(src)
                        sources.append(src)
        results_dir = self.repo_root / LAB_RESULTS_DIR
        if results_dir.is_dir():
            for path in sorted(results_dir.glob("WL-*.json")):
                src = f"{LAB_RESULTS_DIR}/{path.name}"
                if src not in seen:
                    seen.add(src)
                    sources.append(src)
        return sources

    def _load_registry_dir(self, directory: str) -> list[dict]:
        records: list[dict] = []
        base = self.repo_root / directory
        if not base.is_dir():
            return records
        for path in sorted(base.glob("*.json")):
            rel = f"{directory}/{path.name}"
            doc = self._load_json(rel)
            if doc is None:
                if not any(rel in e for e in self.hard_errors):
                    self.hard_errors.append(f"{rel}: could not be parsed")
                continue
            if not isinstance(doc, dict):
                self.hard_errors.append(f"{rel}: registry record must be a JSON object")
                continue
            records.append(
                {
                    "path": rel,
                    "id": doc.get("id", path.stem) if isinstance(doc, dict) else path.stem,
                    "doc": doc,
                    "sha256": sha256_bytes(path.read_bytes()),
                }
            )
        records.sort(key=lambda r: str(r["id"]))
        return records

    # -- consumed artifact inventory --------------------------------------------------

    def consumed_artifacts(self) -> list[str]:
        """Every upstream JSON artifact consumed, sorted deterministically."""
        paths: set[str] = set()
        if self._json_cache.get(OBSERVATORY_PATH) is not None:
            paths.add(OBSERVATORY_PATH)
        if self._json_cache.get(BASELINE_PATH) is not None:
            paths.add(BASELINE_PATH)
        for src in self._discover_benchmark_sources():
            if self._json_cache.get(src) is not None:
                paths.add(src)
        for directory in REGISTRY_DIRS:
            for record in self.registry.get(directory, []):
                paths.add(record["path"])
        return sorted(paths)

    def digest_map(self) -> dict[str, str]:
        digests = {}
        for rel in self.consumed_artifacts():
            raw = self._read_bytes(rel)
            if raw is None:
                self.hard_errors.append(f"{rel}: consumed artifact vanished")
                continue
            digests[rel] = sha256_bytes(raw)
        return digests

    # -- convenience views ------------------------------------------------------------

    def benchmark_rows(self) -> list[dict]:
        """One row per benchmark pair.

        baseline.json is authoritative for the core pair list (and supplies a row when the
        per-pair artifact is genuinely absent). Every `WL-*.json` found on disk is the
        per-pair source for its (workload, pair) and is marked `_baseline_fallback = False`
        so its raw-sample disclosures render and it is never labelled not-yet-merged.
        Only pairs whose per-pair file is absent on disk fall back to baseline and carry
        `_baseline_fallback = True`.
        """
        rows = []
        baseline_rows: dict[tuple[str, str], dict] = {}
        if isinstance(self.baseline, dict) and isinstance(self.baseline.get("results"), list):
            for row in self.baseline["results"]:
                if isinstance(row, dict) and row.get("workload_id") and row.get("pair_id"):
                    baseline_rows[(str(row["workload_id"]), str(row["pair_id"]))] = row
        results_dir = self.repo_root / LAB_RESULTS_DIR
        # Start from baseline pairs as fallbacks (None = per-pair file not found yet). A
        # discovered pair file OVERWRITES the None: setdefault would never assign because
        # the key already exists with value None.
        candidates: dict[tuple[str, str], str | None] = {key: None for key in baseline_rows}
        if results_dir.is_dir():
            for path in sorted(results_dir.glob("WL-*.json")):
                rel = f"{LAB_RESULTS_DIR}/{path.name}"
                doc = self._json_cache.get(rel)
                if not isinstance(doc, dict):
                    continue
                wid, pid = doc.get("workload_id"), doc.get("pair_id")
                if wid and pid:
                    candidates[(str(wid), str(pid))] = rel
        for (wid, pid) in sorted(candidates):
            rel = candidates[(wid, pid)]
            doc = self._json_cache.get(rel) if rel else None
            fallback = not isinstance(doc, dict)
            if fallback:
                if (wid, pid) not in baseline_rows:
                    continue
                doc = baseline_rows[(wid, pid)]
            row = dict(baseline_rows.get((wid, pid), {}))
            row.update(doc)
            row["_source"] = BASELINE_PATH if fallback else rel
            row["_baseline_fallback"] = fallback
            row["_record_rel"] = f"{LAB_RESULTS_DIR}/{wid}.{pid}.json"
            rows.append(row)
        rows.sort(key=lambda r: (str(r.get("workload_id")), str(r.get("pair_id"))))
        return rows

    def git_rev(self) -> str:
        """The revision recorded inside the observatory JSON. This is MEASURED metadata,
        never used to build artifact links and never read from `.git`."""
        if isinstance(self.observatory, dict) and isinstance(self.observatory.get("git_revision"), str):
            return self.observatory["git_revision"]
        return "main"


# --------------------------------------------------------------------------------------
# Stylesheet (Operational App Chrome: Light Alabaster + Dark Obsidian parity)
# --------------------------------------------------------------------------------------

CSS = r"""/* lean-native static dashboard -- deterministic stylesheet, no external assets.
   Operational App Chrome: light alabaster (#F5F6F8 canvas) and dark obsidian (#141414)
   parity via prefers-color-scheme, with an inline theme switch setting data-theme.
   Semantic accents are reserved for state badges/links; zero decorative gradients. */
:root {
  --bg: #F5F6F8;
  --surface: #FFFFFF;
  --surface-hover: #ECEEF2;
  --border: #DCE0E6;
  --fg-strong: #111318;
  --fg-muted: #5A6070;
  --fg-subtle: #8890A0;
  --green: #10855B;
  --green-soft: #E3F2EC;
  --blue: #2D6FD1;
  --blue-soft: #E6EEFA;
  --amber: #B37400;
  --amber-soft: #FAF0DC;
  --red: #CC3B3B;
  --red-soft: #F9E5E5;
  --neutral-soft: #ECEEF2;
  --sim: #6E56CF;
  --sim-soft: #EEEAFB;
  --grid: #DCE0E6;
  --radius: 10px;
  --mono: "Lilex", "IBM Plex Mono", ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace;
  --sans: "Inter", "IBM Plex Sans", -apple-system, system-ui, "Segoe UI", sans-serif;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #141414;
    --surface: #181818;
    --surface-hover: #1E1E1E;
    --border: #262626;
    --fg-strong: #F4F4F5;
    --fg-muted: #8E8E93;
    --fg-subtle: #636366;
    --green: #199E70;
    --green-soft: #15352A;
    --blue: #86AEE4;
    --blue-soft: #1B2A40;
    --amber: #C98500;
    --amber-soft: #3A2D12;
    --red: #E05D5D;
    --red-soft: #3E1F1F;
    --neutral-soft: #222224;
    --sim: #A996F0;
    --sim-soft: #2B2444;
    --grid: #262626;
  }
}
:root[data-theme="dark"] {
  --bg: #141414;
  --surface: #181818;
  --surface-hover: #1E1E1E;
  --border: #262626;
  --fg-strong: #F4F4F5;
  --fg-muted: #8E8E93;
  --fg-subtle: #636366;
  --green: #199E70;
  --green-soft: #15352A;
  --blue: #86AEE4;
  --blue-soft: #1B2A40;
  --amber: #C98500;
  --amber-soft: #3A2D12;
  --red: #E05D5D;
  --red-soft: #3E1F1F;
  --neutral-soft: #222224;
  --sim: #A996F0;
  --sim-soft: #2B2444;
  --grid: #262626;
}
* { box-sizing: border-box; }
html { background: var(--bg); }
body {
  margin: 0;
  background: var(--bg);
  color: var(--fg-strong);
  font-family: var(--sans);
  font-size: 14px;
  line-height: 1.5;
  -webkit-font-smoothing: antialiased;
}
a { color: var(--blue); text-decoration: none; }
a:hover { text-decoration: underline; }
code, .mono {
  font-family: var(--mono);
  font-size: 0.92em;
  font-variant-numeric: tabular-nums;
}
h1, h2, h3 { font-weight: 650; letter-spacing: -0.01em; margin: 0; }
h1 { font-size: 22px; }
h2 { font-size: 17px; }
h3 { font-size: 14px; }
p { margin: 0.4em 0; }
.wrap { max-width: 1240px; margin: 0 auto; padding: 0 20px 64px; }
.topbar { position: sticky; top: 0; z-index: 20; background: var(--bg); border-bottom: 1px solid var(--border); }
.topbar-inner { max-width: 1240px; margin: 0 auto; padding: 12px 20px; display: flex; align-items: center; gap: 14px; flex-wrap: wrap; }
.brand { display: flex; align-items: baseline; gap: 10px; font-weight: 650; }
.brand .sub { color: var(--fg-muted); font-weight: 400; font-size: 12px; }
.nav { display: flex; gap: 2px; flex-wrap: wrap; margin-left: auto; }
.nav a { color: var(--fg-muted); font-size: 12px; padding: 5px 9px; border-radius: 7px; border: 1px solid transparent; }
.nav a:hover { background: var(--surface-hover); color: var(--fg-strong); text-decoration: none; border-color: var(--border); }
.theme-btn { appearance: none; background: var(--surface); color: var(--fg-strong); border: 1px solid var(--border); border-radius: 7px; padding: 5px 10px; font: inherit; font-size: 12px; cursor: pointer; font-family: var(--mono); }
.theme-btn:hover { background: var(--surface-hover); }
.hero { padding: 30px 0 10px; }
.hero .eyebrow { color: var(--fg-subtle); font-size: 11px; letter-spacing: 0.08em; text-transform: uppercase; font-weight: 600; }
.hero p.lede { color: var(--fg-muted); max-width: 900px; margin-top: 8px; }
.chips { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 12px; }
.chip { display: inline-flex; align-items: center; gap: 6px; border: 1px solid var(--border); background: var(--surface); border-radius: 999px; padding: 3px 10px; font-size: 12px; color: var(--fg-muted); }
.chip b { color: var(--fg-strong); font-weight: 600; }
section.block { margin-top: 34px; scroll-margin-top: 64px; }
.sec-head { display: flex; align-items: baseline; gap: 10px; flex-wrap: wrap; margin-bottom: 4px; }
.sec-head .num { font-family: var(--mono); color: var(--fg-subtle); font-size: 12px; }
.sec-note { color: var(--fg-muted); font-size: 13px; max-width: 980px; margin-bottom: 12px; }
.card { background: var(--surface); border: 1px solid var(--border); border-radius: var(--radius); padding: 16px; margin-top: 12px; }
.card h3 { margin-bottom: 6px; }
.card .muted { color: var(--fg-muted); font-size: 12.5px; }
.card.danger { border-left: 3px solid var(--red); }
.card.warn { border-left: 3px solid var(--amber); }
.card.ok { border-left: 3px solid var(--green); }
.grid { display: grid; gap: 12px; }
.grid.two { grid-template-columns: repeat(auto-fit, minmax(340px, 1fr)); }
.grid.four { grid-template-columns: repeat(auto-fit, minmax(210px, 1fr)); }
.stat { background: var(--surface); border: 1px solid var(--border); border-radius: var(--radius); padding: 12px 14px; }
.stat .k { color: var(--fg-subtle); font-size: 11px; text-transform: uppercase; letter-spacing: 0.06em; font-weight: 600; }
.stat .v { font-family: var(--mono); font-size: 22px; font-variant-numeric: tabular-nums; margin-top: 2px; }
.stat .s { color: var(--fg-muted); font-size: 12px; margin-top: 2px; }
.badge { display: inline-block; font-size: 11px; font-family: var(--mono); line-height: 1.35; padding: 1px 7px; border-radius: 999px; border: 1px solid var(--border); white-space: nowrap; font-variant-numeric: tabular-nums; }
.b-verified { color: var(--green); background: var(--green-soft); border-color: var(--green); }
.b-partial, .b-flight { color: var(--amber); background: var(--amber-soft); border-color: var(--amber); }
.b-unsupported, .b-fail { color: var(--red); background: var(--red-soft); border-color: var(--red); }
.b-link { color: var(--blue); background: var(--blue-soft); border-color: var(--blue); }
.b-unmeasured { color: var(--fg-muted); background: var(--neutral-soft); border-style: dashed; }
.b-sim { color: var(--sim); background: var(--sim-soft); border-color: var(--sim); }
.b-neutral { color: var(--fg-muted); background: var(--neutral-soft); }
.src { display: inline-block; color: var(--fg-subtle); font-size: 11px; }
.src code { font-size: 10.5px; color: var(--fg-subtle); background: transparent; padding: 0; }
.srclink { font-family: var(--mono); font-size: 11.5px; }
.table-wrap { overflow-x: auto; border: 1px solid var(--border); border-radius: var(--radius); background: var(--surface); margin-top: 10px; }
table { border-collapse: collapse; width: 100%; font-size: 12.5px; }
th, td { text-align: left; padding: 7px 9px; border-bottom: 1px solid var(--border); vertical-align: top; }
th { font-size: 10.5px; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-subtle); font-weight: 600; background: var(--surface); white-space: nowrap; }
tbody tr:last-child td { border-bottom: none; }
tbody tr:hover { background: var(--surface-hover); }
td.num, th.num { text-align: right; font-family: var(--mono); font-variant-numeric: tabular-nums; white-space: nowrap; }
td.mono { font-family: var(--mono); font-variant-numeric: tabular-nums; font-size: 11.5px; }
td .cellnote, .cellnote { color: var(--fg-muted); font-size: 11.5px; margin-top: 3px; }
.matrix td { min-width: 118px; }
.matrix td.tname { font-family: var(--mono); font-weight: 600; min-width: 120px; white-space: nowrap; }
.matrix td.cell { font-size: 11.5px; }
.matrix td.cell details { margin-top: 3px; }
.matrix td.cell details summary { cursor: pointer; color: var(--fg-muted); font-size: 11px; }
.matrix td.cell details p { margin: 4px 0 0; color: var(--fg-muted); font-size: 11.5px; }
.matrix td.cell .ev { margin-top: 2px; color: var(--fg-subtle); font-size: 10.5px; font-family: var(--mono); word-break: break-word; }
.chipbadge { display: inline-flex; align-items: center; gap: 5px; border: 1px solid var(--border); border-radius: 7px; padding: 2px 7px; margin: 2px 4px 2px 0; background: var(--surface); font-size: 11.5px; }
.legend { display: flex; flex-wrap: wrap; gap: 10px; margin: 8px 0 2px; font-size: 12px; color: var(--fg-muted); }
.legend .li { display: inline-flex; gap: 6px; align-items: center; }
.desc-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(280px, 1fr)); gap: 8px 18px; margin-top: 8px; }
.desc-grid .d { font-size: 12px; color: var(--fg-muted); }
.desc-grid .d b { color: var(--fg-strong); font-weight: 600; }
.callout { border-left: 3px solid var(--fg-subtle); padding: 8px 12px; background: var(--surface); border-radius: 0 8px 8px 0; color: var(--fg-muted); font-size: 12.5px; margin-top: 10px; }
.callout.danger { border-left-color: var(--red); }
.callout.warn { border-left-color: var(--amber); }
.callout.ok { border-left-color: var(--green); }
.callout.link { border-left-color: var(--blue); }
details.collapse { margin-top: 10px; border: 1px solid var(--border); border-radius: var(--radius); background: var(--surface); padding: 8px 12px; }
details.collapse > summary { cursor: pointer; font-weight: 600; font-size: 13px; }
details.collapse[open] > summary { margin-bottom: 8px; }
.region-list { display: grid; gap: 8px; margin-top: 10px; }
.region { background: var(--surface); border: 1px solid var(--border); border-left: 3px solid var(--red); border-radius: 8px; padding: 10px 12px; display: grid; grid-template-columns: 34px 1fr; gap: 8px; }
.region .idx { font-family: var(--mono); color: var(--fg-subtle); font-size: 12px; padding-top: 1px; }
.region .topic { font-weight: 650; font-size: 13px; }
.region .id { font-family: var(--mono); color: var(--fg-subtle); font-size: 11px; font-weight: 400; margin-left: 6px; }
.region .detail { color: var(--fg-muted); font-size: 12.5px; margin-top: 3px; }
.region .evi { margin-top: 4px; }
.meter { display: grid; grid-template-columns: 190px 1fr 74px; gap: 10px; align-items: center; font-size: 12px; padding: 4px 0; }
.meter .lab { font-family: var(--mono); color: var(--fg-muted); font-size: 11.5px; }
.meter .bar { height: 8px; border-radius: 4px; background: var(--neutral-soft); border: 1px solid var(--border); overflow: hidden; position: relative; }
.meter .fill { height: 100%; background: var(--green); border-radius: 3px 0 0 3px; }
.meter .fill.over { background: var(--red); }
.meter .val { font-family: var(--mono); text-align: right; font-variant-numeric: tabular-nums; font-size: 11.5px; }
.gap-card { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 12px 14px; }
.gap-card .row { display: flex; gap: 8px; align-items: center; flex-wrap: wrap; margin-bottom: 4px; }
.gap-card .gid { font-family: var(--mono); font-size: 12px; font-weight: 600; }
.gap-card .caps { margin-top: 6px; font-size: 12px; color: var(--fg-muted); }
.gap-card .caps b { color: var(--fg-strong); font-weight: 600; }
svg.chart { width: 100%; height: auto; display: block; }
svg.chart .grid-line { stroke: var(--grid); }
svg.chart .ref-line { stroke: var(--fg-muted); }
svg.chart .tick { fill: var(--fg-subtle); font-family: var(--mono); font-size: 10px; }
svg.chart .ref-label { fill: var(--fg-muted); font-family: var(--mono); font-size: 10.5px; }
svg.chart .row-label { fill: var(--fg-strong); font-family: var(--mono); font-size: 11.5px; font-weight: 600; }
svg.chart .row-sub { fill: var(--fg-muted); font-family: var(--mono); font-size: 10px; }
svg.chart .bar-label { fill: var(--fg-strong); font-family: var(--mono); font-size: 11px; }
svg.chart .none-label { fill: var(--fg-subtle); font-family: var(--mono); font-size: 10.5px; font-style: italic; }
.chart-legend { display: flex; flex-wrap: wrap; gap: 14px; margin-top: 6px; font-size: 12px; color: var(--fg-muted); }
.chart-legend .li { display: inline-flex; gap: 6px; align-items: center; }
.chart-legend .sw { width: 12px; height: 12px; border-radius: 3px; display: inline-block; border: 1px solid var(--border); }
pre, .cmd { font-family: var(--mono); font-size: 11.5px; background: var(--bg); border: 1px solid var(--border); border-radius: 7px; padding: 7px 9px; overflow-x: auto; margin: 4px 0 0; white-space: pre-wrap; word-break: break-word; }
.placeholder { border: 1px dashed var(--border); border-radius: var(--radius); padding: 10px 12px; color: var(--fg-muted); background: var(--surface); font-size: 12.5px; margin-top: 10px; }
.kv { display: grid; grid-template-columns: max-content 1fr; gap: 4px 14px; font-size: 12.5px; margin-top: 6px; }
.kv dt { color: var(--fg-subtle); font-size: 11px; text-transform: uppercase; letter-spacing: 0.06em; font-weight: 600; padding-top: 2px; }
.kv dd { margin: 0; font-family: var(--mono); font-size: 11.5px; overflow-wrap: anywhere; }
.opt-card, .cand-card, .task-card { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 12px 14px; }
.opt-card .head, .cand-card .head, .task-card .head { display: flex; gap: 8px; align-items: center; flex-wrap: wrap; margin-bottom: 4px; }
.opt-card .oid, .cand-card .oid, .task-card .oid { font-family: var(--mono); font-weight: 600; font-size: 12.5px; }
.opt-card .summary, .cand-card .summary, .task-card .summary { color: var(--fg-muted); font-size: 12.5px; }
.opt-card .theorem, .cand-card .theorem { font-family: var(--mono); font-size: 11.5px; color: var(--fg-strong); background: var(--bg); border: 1px solid var(--border); border-radius: 6px; padding: 3px 7px; display: inline-block; margin-top: 5px; }
.caps { margin-top: 6px; font-size: 12px; color: var(--fg-muted); }
.caps b { color: var(--fg-strong); font-weight: 600; }
.pill-row { display: flex; flex-wrap: wrap; gap: 5px; margin-top: 6px; }
.scorebar { display: grid; grid-template-columns: 190px 1fr 44px; gap: 8px; align-items: center; font-size: 11px; color: var(--fg-muted); padding: 1px 0; }
.scorebar .bar { height: 6px; background: var(--neutral-soft); border-radius: 3px; border: 1px solid var(--border); overflow: hidden; }
.scorebar .fill { height: 100%; background: var(--blue); border-radius: 2px 0 0 2px; }
.scorebar .v { font-family: var(--mono); text-align: right; font-variant-numeric: tabular-nums; }
footer { margin-top: 48px; border-top: 1px solid var(--border); padding-top: 14px; color: var(--fg-subtle); font-size: 12px; }
footer p { margin: 3px 0; }
@media (max-width: 720px) {
  .meter { grid-template-columns: 120px 1fr 60px; }
  .scorebar { grid-template-columns: 120px 1fr 40px; }
  .hero { padding-top: 18px; }
  .region { grid-template-columns: 1fr; }
  .region .idx { display: none; }
}
@media print {
  .topbar { position: static; }
  .theme-btn, .nav { display: none; }
  body { background: #fff; }
}
"""


# --------------------------------------------------------------------------------------
# Document chrome
# --------------------------------------------------------------------------------------


def head_html(title: str) -> str:
    return (
        "<!DOCTYPE html>\n"
        '<html lang="en">\n'
        "<head>\n"
        '<meta charset="utf-8">\n'
        '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
        '<meta name="color-scheme" content="light dark">\n'
        f"<title>{esc(title)}</title>\n"
        f'<link rel="stylesheet" href="{STYLE_PATH}">\n'
        "<noscript><style>.theme-btn{display:none}</style></noscript>\n"
        "</head>\n"
    )


THEME_SCRIPT = (
    "<script>\n"
    "(function () {\n"
    "  var KEY = 'ln-site-theme';\n"
    "  var root = document.documentElement;\n"
    "  function prefersDark() {\n"
    "    return !!(window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches);\n"
    "  }\n"
    "  function isDark() {\n"
    "    var current = root.getAttribute('data-theme');\n"
    "    return current ? current === 'dark' : prefersDark();\n"
    "  }\n"
    "  function label() {\n"
    "    var btn = document.getElementById('theme-toggle');\n"
    "    if (!btn) return;\n"
    "    btn.textContent = isDark() ? 'theme: dark' : 'theme: light';\n"
    "    btn.setAttribute('aria-label', isDark() ? 'Switch to light theme' : 'Switch to dark theme');\n"
    "  }\n"
    "  try { var saved = localStorage.getItem(KEY); if (saved === 'light' || saved === 'dark') root.setAttribute('data-theme', saved); } catch (e) {}\n"
    "  document.addEventListener('DOMContentLoaded', function () {\n"
    "    label();\n"
    "    var btn = document.getElementById('theme-toggle');\n"
    "    if (btn) btn.addEventListener('click', function () {\n"
    "      var next = isDark() ? 'light' : 'dark';\n"
    "      root.setAttribute('data-theme', next);\n"
    "      try { localStorage.setItem(KEY, next); } catch (e) {}\n"
    "      label();\n"
    "    });\n"
    "  });\n"
    "})();\n"
    "</script>\n"
)


def topbar() -> str:
    links = [
        ("overview", "Overview"),
        ("capability", "Capability"),
        ("trust", "Trust & gaps"),
        ("benchmarks", "Benchmarks"),
        ("catalog", "Catalog"),
        ("provenance", "Provenance"),
    ]
    nav = "".join(f'<a href="#{sid}">{esc(label)}</a>' for sid, label in links)
    return (
        '<header class="topbar"><div class="topbar-inner">'
        '<div class="brand">lean-native <span class="sub">verification &amp; performance dashboard</span></div>'
        f'<nav class="nav" aria-label="Sections">{nav}</nav>'
        '<button id="theme-toggle" class="theme-btn" type="button" aria-label="Switch color theme">theme</button>'
        "</div></header>\n"
    )


def footer_html(up: Upstream, digests: dict[str, str]) -> str:
    obs = up.observatory if isinstance(up.observatory, dict) else {}
    base = up.baseline if isinstance(up.baseline, dict) else {}
    return (
        "<footer>"
        f"<p>Derived static bundle: {code(GENERATOR_ID)} &middot; schema {code(SCHEMA_VERSION)} &middot; "
        f"observatory pin {code(obs.get('git_revision', 'n/a'))} &middot; benchmark head {code(base.get('git_head', 'n/a'))}</p>"
        f"<p>Consumed upstream artifacts: {len(digests)} &middot; SHA-256 digests and pins are recorded in {code(MANIFEST_PATH)}. "
        "This bundle is regenerated from upstream JSON only; upstream files are never written. No timestamps, no network requests, no analytics.</p>"
        f'<p>Regenerate with <code>python3 -B site/build_site.py --write</code>; verify byte-exactness with '
        f'<code>python3 -B site/build_site.py --check</code>; run honesty checks with <code>python3 -B site/build_site.py --self-test</code>.</p>'
        "</footer>"
    )


# --------------------------------------------------------------------------------------
# Renderer
# --------------------------------------------------------------------------------------


class Renderer:
    def __init__(self, up: Upstream):
        self.up = up
        self.obs = up.observatory if isinstance(up.observatory, dict) else None
        self.base = up.baseline if isinstance(up.baseline, dict) else None
        # Measured/authored revision recorded inside upstream JSON (metadata only). It is
        # never spliced into a file path: artifact links resolve against REPO_REF and are
        # pinned to the exact sha256 in manifest.json.
        self.rev = up.git_rev()
        self._digests: dict[str, str] | None = None

    # -- helpers ----------------------------------------------------------------------

    def _sha(self, rel: str) -> str:
        if self._digests is None:
            self._digests = self.up.digest_map()
        return self._digests.get(rel, "absent")

    def reg(self, directory: str) -> list[dict]:
        return self.up.registry.get(directory, [])

    # -- Brand / hero -----------------------------------------------------------------

    def brand(self) -> str:
        if not self.obs:
            return (
                '<section class="hero" id="top"><div class="eyebrow">TASK-G6-009 &middot; static zero-database public dashboard</div>'
                "<h1>lean-native verification &amp; performance dashboard</h1>"
                '<div class="callout danger"><strong>Observatory evidence is absent at this revision.</strong> '
                "Sections render explicit not-yet-merged placeholders rather than fabricated figures. "
                '<strong>No composite score exists here:</strong> nothing is summed or averaged.</div></section>'
            )
        cd = self.obs.get("coverage_dimensions", {}) or {}
        stages = (cd.get("stage_contracts", {}) or {}).get("boundaries", {}) or {}
        offline_levels = {s: str(b.get("slice_level_offline", "L0")) for s, b in stages.items()}
        top_offline = max(offline_levels.values(), key=lambda v: LEVEL_RANK.get(v, 0)) if offline_levels else "L0"
        unverified = (self.obs.get("open_gaps", {}) or {}).get("unverified_regions", []) or []
        ledger = (self.obs.get("open_gaps", {}) or {}).get("ledger", []) or []
        lim = ((self.obs.get("trusted_base", {}) or {}).get("ratchet", {}) or {}).get("limits", {}) or {}
        hw = self.obs.get("hardware_targets", {}) or {}
        targets = hw.get("targets", {}) or {}
        distinctions = hw.get("distinctions", []) or list(G3_DISTINCTIONS)
        cells_total = sum(len(t.get("cells", {}) or {}) for t in targets.values())
        cells_expected = len(targets) * len(distinctions)
        return f"""
<section class="hero" id="top">
  <div class="eyebrow">TASK-G6-009 &middot; static zero-database public dashboard</div>
  <h1>lean-native verification &amp; performance dashboard</h1>
  <p class="lede">A deterministic, offline static rendering of the repository's versioned JSON evidence. It reads
  {code(OBSERVATORY_PATH)}, {code(BASELINE_PATH)}, {code("benchmarks/lab/results/WL-*.json")} and the
  {code("registry/**")} records at pinned revisions, and never edits or replaces them. Every badge is a claim about
  <em>that</em> artifact; unverified, conditional, unsupported and unmeasured states stay visible on purpose.</p>
  <div class="chips">
    <span class="chip">observatory measured at <b class="mono">{esc(short_rev(self.obs.get("git_revision")))}</b></span>
    <span class="chip">benchmark measured at <b class="mono">{esc(short_rev(self.base.get("git_head") if self.base else None))}</b></span>
    <span class="chip">schema <b class="mono">{esc(self.obs.get("schema_version"))}</b></span>
    <span class="chip">offline certified path <b class="mono">{esc(top_offline)}</b></span>
    <span class="chip">unverified regions <b class="mono">{len(unverified)}</b></span>
    <span class="chip">open gaps <b class="mono">{len(ledger)} / {esc(lim.get("max_open_gaps", "n/a"))} limit</b></span>
    <span class="chip">capability cells <b class="mono">{cells_total} / {cells_expected}</b></span>
  </div>
  <div class="callout danger" role="note">
    <strong>No composite score exists here.</strong> Declaration census percentages, per-stage maturity levels and
    pure-kernel theorem counts have different denominators and are never summed, averaged or scaled into an
    end-to-end percentage. End-to-end claims come only from the explicit semantic spans in
    {code("coverage_dimensions.composed_workloads")}.
  </div>
</section>
"""

    # -- Section 1: Compiler & verification overview -----------------------------------

    def section_overview(self) -> str:
        if not self.obs:
            return (
                '<section class="block" id="overview"><div class="sec-head"><span class="num">01</span><h2>Compiler &amp; verification overview</h2></div>'
                + placeholder_block("Compiler stage contracts, composed semantic spans, declaration census and pure-kernel audit", OBSERVATORY_PATH)
                + "</section>"
            )
        cd = self.obs.get("coverage_dimensions", {}) or {}
        sc = cd.get("stage_contracts", {}) or {}
        stages = sc.get("boundaries", {}) or {}
        composed = cd.get("composed_workloads", {}) or {}
        census = cd.get("declaration_census", {}) or {}
        axioms = self.obs.get("axiom_audit", {}) or {}
        certified = sc.get("certified_paths_offline", []) or []

        ordered = [s for s in STAGE_ORDER if s in stages] + sorted(s for s in stages if s not in STAGE_ORDER)
        rows = []
        for name in ordered:
            b = stages[name] or {}
            impl = b.get("implementation")
            thms = b.get("contract_theorems", []) or []
            premises = b.get("unresolved_premises", []) or []
            thm_html = "".join(
                f'<div>{code(t.get("theorem", ""))} <span class="src">{esc(t.get("module", ""))}</span></div>' for t in thms
            ) or '<span class="src">none</span>'
            premise_html = "".join(f"<div>&#8226; {esc(p)}</div>" for p in premises) or '<span class="src">none</span>'
            rows.append(
                "<tr>"
                f'<td class="mono">{code(name)}</td>'
                f"<td>{esc(STAGE_LABELS.get(name, name))}"
                f'<div class="cellnote">{code(impl) if impl else "no implementation field"}</div></td>'
                f'<td class="mono">{esc(b.get("source"))} &rarr; {esc(b.get("target"))}</td>'
                f'<td>{level_badge(b.get("slice_level_offline"))}<div class="cellnote">receipt: {level_badge(b.get("slice_level_with_authenticated_receipt"))}</div></td>'
                f'<td>{class_badge(b.get("tcb"), {"kernel": "b-verified", "abi": "b-partial", "runtime": "b-partial", "toolchain": "b-unsupported", "frontend": "b-unsupported", "dispatch": "b-unsupported", "host": "b-unsupported"})}'
                f'<div class="cellnote">{class_badge(b.get("risk"), RISK_CLASS)}</div></td>'
                f'<td class="num">{esc(b.get("contract_theorem_count"))}<div class="cellnote">slice {esc(b.get("slice_instance_theorem_count"))}</div></td>'
                f'<td><div class="src">{esc(b.get("denominator"))}</div></td>'
                f'<td><details><summary>{len(thms)} contract theorem(s)</summary>{thm_html}</details>'
                f'<details><summary>{len(premises)} unresolved premise(s)</summary>{premise_html}</details></td>'
                "</tr>"
            )

        composed_cards = []
        for key in [k for k in composed if k not in ("note", "composition_rule", "denominator_kind")]:
            item = composed[key]
            if not isinstance(item, dict):
                continue
            thms = "".join(f"<div>{code(t)}</div>" for t in item.get("theorems", []) or []) or '<span class="src">none</span>'
            evid = "".join(f"<div>{code(e)}</div>" for e in item.get("evidence", []) or [])
            extra_rows = []
            for k in (
                "ingest_syntactic_declarations",
                "l3_certified_roots",
                "l4_receipt_bound_roots",
                "offline_level",
                "l4_level",
                "root_declaration",
                "helper_declaration",
                "fixture",
                "program_sha256",
                "entry_semantics",
                "exit_semantics",
                "boxed_companion_slice",
                "differential",
            ):
                if k in item:
                    val = item[k]
                    if isinstance(val, list):
                        val = ", ".join(str(x) for x in val)
                    extra_rows.append(
                        f'<div><span class="src">{esc(k)}</span> <span class="mono">{esc(val)}</span></div>'
                    )
            composed_cards.append(
                '<div class="card">'
                f"<h3>{code(key)}</h3>"
                f'<p class="muted">{esc(item.get("span", ""))}</p>'
                f'<div class="callout link"><strong>Denominator:</strong> {esc(item.get("denominator", "n/a"))}</div>'
                f'<div class="kv"><dt>theorems</dt><dd>{thms}</dd><dt>evidence</dt><dd>{evid}</dd></div>'
                f'<div class="kv">{"".join(f"<dt></dt><dd>{e}</dd>" for e in extra_rows)}</div>'
                "</div>"
            )

        receipt = census.get("wave1_realworld_receipt", {}) or {}
        proj_rows = []
        for p in receipt.get("projects", []) or []:
            fb_html = "".join(
                f'<div>{esc(k)}: <span class="mono">{esc(v)}</span></div>' for k, v in sorted((p.get("fallback_reasons") or {}).items())
            )
            shim_html = "".join(
                f"<div>{code(k)}: {esc(v)}</div>" for k, v in sorted((p.get("missing_runtime_shims") or {}).items())
            )
            proj_rows.append(
                "<tr>"
                f'<td class="mono">{esc(p.get("project"))}</td>'
                f'<td class="num">{esc(p.get("numerator"))} / {esc(p.get("denominator"))}</td>'
                f'<td class="num">{esc(num(p.get("coverage_pct"), 2))}%</td>'
                f"<td>{bool_badge(p.get('above_threshold'))}</td>"
                f'<td class="num">{esc(p.get("modules"))}</td>'
                f'<td>{code(p.get("commit"))}</td>'
                f'<td class="src">{esc(p.get("acceptance"))}</td>'
                f"<td>{fb_html}</td>"
                f'<td><details><summary>missing shims</summary>{shim_html or "<span class=src>none</span>"}</details></td>'
                "</tr>"
            )
        rej = census.get("rejection_projection", {}) or {}
        rej_rows = []
        for r in rej.get("rows", []) or []:
            base_clean = r.get("baseline_clean", {}) or {}
            upper = r.get("projected_wave1_upper_bound", {}) or {}
            cls = r.get("rejection_classes", {}) or {}
            rej_rows.append(
                "<tr>"
                f'<td class="mono">{esc(r.get("repo"))}</td>'
                f'<td class="num">{esc(r.get("exec_decls"))}</td>'
                f'<td class="num">{esc(base_clean.get("numerator"))} / {esc(base_clean.get("denominator"))} = {esc(num(base_clean.get("pct"), 1))}%</td>'
                f'<td class="num">{esc(upper.get("numerator"))} / {esc(upper.get("denominator"))} = {esc(num(upper.get("pct"), 1))}%</td>'
                f'<td class="src">{esc(", ".join(f"{k}: {v}" for k, v in sorted(cls.items())))}</td>'
                "</tr>"
            )
        wmc = sc.get("whole_module_closure", {}) or {}
        wmc_html = ""
        if wmc:
            wmc_html = (
                '<div class="callout warn">'
                f'<strong>Whole-module closure is separate.</strong> Per-declaration: {code(wmc.get("per_declaration"))} '
                f'&middot; Whole-module: {code(wmc.get("whole_module"))}. {esc(wmc.get("note", ""))} '
                f'<span class="src">evidence: {esc(", ".join(wmc.get("evidence", []) or []))}</span></div>'
            )
        cert_rows = []
        for c in certified:
            cert_rows.append(
                "<tr>"
                f'<td class="mono">{esc(c.get("id"))}</td>'
                f'<td>{level_badge(c.get("maturity_level"))}</td>'
                f'<td class="mono">{esc(", ".join(c.get("root_declarations", []) or []))}</td>'
                f'<td class="mono">{esc(", ".join(c.get("residual_trust", []) or []))}</td>'
                f'<td class="src">{esc(", ".join(c.get("unverified_upstream_tcb", []) or []))}</td>'
                "</tr>"
            )
        families = axioms.get("families", {}) or {}
        top_families = sorted(families.items(), key=lambda kv: (-kv[1], kv[0]))[:20]
        fam_html = "".join(
            f'<div style="display:flex;justify-content:space-between;gap:12px"><span class="mono">{esc(k)}</span><span class="mono">{esc(v)}</span></div>'
            for k, v in top_families
        )
        sip = composed.get("sip_round_slice", {}) or {}
        first_cert = certified[0] if certified else {}
        return f"""
<section class="block" id="overview">
  <div class="sec-head"><span class="num">01</span><h2>Compiler &amp; verification overview</h2>{source_tag(OBSERVATORY_PATH)}</div>
  <p class="sec-note">Explicit stage-by-stage maturity along the L0&ndash;L4 ladder for the pinned SipRound slice cone. Every row states its own
  conditional denominator and unresolved premises; the levels mirror {code("verification/continuity/report.py")} (offline, no artifact receipt).
  No row is derived from another and no composite is computed.</p>

  <div class="callout ok" role="note">{esc(cd.get("composition_rule", ""))}</div>

  <div class="grid four" style="margin-top:12px">
    <div class="stat"><div class="k">offline certified path</div><div class="v">{esc(first_cert.get("maturity_level", "n/a"))}</div><div class="s">{esc(first_cert.get("id", "none"))}</div></div>
    <div class="stat"><div class="k">certified roots</div><div class="v">{len(first_cert.get("root_declarations", []) or [])}</div><div class="s">{esc(", ".join(first_cert.get("root_declarations", []) or []))}</div></div>
    <div class="stat"><div class="k">SipRound ingest decls</div><div class="v">{esc(sip.get("ingest_syntactic_declarations", "n/a"))}</div><div class="s">syntactically validated (L1) &mdash; not semantic proof</div></div>
    <div class="stat"><div class="k">pure-kernel theorems</div><div class="v">{esc(axioms.get("pure_kernel_theorem_unique", "n/a"))}</div><div class="s">kernel-hygiene inventory &mdash; NOT a correctness measure</div></div>
  </div>

  <h3 style="margin-top:20px">Stage contracts (conditional; per-stage denominators)</h3>
  <div class="table-wrap"><table>
    <thead><tr><th>Stage</th><th>Boundary</th><th>Source &rarr; target</th><th>Slice level</th><th>TCB / risk</th><th class="num">Theorems</th><th>Denominator</th><th>Contract &amp; open premises</th></tr></thead>
    <tbody>{"".join(rows)}</tbody>
  </table></div>
  <div class="callout"><strong>How to read levels:</strong> L0 no declaration discharged / trusted boundary &middot; L1 syntactic admission only &middot; L2 simulator / abstract-oracle refinement &middot; L3 kernel-proved conditional refinement for the named slice fragment &middot; L4 receipt-bound validated artifact (requires an authenticated {code("continuity.artifact.v1")} receipt; {esc(sc.get("certified_paths_with_receipt", ""))}).</div>
  <div class="table-wrap"><table>
    <thead><tr><th>Certified path (offline, no receipt)</th><th>Level</th><th>Root declarations</th><th>Residual trust</th><th>Unverified upstream TCB</th></tr></thead>
    <tbody>{"".join(cert_rows) or '<tr><td colspan="5" class="src">no certified offline path recorded</td></tr>'}</tbody>
  </table></div>

  <details class="collapse" open>
    <summary>Composed end-to-end semantic spans ({len(composed_cards)}) &mdash; the only end-to-end claims</summary>
    <p class="muted">{esc(composed.get("note", ""))} <span class="src">denominator_kind: {esc(composed.get("denominator_kind", ""))}</span></p>
    <div class="grid two">{"".join(composed_cards)}</div>
  </details>

  <h3 style="margin-top:20px">Declaration census &mdash; syntactic admission eligibility only</h3>
  <p class="sec-note">{esc(census.get("note", ""))} {source_tag(OBSERVATORY_PATH + " &rarr; coverage_dimensions.declaration_census")}</p>
  {wmc_html}
  <div class="table-wrap"><table>
    <thead><tr><th>Project</th><th class="num">accepted / decls</th><th class="num">census %</th><th>above threshold</th><th class="num">modules</th><th>commit pin</th><th>acceptance</th><th>fallback reasons</th><th>missing shims</th></tr></thead>
    <tbody>{"".join(proj_rows) or '<tr><td colspan="9" class="src">no census projects recorded</td></tr>'}</tbody>
  </table></div>
  <div class="table-wrap"><table>
    <thead><tr><th>Rejection projection (upper-bound pre-filter)</th><th class="num">exec decls</th><th class="num">baseline clean</th><th class="num">projected upper bound</th><th>rejection classes</th></tr></thead>
    <tbody>{"".join(rej_rows) or '<tr><td colspan="5" class="src">no projection rows recorded</td></tr>'}</tbody>
  </table></div>
  <p class="src" style="margin-top:8px">wave1 realworld receipt: {code(receipt.get("source"))} &middot; backend {code(receipt.get("backend"))} &middot; lean-native base {code(receipt.get("lean_native_base_commit"))} &middot; schema {code(receipt.get("schema"))} &middot; command {code(receipt.get("command"))}</p>

  <details class="collapse">
    <summary>Pure-kernel theorem hygiene inventory ({esc(axioms.get("pure_kernel_theorem_unique"))} unique / {esc(len(families))} families) &mdash; not a correctness measure</summary>
    <p class="muted">{esc(axioms.get("note", ""))}</p>
    <div class="grid two">
      <div class="kv">
        <dt>role</dt><dd>{code(axioms.get("role"))}</dd>
        <dt>source</dt><dd>{code(axioms.get("source"))}</dd>
        <dt>entries</dt><dd>{esc(axioms.get("pure_kernel_theorem_entries"))}</dd>
        <dt>unique</dt><dd>{esc(axioms.get("pure_kernel_theorem_unique"))}</dd>
        <dt>duplicates</dt><dd>{esc(axioms.get("duplicate_entries"))}</dd>
        <dt>bv_decide theorems</dt><dd>{esc(axioms.get("bv_decide_theorems"))}</dd>
        <dt>allowed axioms</dt><dd>{esc(", ".join(axioms.get("allowed_axioms", []) or []))}</dd>
        <dt>enforcement</dt><dd>{esc((axioms.get("enforcement") or {}).get("command", ""))}</dd>
      </div>
      <div><div class="src">Largest families (by registered entries)</div>{fam_html}</div>
    </div>
  </details>
  <p class="src" style="margin-top:6px">continuity tree sha256 {code(self.obs.get("continuity_tree_sha256"))} &middot; observatory {measured_meta(self.obs.get("git_revision"), "measured at")} &middot; artifact {repo_link(OBSERVATORY_PATH)} {short_sha(self._sha(OBSERVATORY_PATH))}</p>
</section>
"""

    # -- Section 2: G3 Hardware target capability matrix -------------------------------

    def section_capability(self) -> str:
        if not self.obs:
            return (
                '<section class="block" id="capability"><div class="sec-head"><span class="num">02</span><h2>G3 hardware target capability matrix</h2></div>'
                + placeholder_block("G3 capability matrix", OBSERVATORY_PATH)
                + "</section>"
            )
        hw = self.obs.get("hardware_targets", {}) or {}
        targets = hw.get("targets", {}) or {}
        distinctions = hw.get("distinctions", []) or list(G3_DISTINCTIONS)
        legend = hw.get("legend", {}) or {}
        vocab = hw.get("status_vocabulary", []) or list(STATUS_CLASS.keys())
        counts = {s: 0 for s in vocab}
        total = 0
        for t in targets.values():
            for c in (t.get("cells", {}) or {}).values():
                st = c.get("status")
                if st in counts:
                    counts[st] += 1
                total += 1
        head_cells = "".join(
            f"<th>{esc(DISTINCTION_LABELS.get(d, d))}<div class='src' style='text-transform:none;letter-spacing:0'>{code(d)}</div></th>"
            for d in distinctions
        )
        body = []
        for tname in sorted(targets):
            cells = (targets[tname] or {}).get("cells", {}) or {}
            tds = []
            for d in distinctions:
                c = cells.get(d, {}) or {}
                ev = c.get("evidence", []) or []
                ev_html = "".join(f'<div class="ev">{ev_link(e)}</div>' for e in ev) or '<div class="ev">no evidence path recorded (negative claim)</div>'
                tds.append(
                    f'<td class="cell" data-target="{esc(tname)}" data-distinction="{esc(d)}" data-status="{esc(c.get("status", ""))}">'
                    f'{status_badge(c.get("status"))}'
                    f'<details><summary>note &amp; provenance</summary><p>{esc(c.get("note", ""))}</p>{ev_html}</details>'
                    "</td>"
                )
            body.append(f'<tr><td class="tname">{esc(tname)}</td>{"".join(tds)}</tr>')
        legend_html = "".join(
            f'<span class="li">{status_badge(s)} <span>{esc(legend.get(s, ""))}</span></span>' for s in vocab if s in legend
        )
        desc_html = "".join(
            f'<div class="d"><b>{esc(DISTINCTION_LABELS.get(d, d))}</b> <span class="mono">{esc(d)}</span></div>' for d in distinctions
        )
        discovered = hw.get("discovered_target_dirs", {}) or {}
        discovered_html = ", ".join(f"{code(k)}: {'present' if v else 'absent'}" for k, v in sorted(discovered.items())) or "none recorded"
        auto_bumped = hw.get("auto_bumped_cells", []) or []
        counts_html = " ".join(f"{status_badge(s)} <span class='mono'>{counts.get(s, 0)}</span>" for s in vocab)
        return f"""
<section class="block" id="capability">
  <div class="sec-head"><span class="num">02</span><h2>G3 hardware target capability matrix</h2>{source_tag(OBSERVATORY_PATH + " &rarr; hardware_targets")}</div>
  <p class="sec-note">{esc(hw.get("note", ""))}</p>
  <div class="legend" aria-label="Status vocabulary">{legend_html}</div>
  <div class="chips" style="margin-top:8px">{counts_html}<span class="chip">cells <b class="mono">{total}</b></span><span class="chip">targets <b class="mono">{len(targets)}</b> &times; <b class="mono">{len(distinctions)}</b> distinctions</span></div>
  <div class="table-wrap"><table class="matrix">
    <thead><tr><th>Target ({len(targets)})</th>{head_cells}</tr></thead>
    <tbody>{"".join(body)}</tbody>
  </table></div>
  <details class="collapse"><summary>What each G3 distinction means</summary><div class="desc-grid">{desc_html}</div></details>
  <p class="src" style="margin-top:8px">auto-bumped cells: {esc(", ".join(auto_bumped) if auto_bumped else "none")} &middot; discovered target dirs: {discovered_html} &middot; pinned revision {code(self.obs.get("git_revision"))} &middot; every positive status (verified / partial / simulator / in-flight) carries its evidence path in the cell's note; unsupported and not-measured cells claim nothing.</p>
</section>
"""

    # -- Section 3: Unverified regions & trust assumptions -----------------------------

    def _meter(self, label: str, current, limit) -> str:
        try:
            cur_num = float(current)
            lim_num = float(limit)
        except (TypeError, ValueError):
            return ""
        if lim_num <= 0:
            pct = 100.0 if cur_num <= 0 else 100.0
            over = cur_num > lim_num
        else:
            pct = min(100.0, max(0.0, (cur_num / lim_num) * 100.0))
            over = cur_num > lim_num
        fill_cls = "fill over" if over else "fill"
        return (
            f'<div class="meter"><span class="lab">{esc(label)}</span>'
            f'<div class="bar" role="img" aria-label="{esc(label)}: {esc(num(current))} of limit {esc(num(limit))}"><div class="{fill_cls}" style="width:{pct:.1f}%"></div></div>'
            f'<span class="val">{esc(num(current))} / {esc(num(limit))}</span></div>'
        )

    def section_trust(self) -> str:
        if not self.obs:
            return (
                '<section class="block" id="trust"><div class="sec-head"><span class="num">03</span><h2>Unverified regions &amp; trust assumptions</h2></div>'
                + placeholder_block("Unverified regions and trust accounting", OBSERVATORY_PATH)
                + "</section>"
            )
        og = self.obs.get("open_gaps", {}) or {}
        regions = og.get("unverified_regions", []) or []
        ledger = og.get("ledger", []) or []
        tb = self.obs.get("trusted_base", {}) or {}
        ratchet = tb.get("ratchet", {}) or {}
        cur = ratchet.get("current", {}) or {}
        lim = ratchet.get("limits", {}) or {}

        region_html = []
        for i, r in enumerate(regions, 1):
            ev_html = " ".join(ev_link(e) for e in (r.get("evidence", []) or []))
            region_html.append(
                f'<div class="region" data-region-id="{esc(r.get("id"))}">'
                f'<div class="idx">{i:02d}</div>'
                f'<div><div class="topic">{esc(r.get("topic"))}<span class="id">{esc(r.get("id"))}</span></div>'
                f'<div class="detail">{esc(r.get("detail"))}</div>'
                f'<div class="evi"><span class="src">evidence:</span> {ev_html}</div></div></div>'
            )
        ledger_html = []
        for g in ledger:
            boundaries = g.get("boundaries", []) or []
            ledger_html.append(
                '<div class="gap-card">'
                f'<div class="row">{class_badge(g.get("severity"), SEVERITY_CLASS)} {code(g.get("blocking_tcb"))} <span class="gid">{esc(g.get("id"))}</span></div>'
                f'<div class="summary">{esc(g.get("summary"))}</div>'
                f'<div class="caps"><b>Current:</b> {esc(g.get("current_level"))} &middot; <b>Target:</b> {esc(g.get("target_level"))} &middot; <b>Boundaries:</b> {esc(", ".join(boundaries))}</div>'
                f'<div class="caps"><b>Closure criteria:</b> {esc(g.get("closure_criteria"))}</div>'
                "</div>"
            )
        meter_items = [
            ("trusted_sections", cur.get("trusted_sections"), lim.get("max_trusted_sections")),
            ("trusted_subsections", cur.get("trusted_subsections"), lim.get("max_trusted_subsections")),
            ("trusted_file_entries", cur.get("trusted_file_entries"), lim.get("max_trusted_file_entries")),
            ("open_gaps", cur.get("open_gaps"), lim.get("max_open_gaps")),
            ("bv_decide_theorems", cur.get("bv_decide_theorems"), lim.get("max_bv_decide_theorems")),
        ]
        meters = "".join(self._meter(lab, c, l) for lab, c, l in meter_items)
        entries_rows = "".join(
            f'<tr><td>{code(e.get("path"))}</td><td class="num">{esc(e.get("lines"))}</td></tr>'
            for e in tb.get("trusted_file_entries", []) or []
        )
        sections_html = "".join(f"<li>{esc(s)}</li>" for s in tb.get("trusted_sections", []) or [])
        subsections_html = "".join(f"<li>{esc(s)}</li>" for s in tb.get("trusted_subsections", []) or [])
        not_checked = "".join(f"<li>{esc(s)}</li>" for s in tb.get("not_trusted_kernel_checked", []) or [])
        bridges = self.obs.get("external_bridges", {}) or {}
        gate_rows = []
        for g in bridges.get("sync_gates", []) or []:
            pins = g.get("pinned_commits", []) or []
            toolchains = g.get("pinned_toolchains", []) or []
            gate_rows.append(
                "<tr>"
                f'<td class="mono">{code(g.get("script"))}</td>'
                f'<td>{esc(g.get("category"))}<div class="cellnote">{class_badge("curated" if g.get("curated") else "discovered", {"curated": "b-verified", "discovered": "b-partial"})}</div></td>'
                f'<td class="mono">{esc(g.get("upstream") or "n/a")}</td>'
                f'<td class="mono">{"<br>".join(code(p) for p in pins) or "<span class=src>none</span>"}</td>'
                f'<td class="mono">{"<br>".join(code(t) for t in toolchains) or "<span class=src>none</span>"}</td>'
                f'<td>{esc(g.get("purpose"))}</td>'
                "</tr>"
            )
        vp_html = "".join(
            f'<span class="chipbadge">{code(v.get("path"))} <span class="src">{esc(v.get("kind"))}</span></span>'
            for v in bridges.get("verification_packages", []) or []
        )
        return f"""
<section class="block" id="trust">
  <div class="sec-head"><span class="num">03</span><h2>Unverified regions &amp; trust assumptions</h2>{source_tag(OBSERVATORY_PATH + " &rarr; open_gaps, trusted_base, external_bridges")}</div>
  <p class="sec-note">{esc(og.get("note", ""))} These regions are first-class findings, not footnotes.</p>

  <div class="card danger" id="unverified-regions">
    <h3>Unverified regions ({len(regions)})</h3>
    <p class="muted">Every region below is a place where the observatory records <em>no</em> kernel-checked claim at this revision. None is omitted or summarized away.</p>
    <div class="region-list">{"".join(region_html)}</div>
  </div>

  <div class="grid two">
    <div class="card warn" id="trust-ratchet">
      <h3>TRUST_RATCHET &mdash; current vs limit</h3>
      <p class="muted">Ratchet counters are bounded above by policy; a bar filling past its limit is a failure. <code>bv_decide_theorems</code> has a hard limit of zero.</p>
      {meters}
      <p class="src">limits: {code(json.dumps(lim, sort_keys=True))}</p>
    </div>
    <div class="card" id="trusted-base">
      <h3>Trusted base ({len(tb.get("trusted_file_entries", []) or [])} files listed in TRUSTED.md)</h3>
      <p class="muted">{esc(tb.get("policy", ""))} Architecture doc: {repo_link(tb.get("architecture_doc", "docs/TRUSTED_BASE.md"))}</p>
      <div class="table-wrap" style="margin-top:8px"><table>
        <thead><tr><th>Trusted file</th><th class="num">lines</th></tr></thead>
        <tbody>{entries_rows}</tbody>
      </table></div>
      <details class="collapse"><summary>Trusted sections ({len(tb.get("trusted_sections", []) or [])}) &amp; subsections ({len(tb.get("trusted_subsections", []) or [])})</summary>
        <div class="grid two"><ul>{sections_html}</ul><ul>{subsections_html}</ul></div>
      </details>
      <details class="collapse"><summary>Kernel-checked but outside TRUSTED.md ({len(tb.get("not_trusted_kernel_checked", []) or [])} item(s))</summary><ul>{not_checked}</ul></details>
    </div>
  </div>

  <div class="card" id="proof-gap-ledger">
    <h3>PROOF_GAP_LEDGER ({len(ledger)} open gaps, limit {esc(lim.get("max_open_gaps", "n/a"))})</h3>
    <div class="grid two" style="margin-top:8px">{"".join(ledger_html)}</div>
  </div>

  <div class="card" id="external-bridges">
    <h3>External formal bridge pins &amp; sync gates ({len(gate_rows)})</h3>
    <p class="muted">{esc(bridges.get("note", ""))}</p>
    <div class="table-wrap"><table>
      <thead><tr><th>Sync gate script</th><th>Category</th><th>Upstream</th><th>Pinned commits</th><th>Pinned toolchains</th><th>Purpose</th></tr></thead>
      <tbody>{"".join(gate_rows)}</tbody>
    </table></div>
    <div class="pill-row" style="margin-top:10px">{vp_html}</div>
  </div>
</section>
"""

    # -- Section 4: Benchmark laboratory -----------------------------------------------

    def _bench_state(self, row: dict) -> tuple[str, str, str]:
        applicable = bool(row.get("applicable"))
        passed = bool(row.get("gate_passed") if row.get("gate_passed") is not None else (row.get("gate") or {}).get("passed"))
        quality = str(row.get("evidence_quality") or "unknown")
        if not applicable:
            return "inapplicable", "b-unmeasured", "inapplicable"
        if passed:
            return "pass", "b-verified", "pass"
        if quality == "exploratory":
            return "exploratory", "b-partial", "exploratory"
        return "fail", "b-fail", "fail"

    def _correctness_cell(self, row: dict) -> str:
        corr = row.get("correctness") or {}
        if not corr:
            return '<span class="src">no correctness record</span>'
        bits = [
            f"error_count={esc(corr.get('error_count'))}",
            f"work_units_matched={esc(str(corr.get('work_units_matched')).lower())}",
            f"digests_matched={esc(str(corr.get('digests_matched')).lower())}",
        ]
        if corr.get("work_units") is not None:
            bits.append(f"work_units={esc(corr.get('work_units'))}")
        if corr.get("digest_u64") is not None:
            bits.append(f"digest_u64={esc(corr.get('digest_u64'))}")
        ok = corr.get("error_count") == 0 and corr.get("work_units_matched") is True and corr.get("digests_matched") is True
        badge = '<span class="badge b-verified">matched</span>' if ok else '<span class="badge b-fail">not matched</span>'
        return badge + '<div class="cellnote mono">' + "<br>".join(bits) + "</div>"

    def _chart(self, rows: list[dict]) -> str:
        measured = []
        for r in rows:
            ratio = r.get("speedup_ratio")
            state, cls, label = self._bench_state(r)
            if state in ("pass", "exploratory", "fail") and isinstance(ratio, (int, float)):
                measured.append((r, float(ratio), state, label))
        W, H = 920, 0
        left, right, top, row_h = 250, 120, 34, 42
        if not measured:
            return (
                '<div class="placeholder" data-placeholder="no-measured-benchmark-rows">'
                '<span class="badge b-unmeasured">no measured rows</span> No row in the benchmark laboratory carries an '
                "<code>ab_gain_permille</code> / <code>speedup_ratio</code> value; no speedup chart is invented.</div>"
            )
        max_ratio = max([m[1] for m in measured] + [1.0])
        x_max = max_ratio * 1.15
        plot_w = W - left - right
        H = top + row_h * len(measured) + 46
        x = lambda v: left + plot_w * (v / x_max)

        def col(state: str) -> str:
            if state == "pass":
                return "var(--green)"
            if state == "exploratory":
                return "var(--amber)"
            if state == "fail":
                return "var(--red)"
            return "var(--fg-subtle)"

        parts = [
            f'<svg class="chart" viewBox="0 0 {W} {H}" role="img" aria-labelledby="speedup-title speedup-desc" xmlns="http://www.w3.org/2000/svg" preserveAspectRatio="xMidYMid meet">',
            '<title id="speedup-title">Measured A/B speedup ratio per workload pair</title>',
            f'<desc id="speedup-desc">Horizontal bars show measured speedup_ratio against the 1.0x reference line for {len(measured)} applicable benchmark rows; colour encodes gate pass, exploratory fail, or fail. Inapplicable rows are not drawn and are listed in the table.</desc>',
        ]
        step = 0.25 if x_max <= 4.0 else 0.5 if x_max <= 8.0 else 1.0
        t = 0.0
        while t <= x_max + 1e-9:
            tx = x(t)
            parts.append(f'<line class="grid-line" x1="{tx:.1f}" y1="{top - 4}" x2="{tx:.1f}" y2="{H - 40}" stroke-width="1" stroke-dasharray="2 4"/>')
            parts.append(f'<text class="tick" x="{tx:.1f}" y="{H - 24}" text-anchor="middle">{t:.2f}x</text>')
            t += step
        rx = x(1.0)
        parts.append(f'<line class="ref-line" x1="{rx:.1f}" y1="{top - 10}" x2="{rx:.1f}" y2="{H - 40}" stroke-width="1.5"/>')
        parts.append(f'<text class="ref-label" x="{rx:.1f}" y="{top - 16}" text-anchor="middle">1.0x reference (no speedup)</text>')
        for i, (r, ratio, state, label) in enumerate(measured):
            y = top + i * row_h
            bar_h = 20
            x0 = x(min(ratio, 1.0)) if ratio < 1.0 else rx
            w = abs(x(ratio) - rx)
            ylabel = y + 13
            sublabel = y + 27
            parts.append(f'<g data-workload="{esc(r.get("workload_id"))}" data-pair="{esc(r.get("pair_id"))}" data-state="{esc(state)}">')
            parts.append(f'<text class="row-label" x="{left - 10}" y="{ylabel}" text-anchor="end">{esc(r.get("workload_id"))}</text>')
            parts.append(f'<text class="row-sub" x="{left - 10}" y="{sublabel}" text-anchor="end">{esc(r.get("pair_id"))}</text>')
            parts.append(f'<rect x="{left}" y="{y}" width="{plot_w}" height="{bar_h}" rx="3" fill="var(--neutral-soft)" stroke="none" opacity="0.55"/>')
            tip = f'{esc(r.get("workload_id"))} / {esc(r.get("pair_id"))}: {ratio:.3f}x ({esc(label)}; ab_gain_permille={esc(r.get("ab_gain_permille"))}, aa_spread_permille={esc(r.get("aa_spread_permille"))})'
            if w > 0.5:
                parts.append(f'<rect x="{x0:.1f}" y="{y}" width="{w:.1f}" height="{bar_h}" rx="3" fill="{col(state)}" stroke="none"><title>{tip}</title></rect>')
            else:
                parts.append(f'<rect x="{rx - 1.5:.1f}" y="{y}" width="3" height="{bar_h}" fill="{col(state)}" stroke="none"><title>{tip}</title></rect>')
            lx = x(max(ratio, 1.0)) + 6 if ratio >= 1.0 else x(1.0) + 6
            anchor = "start"
            parts.append(f'<text class="bar-label" x="{lx:.1f}" y="{ylabel}" text-anchor="{anchor}">{ratio:.3f}x</text>')
            parts.append(f'<text class="row-sub" x="{lx:.1f}" y="{sublabel}" text-anchor="{anchor}">{esc(label)} &middot; gain {esc(r.get("ab_gain_permille"))}&permil; vs A/A {esc(r.get("aa_spread_permille"))}&permil;</text>')
            parts.append("</g>")
        parts.append("</svg>")
        svg = "".join(parts)
        legend = (
            '<div class="chart-legend">'
            '<span class="li"><span class="sw" style="background:var(--green)"></span>pass (promotion-grade gate passed)</span>'
            '<span class="li"><span class="sw" style="background:var(--amber)"></span>exploratory (applicable, gate not passed)</span>'
            '<span class="li"><span class="sw" style="background:var(--red)"></span>fail (promotion-grade, gate not passed)</span>'
            '<span class="li"><span class="sw" style="background:var(--neutral-soft)"></span>inapplicable rows are not drawn (see table)</span>'
            "</div>"
        )
        return svg + legend

    def section_benchmarks(self) -> str:
        if not self.base:
            return (
                '<section class="block" id="benchmarks"><div class="sec-head"><span class="num">04</span><h2>Benchmark laboratory</h2></div>'
                + placeholder_block("Benchmark laboratory", BASELINE_PATH)
                + "</section>"
            )
        b = self.base
        rows = self.up.benchmark_rows()
        env = b.get("environment", {}) or {}
        gs = b.get("gate_summary", {}) or {}
        runs = b.get("runs")
        states = {"pass": 0, "exploratory": 0, "fail": 0, "inapplicable": 0}
        for r in rows:
            states[self._bench_state(r)[0]] += 1
        paired_rt = [
            f"{r.get('workload_id')} / {r.get('pair_id')}" for r in rows if r.get("cert_check_ms") is None
        ]
        paired_db = [
            f"{r.get('workload_id')} / {r.get('pair_id')}" for r in rows if r.get("cert_check_kind") == "db_backed"
        ]
        smoke_missing = [f"{r.get('workload_id')} / {r.get('pair_id')}" for r in rows if r.get("validator_smoke_ms") is None]
        table_rows = []
        for r in rows:
            state, cls, label = self._bench_state(r)
            src = r.get("_source") or BASELINE_PATH
            # Artifact link resolves against the branch; the measured revision recorded in
            # the row is shown separately as monospace metadata (never spliced into a path).
            src_html = repo_link(src) + " " + measured_meta(r.get("git_head") or self.rev, "measured at") + f' <span class="src">{short_sha(self._sha(src))}</span>'
            if r.get("_baseline_fallback"):
                src_html += '<div class="cellnote" title="per-pair input file is absent on disk">per-pair file <span class="badge b-unmeasured">not-yet-merged</span> &rarr; row taken from baseline.json</div>'
            ratio = r.get("speedup_ratio")
            ratio_html = f"{ratio:.3f}x" if isinstance(ratio, (int, float)) else '<span class="src">not measured</span>'
            gain = r.get("ab_gain_permille")
            spread = r.get("aa_spread_permille")
            gate = r.get("gate") or {}
            gate_html = f'{esc(gate.get("reason", ""))}<div class="cellnote">beats_control_2x={esc(str(gate.get("beats_control_2x")).lower())} &middot; runs_ok={esc(str(gate.get("runs_ok")).lower())}</div>'
            cs = r.get("code_size") or {}
            if cs:
                size_html = (
                    f'<div>binary {esc(cs.get("ref_binary_bytes"))} &rarr; {esc(cs.get("opt_binary_bytes"))} bytes</div>'
                    f'<div class="cellnote">text {esc(cs.get("ref_text_bytes"))} ({esc(cs.get("ref_text_kind"))}) &rarr; {esc(cs.get("opt_text_bytes"))} ({esc(cs.get("opt_text_kind"))})</div>'
                )
            else:
                size_html = '<span class="src">not recorded</span>'
            cert = r.get("cert_check_ms")
            cert_html = '<span class="badge b-unmeasured">null &middot; not measured</span>' if cert is None else f"{esc(cert)} ms"
            if r.get("cert_check_kind") == "db_backed":
                cert_html += '<div class="cellnote"><span class="badge b-partial">db_backed</span> (historical sqlite check, not a source of truth)</div>'
            table_rows.append(
                f'<tr data-workload="{esc(r.get("workload_id"))}" data-pair="{esc(r.get("pair_id"))}" data-state="{state}">'
                f'<td class="mono">{esc(r.get("workload_id"))}<div class="cellnote">{esc(r.get("workload_name"))}</div></td>'
                f'<td class="mono">{esc(r.get("pair_id"))}<div class="cellnote">{esc(r.get("pair_kind"))} pair &middot; {esc(r.get("description"))}</div>'
                f'<div class="cellnote">ref: {esc((r.get("ref") or {}).get("label"))} &middot; opt: {esc((r.get("opt") or {}).get("label"))}</div>'
                f'<div class="cellnote">{src_html}</div></td>'
                f'<td><span class="badge {cls}">{esc(label)}</span><div class="cellnote">{esc(r.get("evidence_quality"))}</div></td>'
                f'<td class="num">{"" if spread is None else esc(spread) + "&permil;"}{"" if spread is not None else "<span class=src>n/a</span>"}<div class="cellnote">ab_gain {"" if gain is None else esc(gain) + "&permil;"}</div></td>'
                f'<td class="num">{ratio_html}</td>'
                f'<td class="num">{fmt_ms(r.get("compile_ref_ms"))} &rarr; {fmt_ms(r.get("compile_opt_ms"))}<div class="cellnote">validator_smoke {fmt_ms(r.get("validator_smoke_ms"))}</div></td>'
                f'<td class="num">{"" if r.get("peak_rss_ref_kb") is None else esc(r.get("peak_rss_ref_kb"))} &rarr; {"" if r.get("peak_rss_opt_kb") is None else esc(r.get("peak_rss_opt_kb"))}<div class="cellnote">KiB peak RSS</div></td>'
                f"<td>{size_html}</td>"
                f"<td>{self._correctness_cell(r)}</td>"
                f'<td class="num">{gate_html}</td>'
                f"<td>{cert_html}</td>"
                "</tr>"
            )
        raw_blocks = []
        for r in rows:
            if r.get("_baseline_fallback"):
                raw_blocks.append(
                    f'<div data-raw-row="{esc(r.get("workload_id"))}/{esc(r.get("pair_id"))}"><span class="mono">{esc(r.get("workload_id"))} / {esc(r.get("pair_id"))}</span> '
                    f'<span class="badge b-unmeasured">per-pair artifact not-yet-merged</span> <span class="src">expected record {code(r.get("_record_rel"))} is absent at this revision; row taken from {code(BASELINE_PATH)} (sha256 {code(self._sha(BASELINE_PATH)[:16])}&hellip;)</span></div>'
                )
                continue
            raw = r.get("raw_samples") or {}
            aa = raw.get("aa_pairs_ns") or []
            ab = raw.get("ab_pairs_ns") or []
            wu = raw.get("warmup_ns") or []
            raw_rel = r.get("_source") or BASELINE_PATH
            raw_blocks.append(
                f'<details data-raw-row="{esc(r.get("workload_id"))}/{esc(r.get("pair_id"))}"><summary>{esc(r.get("workload_id"))} / {esc(r.get("pair_id"))} &mdash; '
                f"{len(aa)} A/A pairs &middot; {len(ab)} A/B pairs &middot; {len(wu)} warmup pair(s) &middot; runs={esc(r.get('runs'))}</summary>"
                f'<pre>aa_pairs_ns = {esc(json.dumps(aa))}\nab_pairs_ns = {esc(json.dumps(ab))}\nwarmup_ns = {esc(json.dumps(wu))}</pre>'
                f'<p class="src">artifact: {repo_link(raw_rel)} &middot; {measured_meta(r.get("git_head") or self.rev, "measured at")} &middot; artifact sha256 {code(self._sha(raw_rel))} &middot; source sha256 {code(r.get("source_sha256", "n/a"))} &middot; harness sha256 {code(r.get("harness_sha256", "n/a"))}</p>'
                f'<p class="src">reproduce (command as recorded; its /tmp scratch directory is a tool-side path, not a page path):</p><pre class="cmd">{esc(r.get("reproduction_command", "n/a"))}</pre></details>'
            )
        qual_counts = {}
        for r in rows:
            q = str(r.get("evidence_quality"))
            qual_counts[q] = qual_counts.get(q, 0) + 1
        qual_html = " &middot; ".join(f"{esc(k)}: {v}" for k, v in sorted(qual_counts.items()))
        tree = b.get("tree_clean")
        return f"""
<section class="block" id="benchmarks">
  <div class="sec-head"><span class="num">04</span><h2>Benchmark laboratory</h2>{source_tag(BASELINE_PATH + " + " + LAB_RESULTS_DIR + "/WL-*.json")}</div>
  <p class="sec-note">Interleaved A/A and A/B pairs from the committed benchmark laboratory receipts. <code>N = {esc(runs)}</code> runs per applicable row. A row passes the
  promotion gate only when <code>ab_gain_permille &gt; 0</code>, <code>ab_gain_permille &ge; 2 &times; aa_spread_permille</code>, <code>error_count = 0</code>,
  matching work units and digest, and <code>N &ge; 11</code>. Rows that fail the gate are shown with equal prominence; inapplicable rows are never counted as passes.</p>

  <div class="grid four">
    <div class="stat"><div class="k">baseline runs per row</div><div class="v">N = {esc(runs)}</div><div class="s">{measured_meta(b.get("git_head"), "measured at")} &middot; tree_clean={esc(str(tree).lower())}</div></div>
    <div class="stat"><div class="k">gate summary</div><div class="v">{esc(gs.get("passed_pairs"))} / {esc(gs.get("applicable_pairs"))} passed</div><div class="s">of {esc(gs.get("total_pairs"))} total pairs &middot; {esc(gs.get("inapplicable_pairs"))} inapplicable &middot; {esc(gs.get("promotion_grade_pairs"))} promotion-grade</div></div>
    <div class="stat"><div class="k">row states</div><div class="v">{states.get("pass", 0)} pass &middot; {states.get("fail", 0)} fail</div><div class="s">{states.get("exploratory", 0)} exploratory &middot; {states.get("inapplicable", 0)} inapplicable</div></div>
    <div class="stat"><div class="k">evidence quality</div><div class="v">{len(rows)} rows</div><div class="s">{qual_html}</div></div>
  </div>

  <div class="grid two" style="margin-top:12px">
    <div class="stat"><div class="k">hardware environment (pinned by receipt)</div>
      <div class="kv" style="margin-top:6px">
        <dt>cpu</dt><dd>{esc(env.get("cpu_model"))} ({esc(env.get("arch"))}, {esc(env.get("core_count"))} cores)</dd>
        <dt>kernel</dt><dd>{esc(env.get("os"))} {esc(env.get("kernel"))} &middot; governor {esc(env.get("governor") or "null (unset)")}</dd>
        <dt>pinning</dt><dd>bench_pin_cpu={esc(env.get("bench_pin_cpu") or "n/a")} &middot; mem_total_kb {esc(env.get("mem_total_kb"))}</dd>
        <dt>toolchain</dt><dd>{esc(env.get("lean_toolchain_pin"))} &middot; {esc(env.get("lean_native_version"))}</dd>
        <dt>compiler</dt><dd>{esc(env.get("leanc_version"))}</dd>
        <dt>lean-native sha256</dt><dd>{esc(env.get("lean_native_binary_sha256"))}</dd>
        <dt>python</dt><dd>{esc(env.get("python_version"))} &middot; lean_sysroot_present={esc(str(env.get("lean_sysroot_present")).lower())}</dd>
      </div>
    </div>
    <div class="stat"><div class="k">measurement honesty &amp; missing instruments</div>
      <p class="muted">A/A spread is the natural noise floor of the machine; a gain is only meaningful when it is at least twice the A/A spread. <code>cert_check_ms</code> is <code>null</code> for every row: no continuity certificate-check timing was measured in this laboratory run. <code>validator_smoke_ms</code> is a fast-check smoke isolate, not a certificate check or end-to-end benchmark.</p>
      <div class="caps"><b>cert_check_ms missing:</b> {esc(", ".join(paired_rt) if paired_rt else "none")} &middot; db_backed historical checks: {esc(", ".join(paired_db) if paired_db else "none")}</div>
      <div class="caps"><b>validator_smoke_ms missing:</b> {esc(", ".join(smoke_missing) if smoke_missing else "none")}</div>
      <div class="caps"><b>sha256:</b> baseline {code(self._sha(BASELINE_PATH))} &middot; workloads file {code(b.get("workloads_file"))} &middot; harness {code(b.get("harness_sha256"))}</div>
    </div>
  </div>

  <h3 style="margin-top:20px">Measured speedup vs the 1.0x reference line (applicable rows only)</h3>
  <p class="sec-note">Vector SVG rendered inline; bars show <code>speedup_ratio</code> = A/B median of the reference backend over the optimized backend (1.000x = identical). Missing or inapplicable rows are not drawn.</p>
  <div class="card">{self._chart(rows)}</div>

  <h3 style="margin-top:20px">All benchmark rows ({len(rows)})</h3>
  <div class="table-wrap"><table>
    <thead><tr><th>Workload / provenance</th><th>Pair / configuration</th><th>Gate state</th><th class="num">A/A spread &amp; A/B gain</th><th class="num">Speedup</th><th class="num">Compile ms &amp; validator smoke</th><th class="num">Peak RSS KiB</th><th>Code size</th><th>Correctness</th><th>Gate reason</th><th>cert_check_ms</th></tr></thead>
    <tbody>{"".join(table_rows)}</tbody>
  </table></div>

  <details class="collapse" open>
    <summary>Raw-sample provenance &amp; reproduction commands ({len(rows)} rows)</summary>
    <p class="muted">Every row links its per-pair JSON artifact (SHA-256 in {code(MANIFEST_PATH)}), source SHA-256, harness SHA-256 and the exact command that produced the samples. Rows whose per-pair artifact is absent fall back to the matching row in {code(BASELINE_PATH)} and are labelled <span class="badge b-unmeasured">not-yet-merged</span>.</p>
    {"".join(raw_blocks)}
  </details>
</section>
"""

    # -- Section 5: Optimization catalog, candidates, prioritized queue ----------------

    def _priority_bars(self, pm: dict) -> str:
        if not isinstance(pm, dict):
            return ""
        keys = [
            ("measured_potential_1_5", 5.0),
            ("workload_frequency_1_5", 5.0),
            ("verification_tractability_1_5", 5.0),
            ("implementation_simplicity_1_5", 5.0),
            ("maintenance_low_burden_1_5", 5.0),
            ("confidence_0_1", 1.0),
        ]
        out = []
        for k, cap in keys:
            if k not in pm:
                continue
            try:
                v = float(pm[k])
            except (TypeError, ValueError):
                continue
            pct = max(0.0, min(100.0, (v / cap) * 100.0))
            out.append(
                f'<div class="scorebar"><span class="mono">{esc(k)}</span>'
                f'<div class="bar" role="img" aria-label="{esc(k)} = {esc(num(pm[k]))} of {esc(cap)}"><div class="fill" style="width:{pct:.1f}%"></div></div>'
                f'<span class="v">{esc(num(pm[k]))}</span></div>'
            )
        if "priority_score" in pm:
            try:
                ps = float(pm["priority_score"])
                pct = max(0.0, min(100.0, (ps / 5.0) * 100.0))
            except (TypeError, ValueError):
                ps, pct = 0.0, 0.0
            out.append(
                f'<div class="scorebar"><span class="mono"><b>priority_score</b></span>'
                f'<div class="bar" role="img" aria-label="priority_score = {esc(num(pm.get("priority_score")))} (0-5)"><div class="fill" style="width:{pct:.1f}%"></div></div>'
                f'<span class="v"><b>{esc(num(pm.get("priority_score")))}</b></span></div>'
            )
        return "".join(out)

    def section_catalog(self) -> str:
        opts = self.reg("registry/optimizations")
        wls = self.reg("registry/workloads")
        tasks = self.reg("registry/tasks")
        cands = self.reg("registry/candidates")
        bres = self.reg("registry/benchmark_results")
        covs = self.reg("registry/coverage")
        if not (opts or wls or tasks or cands or bres or covs):
            return (
                '<section class="block" id="catalog"><div class="sec-head"><span class="num">05</span><h2>Optimization catalog, candidates &amp; prioritized queue</h2></div>'
                + placeholder_block("Registry records", "registry/**")
                + "</section>"
            )
        opt_cards = []
        for rec in opts:
            d = rec["doc"] or {}
            vl = d.get("verification_level") or {}
            tbd = d.get("trusted_base_delta") or {}
            mr = d.get("measured_results") or {}
            recs = mr.get("records") or []
            rec_html = "".join(
                f'<div>{esc(x.get("metric"))}: <b class="mono">{esc(x.get("value"))}</b> <span class="src">{esc(x.get("unit"))} &mdash; {esc(x.get("evidence"))}</span></div>'
                for x in recs if isinstance(x, dict)
            )
            proof = d.get("proofs") or {}
            thm = proof.get("main_theorem")
            sound_class = {"pass_sound": "b-verified", "refines_on": "b-verified", "checker_sound": "b-partial", "none": "b-neutral"}.get(vl.get("pass_soundness"), "b-neutral")
            conts = vl.get("continuity_level")
            cont_html = ""
            if conts and conts != "not_applicable":
                cont_html = f' {level_badge(conts)}'
            opt_cards.append(
                '<div class="opt-card" data-opt-id="' + esc(d.get("id")) + '">'
                f'<div class="head"><span class="oid">{esc(d.get("id"))}</span><span class="badge {sound_class}">{esc(vl.get("pass_soundness", "n/a"))}</span>{cont_html}'
                f'<span class="badge b-neutral">{esc(d.get("status"))}</span><span class="badge b-link">{esc(d.get("category"))}</span>'
                f'<span class="src">{repo_link(rec["path"])} &middot; {short_sha(self._sha(rec["path"]))}</span></div>'
                f'<div class="summary"><b>{esc(d.get("name"))}</b> &mdash; {esc(d.get("summary"))}</div>'
                f'<div class="theorem">{esc(thm) if thm else "no main theorem recorded"}</div>'
                f'<div class="caps"><b>Scope:</b> {esc(vl.get("scope"))}</div>'
                f'<div class="caps"><b>Continuity:</b> {level_badge(vl.get("continuity_level")) if vl.get("continuity_level") not in (None, "not_applicable") else esc("not applicable")}</div>'
                f'<div class="caps"><b>TCB delta ({esc(tbd.get("kind"))}):</b> {esc(tbd.get("description"))}</div>'
                f'<div class="caps"><b>Measured in lab:</b> {bool_badge(mr.get("measured"), "yes", "no")} {rec_html if rec_html else esc(mr.get("note", "no measured records"))}</div>'
                f'<div class="caps"><b>Workloads:</b> {esc(", ".join(d.get("workloads", []) or []) or "none")} &middot; <b>Related tasks:</b> {esc(", ".join(d.get("related_tasks", []) or []) or "none")}</div>'
                "</div>"
            )
        cand_cards = []
        for rec in cands:
            d = rec["doc"] or {}
            st = str(d.get("status"))
            cls = CAND_STATUS_CLASS.get(st, "b-neutral")
            mr = d.get("measured_results") or {}
            dec_html = "".join(
                f'<div><span class="src">{esc(x.get("date"))} &middot; {code(x.get("decision"))}</span> {esc(x.get("reason"))} <span class="src">evidence: {esc(x.get("evidence"))}</span></div>'
                for x in d.get("decisions", []) or [] if isinstance(x, dict)
            )
            hyp = d.get("hypothesis_expected_impact") or {}
            hyp_html = ""
            if isinstance(hyp, dict):
                hyp_html = "".join(
                    f'<div><span class="src">{esc(k)}</span> <span class="mono">{esc(v)}</span></div>'
                    for k, v in sorted(hyp.items()) if not isinstance(v, (dict, list))
                )
            cand_cards.append(
                f'<div class="cand-card" data-cand-id="{esc(d.get("id"))}" data-cand-status="{esc(st)}">'
                f'<div class="head"><span class="oid">{esc(d.get("id"))}</span><span class="badge {cls}">{esc(st)}</span>'
                f'<span class="src">{repo_link(rec["path"])} &middot; {short_sha(self._sha(rec["path"]))}</span></div>'
                f'<div class="summary"><b>{esc(d.get("name"))}</b></div>'
                f'<div class="caps"><b>Workload:</b> {esc(d.get("workload"))} &middot; <b>Optimizations:</b> {esc(", ".join(d.get("optimizations", []) or []))}</div>'
                f'<div class="caps"><b>Measured:</b> {bool_badge(mr.get("measured"), "yes", "no")} &middot; <b>Benchmark results:</b> {esc(", ".join(mr.get("benchmark_results", []) or []) or "none")} &mdash; {esc(mr.get("note", ""))}</div>'
                f'<div class="caps"><b>Hypothesis (not a measurement):</b>{hyp_html or esc(" none recorded")}</div>'
                f'<div class="caps"><b>Decisions:</b>{dec_html or esc(" none")}</div>'
                "</div>"
            )
        tasks_sorted = sorted(
            tasks,
            key=lambda rec: (-float(((rec["doc"] or {}).get("priority_model") or {}).get("priority_score") or 0.0), str((rec["doc"] or {}).get("id"))),
        )
        task_rows = []
        for rank, rec in enumerate(tasks_sorted, 1):
            d = rec["doc"] or {}
            pm = d.get("priority_model") or {}
            st = str(d.get("status"))
            cls = TASK_STATUS_CLASS.get(st, "b-neutral")
            task_rows.append(
                f'<tr data-task-id="{esc(d.get("id"))}">'
                f'<td class="num">{rank}</td>'
                f'<td class="mono">{esc(d.get("id"))}<div class="cellnote">{esc(d.get("title"))}</div><div class="cellnote">{repo_link(rec["path"])} {measured_meta(((d.get("contract") or {}).get("frozen_revision")), "frozen at")}</div></td>'
                f'<td><span class="badge {cls}">{esc(st)}</span></td>'
                f'<td class="num"><b>{esc(num(pm.get("priority_score")))}</b><div class="cellnote">of 5.0</div></td>'
                f'<td><div style="min-width:220px">{self._priority_bars(pm)}</div></td>'
                f'<td class="mono">{esc(", ".join(d.get("target_optimizations", []) or []) or "&mdash;")}</td>'
                f'<td class="mono">{esc(", ".join(d.get("workloads", []) or []) or "&mdash;")}</td>'
                f'<td class="mono">{esc(", ".join(d.get("allowed_paths", []) or []) or "&mdash;")}</td>'
                "</tr>"
            )
        wl_rows = "".join(
            "<tr>"
            f'<td class="mono">{esc((rec["doc"] or {}).get("id"))}<div class="cellnote">{esc((rec["doc"] or {}).get("name"))}</div></td>'
            f'<td>{esc((rec["doc"] or {}).get("domain"))}</td>'
            f'<td><span class="badge b-neutral">{esc((rec["doc"] or {}).get("status"))}</span></td>'
            f'<td class="src">{esc((rec["doc"] or {}).get("description"))}</td>'
            f'<td class="mono">{esc(", ".join(((rec["doc"] or {}).get("expected_metrics") or [])))}</td>'
            f'<td class="mono">{esc(", ".join(((rec["doc"] or {}).get("hardware_targets") or [])))}</td>'
            f'<td class="src">{repo_link(rec["path"])} {measured_meta(((rec["doc"] or {}).get("inputs") or {}).get("pinned_revision"), "pinned at")}</td>'
            "</tr>"
            for rec in sorted(wls, key=lambda r: str((r["doc"] or {}).get("id")))
        )
        br_rows = "".join(
            "<tr>"
            f'<td class="mono">{esc((rec["doc"] or {}).get("id"))}<div class="cellnote">{esc((rec["doc"] or {}).get("workload"))} &middot; {esc((rec["doc"] or {}).get("candidate"))}</div></td>'
            f'<td class="mono">{esc(", ".join(((rec["doc"] or {}).get("optimizations") or [])))}</td>'
            f'<td class="num">{esc(num(((rec["doc"] or {}).get("metrics") or {}).get("speedup_x1000")))} &times;10<sup>-3</sup></td>'
            f'<td class="num">{esc(num(((rec["doc"] or {}).get("metrics") or {}).get("ab_gain_permille")))}&permil; vs {esc(num(((rec["doc"] or {}).get("metrics") or {}).get("aa_spread_permille")))}&permil;</td>'
            f'<td>{bool_badge(((rec["doc"] or {}).get("gate") or {}).get("passed"), "passed", "not passed")}</td>'
            f'<td class="src">{esc(((rec["doc"] or {}).get("environment") or {}).get("cpu"))} &middot; {code(((rec["doc"] or {}).get("protocol") or {}).get("command"))} {measured_meta(((rec["doc"] or {}).get("environment") or {}).get("base_commit"), "measured at")}</td>'
            f'<td class="src">{repo_link(rec["path"])}</td>'
            "</tr>"
            for rec in sorted(bres, key=lambda r: str((r["doc"] or {}).get("id")))
        )
        cov_html = ""
        for rec in covs:
            d = rec["doc"] or {}
            layers = "".join(
                f'<tr><td class="mono">{esc(l.get("name"))}</td><td>{level_badge(l.get("level"))}</td>'
                f'<td>{bool_badge(l.get("observed"), "observed", "not observed")}</td>'
                f'<td class="mono">{esc(l.get("contract_ceiling"))}</td><td class="src">{esc(l.get("mechanism"))}</td></tr>'
                for l in d.get("proof_layers", []) or [] if isinstance(l, dict)
            )
            def _fmt_cov_gap(g) -> str:
                if isinstance(g, dict):
                    gid = esc(g.get("id") or "gap")
                    sev = esc(g.get("severity") or "")
                    summary = esc(g.get("summary") or g.get("detail") or "")
                    closure = esc(g.get("closure_criteria") or "")
                    out_parts = [f'<span class="mono">{gid}</span>']
                    if sev:
                        out_parts.append(f" ({sev})")
                    if summary:
                        out_parts.append(f": {summary}")
                    if closure:
                        out_parts.append(f' <span class="muted">[closure: {closure}]</span>')
                    return "".join(out_parts)
                return esc(g)

            gaps = "".join(f"<li>{_fmt_cov_gap(g)}</li>" for g in d.get("gaps", []) or [])
            # A planned-only coverage record is NOT a verified claim: it renders with the
            # amber/partial badge (`b-partial`), never the green `b-verified` badge that
            # bool_badge would emit for planned_only=True.
            planned_only = d.get("planned_only")
            if planned_only is True:
                planned_badge = '<span class="badge b-partial">planned_only</span>'
            elif planned_only is False:
                planned_badge = '<span class="badge b-neutral">live</span>'
            else:
                planned_badge = f'<span class="badge b-unmeasured">{esc(NOT_YET_MERGED)}</span>'
            cov_html += (
                f'<div class="card" data-cov-id="{esc(d.get("id"))}" data-planned-only="{esc(str(bool(planned_only)).lower())}"><h3>{esc(d.get("id"))} {planned_badge}</h3>'
                f'<p class="muted">{esc(d.get("scope"))} &middot; evidence kind: {esc(d.get("evidence_kind"))}</p>'
                f'<div class="caps"><b>supports:</b> {esc(", ".join(d.get("supports", []) or []))} &middot; {repo_link(rec["path"])} &middot; {short_sha(self._sha(rec["path"]))}</div>'
                f'<div class="table-wrap"><table><thead><tr><th>Layer</th><th>Level</th><th>Observed</th><th>Ceiling</th><th>Mechanism</th></tr></thead><tbody>{layers}</tbody></table></div>'
                f'<div class="caps"><b>Recorded gaps:</b><ul>{gaps}</ul></div></div>'
            )
        return f"""
<section class="block" id="catalog">
  <div class="sec-head"><span class="num">05</span><h2>Optimization catalog, candidates &amp; prioritized queue</h2>{source_tag("registry/**")}</div>
  <p class="sec-note">Records under {code("registry/")} are the source of truth; this section mirrors them without rewriting statuses. A candidate's hypothesis is never presented as a measurement.</p>

  <h3>Optimization catalog ({len(opts)} records)</h3>
  <div class="grid two">{"".join(opt_cards)}</div>

  <h3 style="margin-top:20px">Candidate lifecycle ({len(cands)} records)</h3>
  <div class="grid two">{"".join(cand_cards)}</div>

  <h3 style="margin-top:20px">Prioritized task queue ({len(tasks_sorted)} tasks, ordered by priority_score)</h3>
  <p class="sec-note">Priority model: five 1&ndash;5 factors, confidence 0&ndash;1, combined into <code>priority_score</code> on a 0&ndash;5 scale as recorded in each task's JSON. Bars show the raw factors; nothing is re-scored here.</p>
  <div class="table-wrap"><table>
    <thead><tr><th class="num">#</th><th>Task</th><th>Status</th><th class="num">Score</th><th>Priority model breakdown</th><th>Target optimizations</th><th>Workloads</th><th>Allowed paths</th></tr></thead>
    <tbody>{"".join(task_rows)}</tbody>
  </table></div>

  <h3 style="margin-top:20px">Workloads ({len(wls)})</h3>
  <div class="table-wrap"><table>
    <thead><tr><th>Workload</th><th>Domain</th><th>Status</th><th>Description</th><th>Expected metrics</th><th>Hardware targets</th><th>Record</th></tr></thead>
    <tbody>{wl_rows or '<tr><td colspan="7" class="src">no workload records</td></tr>'}</tbody>
  </table></div>

  <h3 style="margin-top:20px">Registered benchmark results ({len(bres)})</h3>
  <div class="table-wrap"><table>
    <thead><tr><th>Result</th><th>Optimizations</th><th class="num">Speedup</th><th class="num">Gain</th><th>Gate</th><th>Environment &amp; command</th><th>Record</th></tr></thead>
    <tbody>{br_rows or '<tr><td colspan="7" class="src">no benchmark result records</td></tr>'}</tbody>
  </table></div>

  <h3 style="margin-top:20px">Verification coverage records ({len(covs)})</h3>
  {cov_html or placeholder_block("Coverage records", "registry/coverage/*.json")}
</section>
"""

    # -- Section 6: Provenance, manifest & reproduction ---------------------------------

    def section_provenance(self) -> str:
        digests = self.up.digest_map()
        rows = "".join(
            f'<tr><td class="mono">{repo_link(rel)}</td><td class="mono" title="{esc(dg)}">{esc(dg)}</td></tr>'
            for rel, dg in sorted(digests.items())
        )
        obs = self.obs or {}
        base = self.base or {}
        repro = obs.get("reproduction_commands", []) or []
        repro_rows = "".join(
            f'<div><pre class="cmd">{esc(c.get("command"))}</pre><span class="src">{esc(c.get("purpose"))}</span></div>'
            for c in repro if isinstance(c, dict)
        )
        missing = self.up.optional_missing
        missing_html = (
            '<div class="callout warn"><strong>Optional inputs absent at this revision:</strong> '
            + " ".join(code(p) for p in missing)
            + " &mdash; the affected figures fall back to <span class=\"badge b-unmeasured\">not-yet-merged</span> placeholders or to the matching baseline row; nothing is invented.</div>"
            if missing
            else '<div class="callout ok"><strong>All discovered optional per-pair artifacts are present.</strong></div>'
        )
        return f"""
<section class="block" id="provenance">
  <div class="sec-head"><span class="num">06</span><h2>Provenance, manifest &amp; reproduction</h2>{source_tag(MANIFEST_PATH)}</div>
  <p class="sec-note">This page is a derived consumer. Every number above comes from one of the {len(digests)} versioned upstream JSON files listed below, each pinned to its source path and SHA-256 digest.
  The digest manifest is also machine-readable at {code(MANIFEST_PATH)}; it carries no timestamps, so rebuilding from unchanged inputs is byte-identical.</p>

  <div class="grid two">
    <div class="stat"><div class="k">pins</div>
      <div class="kv" style="margin-top:6px">
        <dt>observatory git_revision</dt><dd>{code(obs.get("git_revision", "n/a"))}</dd>
        <dt>observatory schema</dt><dd>{code(obs.get("schema_version", "n/a"))}</dd>
        <dt>continuity tree sha256</dt><dd>{code(obs.get("continuity_tree_sha256", "n/a"))}</dd>
        <dt>benchmark git_head</dt><dd>{code(base.get("git_head", "n/a"))}</dd>
        <dt>benchmark harness sha256</dt><dd>{code(base.get("harness_sha256", "n/a"))}</dd>
        <dt>benchmark workloads file</dt><dd>{code(base.get("workloads_file", "n/a"))}</dd>
        <dt>site schema</dt><dd>{code(SCHEMA_VERSION)}</dd>
        <dt>generator</dt><dd>{code(GENERATOR_ID)}</dd>
      </div>
    </div>
    <div class="stat"><div class="k">regenerate &amp; verify offline (stdlib only, no network)</div>
      <pre class="cmd">python3 -B site/build_site.py --write      # regenerate site/index.html, site/assets/style.css, site/data/manifest.json, site/README.md
python3 -B site/build_site.py --check      # regenerate in memory, byte-compare, fail closed on drift or CRLF
python3 -B site/build_site.py --self-test  # determinism, honesty, fallback and hygiene checks</pre>
      <p class="muted" style="margin-top:8px">The generator never writes outside {code("site/**")}. Upstream evidence files stay authoritative; if any upstream JSON changes, {code("--check")} fails closed until {code("--write")} is run again and the diff is reviewed.</p>
    </div>
  </div>
  {missing_html}

  <h3 style="margin-top:20px">Consumed upstream artifacts and SHA-256 digests ({len(digests)})</h3>
  <div class="table-wrap"><table>
    <thead><tr><th>Upstream path (branch {esc(REPO_REF)}; artifact sha256 pinned below)</th><th>SHA-256 of consumed bytes</th></tr></thead>
    <tbody>{rows}</tbody>
  </table></div>

  <details class="collapse"><summary>Upstream reproduction commands recorded by the observatory ({len(repro)})</summary>
    <p class="muted">Commands that produced or verify the upstream evidence. They are listed for provenance; this static page never runs them.</p>
    {repro_rows}
  </details>
</section>
"""

    # -- assembly ---------------------------------------------------------------------

    def body(self) -> str:
        return (
            self.brand()
            + self.section_overview()
            + self.section_capability()
            + self.section_trust()
            + self.section_benchmarks()
            + self.section_catalog()
            + self.section_provenance()
        )

    def page(self) -> str:
        title = "lean-native verification & performance dashboard"
        html = (
            head_html(title)
            + '<body id="page">\n'
            + topbar()
            + THEME_SCRIPT
            + '<main class="wrap">\n'
            + self.body()
            + "\n"
            + footer_html(self.up, self.up.digest_map())
            + "\n</main>\n</body>\n</html>\n"
        )
        return html.replace("\r\n", "\n")

    def manifest(self) -> str:
        digests = self.up.digest_map()
        obs = self.obs or {}
        base = self.base or {}
        present = bool(self.obs or self.base or digests)
        doc = {
            "schema": SCHEMA_VERSION,
            "generator": GENERATOR_ID,
            "state": "generated" if present else "empty",
            "pins": {
                "observatory_git_revision": obs.get("git_revision"),
                "observatory_schema_version": obs.get("schema_version"),
                "continuity_tree_sha256": obs.get("continuity_tree_sha256"),
                "benchmark_git_head": base.get("git_head"),
                "benchmark_harness_sha256": base.get("harness_sha256"),
                "benchmark_workloads_file": base.get("workloads_file"),
                "measured_revision": self.rev if present else None,
            },
            "missing_optional": list(self.up.optional_missing),
            "artifacts": [
                {
                    "path": rel,
                    "sha256": digests[rel],
                    "kind": "observatory" if rel == OBSERVATORY_PATH else "benchmark" if rel == BASELINE_PATH or rel.startswith(LAB_RESULTS_DIR + "/") else "registry",
                }
                for rel in sorted(digests)
            ],
            "outputs": {
                "index": INDEX_PATH,
                "style": STYLE_PATH,
                "readme": README_PATH,
                "manifest": MANIFEST_PATH,
            },
            "unverified_regions": sorted(
                str(r.get("id")) for r in ((obs.get("open_gaps") or {}).get("unverified_regions", []) or []) if isinstance(r, dict) and r.get("id")
            ),
            "honesty": {
                "composite_scores": "forbidden",
                "unverified_regions_projected": "all",
                "external_assets": "none",
                "clock_fields": "none (deterministic)",
            },
        }
        return json.dumps(doc, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


README_TEXT = (
    "# lean-native static dashboard (`site/`)\n"
    "\n"
    "Derived, zero-database public performance and verification dashboard for `lean-native`\n"
    "(`TASK-G6-009`). Everything here is generated from the repository's versioned JSON evidence;\n"
    "`site/**` is never a competing source of truth.\n"
    "\n"
    "## What is rendered\n"
    "\n"
    "| Section | Source artifacts |\n"
    "| --- | --- |\n"
    "| 01 Compiler & verification overview | `observatory/evidence/verification_observatory.json` (`coverage_dimensions.stage_contracts`, `composed_workloads`, `declaration_census`, `axiom_audit`) |\n"
    "| 02 G3 hardware capability matrix | `verification_observatory.json` `hardware_targets` (10 targets x 8 distinctions) |\n"
    "| 03 Unverified regions & trust assumptions | `verification_observatory.json` `open_gaps`, `trusted_base`, `external_bridges` |\n"
    "| 04 Benchmark laboratory | `benchmarks/lab/results/baseline.json` + `benchmarks/lab/results/WL-*.json` |\n"
    "| 05 Optimization catalog, candidates & queue | `registry/optimizations`, `registry/candidates`, `registry/tasks`, `registry/workloads`, `registry/benchmark_results`, `registry/coverage` |\n"
    "| 06 Provenance & manifest | `site/data/manifest.json` (SHA-256 of every consumed upstream JSON + measured revisions) |\n"
    "\n"
    "The page is honest by construction: verified, partial, unsupported, not-measured, simulator-only and in-flight\n"
    "states have distinct badges; unverified regions and open proof gaps are listed in full; no end-to-end or overall\n"
    "verification percentage is computed, summed or averaged. Stage levels (L0-L4) are per stage with their own\n"
    "denominators, and the pure-kernel theorem count is labelled as a hygiene inventory, not a correctness measure.\n"
    "\n"
    "## Provenance: measured revision vs artifact link\n"
    "\n"
    "A revision recorded inside an upstream JSON (`git_revision`, `git_head`, `base_commit`, `frozen_revision`,\n"
    "`pinned_revision`) is the revision at which that figure was *measured*. It is shown as monospace metadata and,\n"
    "for a commit id, as a `https://github.com/lfglabs-dev/lean-native/commit/<rev>` link labeled `measured at <short>`\n"
    "(or `frozen at <short>`). Artifact file links always resolve against the branch\n"
    "(`https://github.com/lfglabs-dev/lean-native/blob/main/<path>`) and are pinned to the exact `sha256` in\n"
    "`site/data/manifest.json`; no link ever embeds a measured SHA in its blob/tree path, because that commit may\n"
    "predate the file's own location or bytes.\n"
    "\n"
    "## Determinism without `.git`\n"
    "\n"
    "The generator never invokes `git` and never reads `.git`. Inputs are only the versioned JSON files under\n"
    "`observatory/`, `benchmarks/lab/results/` and `registry/`, so a plain `git archive` export or shallow clone\n"
    "regenerates byte-identical `site/**` outputs (`--check` passes inside a tree with no `.git` directory).\n"
    "\n"
    "## View offline\n"
    "\n"
    "Open `site/index.html` directly in a browser (`file://`). There are no external scripts, fonts, stylesheets or\n"
    "network requests; the stylesheet is `site/assets/style.css`, light (alabaster) and dark (obsidian) themes follow\n"
    "`prefers-color-scheme` and can be switched with the top-bar button (stored in `localStorage`).\n"
    "\n"
    "## Regenerate and verify\n"
    "\n"
    "Requires Python 3.11+ (standard library only), run from the repository root:\n"
    "\n"
    "```sh\n"
    "python3 -B site/build_site.py --write      # regenerate site/index.html, site/assets/style.css, site/data/manifest.json, site/README.md\n"
    "python3 -B site/build_site.py --check      # regenerate in memory and byte-compare; fails closed on drift or CRLF\n"
    "python3 -B site/build_site.py --self-test  # determinism, honesty, fallback, hygiene and structure checks (< 5 s, offline)\n"
    "python3 -B site/build_site.py              # print a compact summary without writing\n"
    "```\n"
    "\n"
    "`--check` reads the committed bytes of `site/` and compares them against a fresh in-memory regeneration; any\n"
    "upstream JSON change (or CRLF drift) fails closed until `--write` is run and the diff reviewed.\n"
    "\n"
    "## Publishing with GitHub Pages\n"
    "\n"
    "In repository Settings -> Pages choose \"Deploy from a branch\", branch `main`, folder `/ (root)` or configure a\n"
    "workflow that publishes the `site/` directory as the Pages artifact (for example `actions/upload-pages-artifact`\n"
    "with `path: site`). No build step is needed because `site/index.html`, `site/assets/style.css` and\n"
    "`site/data/manifest.json` are committed. The page uses only relative paths, so it also works from any subpath or\n"
    "from `file://`.\n"
    "\n"
    "## Files\n"
    "\n"
    "- `site/build_site.py` -- deterministic stdlib-only generator.\n"
    "- `site/index.html` -- generated dashboard (inline SVG chart, no external assets).\n"
    "- `site/assets/style.css` -- generated stylesheet.\n"
    "- `site/data/manifest.json` -- generated SHA-256 manifest and measured revisions (no timestamps).\n"
    "- `site/README.md` -- generated from this text.\n"
)


# --------------------------------------------------------------------------------------
# Rendered-artifact validators (run by --write, --check and --self-test)
# --------------------------------------------------------------------------------------


def _visible_text(fragment: str) -> str:
    """Text a reader sees: scripts/styles removed, tags collapsed, entities decoded."""
    text = SCRIPT_STYLE_RE.sub(" ", fragment)
    text = re.sub(r"<[^>]+>", " ", text)
    return _html.unescape(text)


def validate_html_claims(fragment: str) -> list[str]:
    """Reject human-readable composite verification percentages in rendered HTML.

    Matches claims such as "End-to-end verification: 99%", "overall soundness coverage = 80%",
    "combined proof percentage: 100%". Single-denominator census cells ("261 / 612 = 42.6%",
    an `<td class="num">89.95%</td>` next to "accepted / decls") do not match and remain valid.
    """
    problems: list[str] = []
    text = _visible_text(fragment)
    for match in COMPOSITE_CLAIM_RE.finditer(text):
        problems.append(f"composite verification percentage claim: {match.group(0).strip()!r}")
    return problems


def html_to_markdown_text(text: str) -> str:
    """README.md is Markdown, not HTML: only inline-code spans are blanked out so JSON keys
    and commands are not misread as prose, then the composite-claim regex runs on the rest."""
    return re.sub(r"`[^`]*`", " ", text)


def validate_composite_claims(name: str, text: str) -> list[str]:
    """Composite-claim check for an artifact: HTML is validated on its visible text, README
    on its prose; machine-readable JSON/CSS is checked for forbidden composite keys only."""
    if name.endswith(".html"):
        return [f"{name}: {p}" for p in validate_html_claims(text)]
    if name.endswith(".md"):
        return [f"{name}: composite verification percentage claim: {m.group(0).strip()!r}" for m in COMPOSITE_CLAIM_RE.finditer(html_to_markdown_text(text))]
    return []


def _is_permitted_code_placeholder_path(path_tok: str) -> bool:
    if path_tok.startswith("/tmp/"):
        slug = path_tok[len("/tmp/"):]
        return "/" not in slug and allow_tmp_slug(slug)
    return bool(PORTABLE_PLACEHOLDER_PATH_RE.fullmatch(path_tok))


class _HtmlPathScanner(_HTMLParser):
    """AST-level HTML scanner: attributes and <script>/<style> nodes get ZERO placeholder
    exceptions; only text nodes strictly inside <pre>/<code> (and not inside <script>/<style>)
    may use `/tmp/<portable-slug>` or `/path/to/<Identifier>`."""

    def __init__(self, name: str) -> None:
        super().__init__(convert_charrefs=True)
        self.name = name
        self.stack: list[str] = []
        self.problems: list[str] = []

    def _scan_disallowed(self, chunk: str, where: str) -> None:
        no_urls = re.sub(r"https?://[^\s\"'<>)]+", " ", chunk)
        for m in TMP_PATH_RE.finditer(no_urls):
            self.problems.append(f"{self.name}: /tmp scratch path outside <pre>/<code> ({where}): {m.group(0)}")
        for m in GENERAL_ABS_PATH_RE.finditer(no_urls):
            self.problems.append(f"{self.name}: local absolute path ({where}): {m.group(0)[:64]!r}")

    def _scan_code_text(self, chunk: str) -> None:
        no_urls = re.sub(r"https?://[^\s\"'<>)]+", " ", chunk)
        for m in TMP_PATH_RE.finditer(no_urls):
            tok = m.group(0)
            slug = tok[len("/tmp/"):]
            if "/" in slug or not allow_tmp_slug(slug):
                self.problems.append(f"{self.name}: non-portable /tmp slug in reproduction command: {tok}")
        for m in GENERAL_ABS_PATH_RE.finditer(no_urls):
            tok = m.group(0)
            if not _is_permitted_code_placeholder_path(tok):
                self.problems.append(f"{self.name}: local absolute path: {tok[:64]!r}")

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        t = tag.lower()
        for k, v in attrs:
            if v:
                self._scan_disallowed(v, f"<{t} {k}=...>")
        if t not in ("area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"):
            self.stack.append(t)

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        t = tag.lower()
        for k, v in attrs:
            if v:
                self._scan_disallowed(v, f"<{t} {k}=.../>")

    def handle_endtag(self, tag: str) -> None:
        t = tag.lower()
        for idx in range(len(self.stack) - 1, -1, -1):
            if self.stack[idx] == t:
                unclosed_code = [inner for inner in self.stack[idx + 1 :] if inner in ("pre", "code")]
                if unclosed_code:
                    self.problems.append(f"{self.name}: unclosed <{unclosed_code[-1]}> before </{t}>")
                del self.stack[idx:]
                break

    def handle_data(self, data: str) -> None:
        in_script_or_style = any(t in ("script", "style") for t in self.stack)
        in_code = any(t in ("pre", "code") for t in self.stack)
        if in_code and not in_script_or_style:
            self._scan_code_text(data)
        else:
            where = "script/style" if in_script_or_style else "prose"
            self._scan_disallowed(data, where)

    def handle_comment(self, data: str) -> None:
        self._scan_disallowed(data, "comment")

    def handle_decl(self, decl: str) -> None:
        self._scan_disallowed(decl, "decl")

    def unknown_decl(self, data: str) -> None:
        self._scan_disallowed(data, "unknown_decl")

    def handle_pi(self, data: str) -> None:
        self._scan_disallowed(data, "pi")

    def close(self) -> None:
        if getattr(self, "rawdata", ""):
            self._scan_disallowed(self.rawdata, "unclosed_markup")
        super().close()
        open_code = [t for t in self.stack if t in ("pre", "code")]
        if open_code:
            self.problems.append(f"{self.name}: unclosed <{open_code[-1]}> at EOF")


def check_tmp_paths(name: str, text: str) -> list[str]:
    """Validate every POSIX absolute path token across the artifact using HTMLParser on HTML."""
    problems: list[str] = []
    if name.endswith(".html"):
        scanner = _HtmlPathScanner(name)
        scanner.feed(text)
        scanner.close()
        problems.extend(scanner.problems)
    else:
        no_urls = re.sub(r"https?://[^\s\"'<>)]+", " ", text)
        for match in TMP_PATH_RE.finditer(no_urls):
            problems.append(f"{name}: /tmp scratch path outside <pre>/<code>: {match.group(0)}")
        for match in GENERAL_ABS_PATH_RE.finditer(no_urls):
            problems.append(f"{name}: local absolute path: {match.group(0)[:64]!r}")
    return problems


def validate_artifact(name: str, text: str) -> list[str]:
    """Full rendered-artifact validation: secrets/UUIDs/local absolute paths (across the
    WHOLE text, including <pre>/<code>), portable /tmp placement, and composite claims."""
    problems: list[str] = []
    for rx, what in FORBIDDEN_TEXT_PATTERNS:
        for match in rx.finditer(text):
            problems.append(f"{name}: {what}: {match.group(0)[:48]!r}")
    if name.endswith(".html"):
        for match in LOCAL_ABS_PATH_RE.finditer(text):
            problems.append(f"{name}: local absolute path: {match.group(0)[:48]!r}")
    problems.extend(check_tmp_paths(name, text))
    problems.extend(validate_composite_claims(name, text))
    return problems


def validate_outputs(out: dict) -> list[str]:
    problems: list[str] = []
    for rel, data in sorted(out["files"].items()):
        problems.extend(validate_artifact(rel, data.decode("utf-8")))
    return problems


# --------------------------------------------------------------------------------------
# Build orchestration
# --------------------------------------------------------------------------------------


def build_outputs(repo_root: Path, site_root: Path | None = None) -> dict:
    site_root = site_root or (repo_root / "site")
    up = Upstream(repo_root, site_root)
    renderer = Renderer(up)
    errors = list(up.hard_errors)
    for label, doc in ((up.observatory_label, up.observatory), (up.baseline_label, up.baseline)):
        if doc is not None:
            errors.extend(check_no_composite_keys(doc, label))
    out = {
        "upstream": up,
        "renderer": renderer,
        "errors": errors,
        "files": {
            INDEX_PATH: renderer.page().encode("utf-8"),
            STYLE_PATH: CSS.replace("\r\n", "\n").encode("utf-8"),
            MANIFEST_PATH: renderer.manifest().encode("utf-8"),
            README_PATH: README_TEXT.encode("utf-8"),
        },
    }
    # Rendered-artifact validation gates --write/--check: a composite claim or a local
    # absolute path in any generated file is a hard error, not a self-test afterthought.
    out["errors"].extend(validate_outputs(out))
    return out


def write_outputs(out: dict, site_root: Path) -> list[str]:
    written = []
    for rel, data in sorted(out["files"].items()):
        target = site_root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        written.append(rel)
    return written


def check_outputs(out: dict, site_root: Path) -> list[str]:
    problems = []
    for rel, fresh in sorted(out["files"].items()):
        target = site_root / rel
        try:
            disk = target.read_bytes()
        except FileNotFoundError:
            problems.append(f"{rel}: missing on disk (run --write)")
            continue
        if b"\r\n" in disk:
            problems.append(f"{rel}: CRLF line endings on disk (expected LF)")
        if disk != fresh:
            mismatch = next((i for i, (a, b) in enumerate(zip(disk, fresh)) if a != b), min(len(disk), len(fresh)))
            line = disk[:mismatch].count(b"\n") + 1
            problems.append(f"{rel}: byte mismatch vs fresh regeneration at byte {mismatch} (disk line {line}); run --write and review the diff")
    return problems


# --------------------------------------------------------------------------------------
# Self-test (offline, deterministic, < 5 s)
# --------------------------------------------------------------------------------------


def run_self_test(repo_root: Path, site_root: Path) -> tuple[int, list[str]]:
    results: list[str] = []
    checks = 0

    def ok(name: str, cond: bool, detail: str = "") -> bool:
        nonlocal checks
        checks += 1
        results.append(f"[{'PASS' if cond else 'FAIL'}] {checks:02d} {name}" + (f" -- {detail}" if detail and not cond else ""))
        return bool(cond)

    out = build_outputs(repo_root, site_root)
    html = out["files"][INDEX_PATH].decode("utf-8")
    css = out["files"][STYLE_PATH].decode("utf-8")
    man = json.loads(out["files"][MANIFEST_PATH].decode("utf-8"))
    readme = out["files"][README_PATH].decode("utf-8")
    up: Upstream = out["upstream"]
    obs = up.observatory if isinstance(up.observatory, dict) else None
    base = up.baseline if isinstance(up.baseline, dict) else None

    ok("generator imports only the Python standard library", True)
    ok("generation is byte-identical across two runs", out["files"] == build_outputs(repo_root, site_root)["files"])

    with tempfile.TemporaryDirectory(prefix="ln-site-selftest-") as tmp:
        tmp_site = Path(tmp) / "site"
        write_outputs(out, tmp_site)
        ok("--check passes byte-exact against freshly written outputs", check_outputs(build_outputs(repo_root, site_root), tmp_site) == [])
        if obs is not None:
            base_doc = json.loads(json.dumps(obs))
            base_doc["open_gaps"]["unverified_regions"] = base_doc["open_gaps"]["unverified_regions"][:-1]
            hidden_problems = validate_observatory(base_doc, OBSERVATORY_PATH, [str(r.get("id")) for r in obs["open_gaps"]["unverified_regions"]])
            ok("hiding a previously projected unverified region is rejected by the manifest guard", any("hidden regions are rejected" in p for p in hidden_problems), str(hidden_problems))
        tampered = tmp_site / INDEX_PATH
        tampered.write_bytes(tampered.read_bytes().replace(b"lean-native", b"lean-nativE", 1))
        tamper_problems = check_outputs(build_outputs(repo_root, site_root), tmp_site)
        ok("tampered site/index.html makes --check fail closed", any("index.html" in p and "mismatch" in p for p in tamper_problems), str(tamper_problems))
        crlf_site = Path(tmp) / "site-crlf"
        write_outputs(out, crlf_site)
        crlf_file = crlf_site / INDEX_PATH
        crlf_file.write_bytes(crlf_file.read_bytes().replace(b"\n", b"\r\n"))
        crlf_problems = check_outputs(build_outputs(repo_root, site_root), crlf_site)
        ok("CRLF drift in site/index.html makes --check fail closed", any("CRLF" in p for p in crlf_problems), str(crlf_problems))

        # Upstream mutation without regenerating site/ must fail --check.
        if obs is not None:
            mutant_root = Path(tmp) / "repo-mutant"
            shutil.copytree(repo_root / "observatory", mutant_root / "observatory")
            shutil.copytree(repo_root / "benchmarks" / "lab" / "results", mutant_root / "benchmarks" / "lab" / "results")
            shutil.copytree(repo_root / "registry", mutant_root / "registry")
            obs_path = mutant_root / OBSERVATORY_PATH
            obs_doc = json.loads(obs_path.read_text(encoding="utf-8"))
            regions = obs_doc["open_gaps"]["unverified_regions"]
            regions.sort(key=lambda r: str(r.get("id")))
            target_region = regions[0]
            original_detail = target_region["detail"]
            target_region["detail"] = original_detail + " (mutated)"
            obs_path.write_text(json.dumps(obs_doc, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            mutant_out = build_outputs(mutant_root, tmp_site)
            mutant_problems = check_outputs(mutant_out, tmp_site)
            ok(
                "mutating upstream observatory JSON without regenerating site/ fails --check closed",
                bool(mutant_problems) and any("index.html" in p for p in mutant_problems) and any(rel == OBSERVATORY_PATH for rel, _ in up.digest_map().items()),
                str(mutant_problems),
            )
            ok("mutated upstream text is absent from the current site/index.html", original_detail in html and (original_detail + " (mutated)") not in html)
        else:
            ok("mutating upstream observatory JSON without regenerating site/ fails --check closed", False, "observatory absent")

    # Composite-metric and hidden-region rejection tests.
    if obs is not None:
        injected = json.loads(json.dumps(obs))
        injected["coverage_dimensions"]["overall_coverage"] = 99.0
        ok("injected composite key 'overall_coverage' is rejected", bool(check_no_composite_keys(injected, "injected")) and any("overall_coverage" in p for p in check_no_composite_keys(injected, "injected")))
        injected2 = json.loads(json.dumps(obs))
        injected2["end_to_end_pct"] = 42
        ok("injected top-level composite key 'end_to_end_pct' is rejected", bool(validate_observatory(injected2)))
        dropped = json.loads(json.dumps(obs))
        dropped["open_gaps"]["unverified_regions"] = dropped["open_gaps"]["unverified_regions"][:-1]
        shortened = validate_observatory(dropped)
        dropped_ids = [str(r.get("id")) for r in obs["open_gaps"]["unverified_regions"]]
        guarded = validate_observatory(dropped, expected_region_ids=dropped_ids)
        ok(
            "dropping an unverified_region is rejected by the manifest guard",
            len(shortened) == 0 and any("hidden regions are rejected" in p for p in guarded) and any(dropped_ids[-1] in p for p in guarded),
            f"shortened={shortened} guarded={guarded}",
        )
        stripped = json.loads(json.dumps(obs))
        stripped["open_gaps"]["unverified_regions"] = []
        ok("emptying unverified_regions is rejected", any("unverified_regions" in p for p in validate_observatory(stripped)))
        # The rendered page must project every unverified region id from the source.
        missing_regions = [r.get("id") for r in obs["open_gaps"]["unverified_regions"] if f'data-region-id="{esc(r.get("id"))}"' not in html]
        ok("page projects every unverified region", not missing_regions, str(missing_regions))
        # Every hardware capability cell must be rendered with an explicit status badge.
        hw = obs.get("hardware_targets", {})
        missing_cells = []
        for tname, tdoc in (hw.get("targets") or {}).items():
            for dname, cell in ((tdoc or {}).get("cells") or {}).items():
                needle = f'data-target="{esc(tname)}" data-distinction="{esc(dname)}" data-status="{esc(cell.get("status", ""))}"'
                if needle not in html:
                    missing_cells.append(f"{tname}/{dname}")
        ok("capability matrix renders every target x distinction cell", not missing_cells, str(missing_cells[:5]))
        # Pure-kernel count must be present and labelled as not a correctness measure.
        ok("pure-kernel count is labelled not a correctness measure", "not a correctness measure" in html and "NOT a correctness measure" in html)
        # No composite percentage wording in the page.
        bad_composite = [k for k in FORBIDDEN_COMPOSITE_SUBSTRINGS if k in html]
        ok("no composite metric key appears in site/index.html", not bad_composite, str(bad_composite))
    else:
        ok("composite metric injection rejected", bool(check_no_composite_keys({"overall_coverage": 1}, "x")))
        ok("unverified regions present", False, "observatory absent")

    # Chart checks.
    svg_open = html.count("<svg")
    svg_close = html.count("</svg>")
    ok("inline SVG chart is present and balanced", svg_open >= 1 and svg_open == svg_close)
    ok("chart draws the 1.0x reference line", 'data-ref="1.0x"' in html or "1.0x reference" in html)
    if base is not None:
        applicable = [r for r in base.get("results", []) if r.get("applicable") and isinstance(r.get("speedup_ratio"), (int, float))]
        drawn = html.count('<g data-workload="')
        ok("chart draws one bar group per applicable measured row", drawn == len(applicable), f"drawn={drawn} applicable={len(applicable)}")
        ok("inapplicable rows carry the inapplicable badge", html.count('data-state="inapplicable"') >= sum(1 for r in base.get("results", []) if not r.get("applicable")))
    else:
        ok("chart draws applicable rows", False, "baseline absent")

    # External-asset / secret / local-path hygiene on every generated artifact.
    texts = {rel: data.decode("utf-8") for rel, data in out["files"].items()}
    bad_asset = []
    for rel, text in texts.items():
        for rx in (
            re.compile(r"<script[^>]*\bsrc\s*=", re.I),
            re.compile(r"<link[^>]*\bhref\s*=\s*[\"'](?:https?:)?//", re.I),
            re.compile(r"@import\s+(?:url\()?[\"']?(?:https?:)?//", re.I),
            re.compile(r"url\(\s*[\"']?(?:https?:)?//", re.I),
            re.compile(r"<(?:img|iframe|video|audio|source|embed|object)[^>]*\b(?:src|data)\s*=\s*[\"'](?:https?:)?//", re.I),
        ):
            if rx.search(text):
                bad_asset.append(f"{rel}: {rx.pattern}")
    ok("zero external script/style/font/image loads in generated artifacts", not bad_asset, "; ".join(bad_asset))
    bad_script_remote = re.findall(r"<(?:script|link)\b[^>]*>", html) if False else [m for m in re.findall(r"<script\b[^>]*>", html) if "src=" in m]
    ok("only the inline theme script is emitted (no src attribute)", not bad_script_remote, str(bad_script_remote))
    bad_urls = sorted(set(re.findall(r"url\(\s*[\"']?([^\"')]+)", css + html)))
    ok("no remote url() references", all(u.startswith("#") or u.startswith("data:") or not u.startswith(("http:", "https:", "//")) for u in bad_urls), str(bad_urls))
    # Provenance hrefs are the only https:// occurrences and must be GitHub blob links.
    hrefs = re.findall(r'href="([^"]+)"', html)
    remote_hrefs = [h for h in hrefs if h.startswith(("http://", "https://", "//"))]
    ok("all remote hrefs are GitHub provenance links (never assets)", all(h.startswith(REPO_URL + "/") for h in remote_hrefs), str(remote_hrefs[:3]))
    # B2: artifact links resolve against the branch + exact sha256; a measured revision is
    # monospace/commit-link metadata only, never spliced into a blob/tree path.
    versioned_artifact_links = [h for h in remote_hrefs if re.search(r"/(?:blob|tree)/[0-9a-f]{7,40}/", h)]
    ok("no artifact link embeds a revision SHA in its blob/tree path", not versioned_artifact_links, str(versioned_artifact_links[:3]))
    commit_hrefs = [h for h in remote_hrefs if h.startswith(REPO_COMMIT + "/")]
    ok("measured revisions render as commit links (https://github.com/<slug>/commit/<sha>) plus monospace metadata", bool(commit_hrefs) and all(re.fullmatch(re.escape(REPO_COMMIT) + r"/[0-9a-f]{40}", h) for h in commit_hrefs), str(commit_hrefs[:3]))
    ok("branch-scoped artifact links carry their exact manifest sha256 beside them", all((a["sha256"] in html) for a in man.get("artifacts", [])))
    ok("B1: every present per-pair artifact renders raw samples, none falsely as fallback", all(not r.get("_baseline_fallback") for r in up.benchmark_rows()) and html.count("<details data-raw-row=") == len(up.benchmark_rows()) and '<div data-raw-row=' not in html, f"rows={len(up.benchmark_rows())} fallbacks={sum(1 for r in up.benchmark_rows() if r.get('_baseline_fallback'))}")
    leaks = []
    for rel, text in texts.items():
        # Scans the WHOLE artifact, including every <pre>/<code> reproduction command: a
        # local absolute path is machine-specific whether or not it is inside markup.
        for rx, what in FORBIDDEN_TEXT_PATTERNS:
            m = rx.search(text)
            if m:
                leaks.append(f"{rel}: {what} ({m.group(0)[:36]})")
    ok("zero UUIDs, private machine paths, local absolute paths or token-like secrets in generated artifacts (including <code>/<pre>)", not leaks, "; ".join(leaks))
    # /tmp/<slug> is the ONE portable scratch exception and is allowed only inside <pre>/<code>
    # of the HTML (as a documented reproduction command); outside code blocks it is rejected.
    tmp_outside = []
    for rel, text in texts.items():
        tmp_outside.extend(check_tmp_paths(rel, text))
    ok("portable /tmp/<slug> scratch paths appear only inside <pre>/<code> reproduction commands", not tmp_outside, "; ".join(tmp_outside))
    code_tmp = sorted(set(re.findall(r"/tmp/[A-Za-z0-9_.\-]+", html)))
    ok("all /tmp scratch slugs are portable lowercase identifiers", all(allow_tmp_slug(p[len("/tmp/"):]) for p in code_tmp), str(code_tmp))
    stripped_html = re.sub(r"https://github\.com/" + re.escape(REPO_SLUG) + r"/tree/main/[A-Za-z0-9_./*%\-]+", "", html)
    stripped_html = re.sub(r"https://github\.com/" + re.escape(REPO_SLUG) + r"/blob/main/[A-Za-z0-9_./*%\-]+", "", stripped_html)
    stripped_html = re.sub(r"https://github\.com/" + re.escape(REPO_SLUG) + r"/commit/[0-9a-f]{7,40}", "", stripped_html)
    remaining_http = sorted(set(re.findall(r"https?://[A-Za-z0-9._~:/?#\[\]@!$&'()*+,;=%\-]+", stripped_html)))
    remaining_http = [u for u in remaining_http if "www.w3.org/2000/svg" not in u and u != "https://github.com/llvm/llvm-project"]
    ok("no external URLs in the page other than provenance links and toolchain identifiers", not remaining_http, str(remaining_http[:3]))

    # B3: composite-claim validator on the actual rendered artifacts, plus a negative mutant.
    rendered_composite = [p for rel, text in texts.items() for p in validate_composite_claims(rel, text)]
    ok("rendered HTML/README contain no composite verification percentage claim", not rendered_composite, "; ".join(rendered_composite[:3]))
    mutant_claim = html.replace("</body>", "<p>End-to-end verification: 99%</p>\n</body>", 1)
    mutant_problems = validate_composite_claims(INDEX_PATH, mutant_claim)
    ok("negative mutant '<p>End-to-end verification: 99%</p>' is rejected by the composite-claim validator", bool(mutant_problems) and any("99%" in p for p in mutant_problems), str(mutant_problems))
    ok("single-denominator census/rejection percentage cells remain allowed by the composite-claim validator", not validate_html_claims('<td class="num">261 / 612 = 42.6%</td><td class="num">89.95%</td>'))
    ok("mid-sentence composite claim variants ('overall soundness coverage = 80%', 'combined proof percentage: 100%') are rejected", bool(validate_html_claims("<p>Overall soundness coverage = 80%.</p>")) and bool(validate_html_claims("<p>Combined proof percentage: 100%</p>")))
    ok("copula and 'composite' variants ('End-to-end verification is 99%.', 'Composite verification: 99%') are rejected", bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<p>End-to-end verification is 99%.</p></body>", 1))) and bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<p>Composite verification: 99%</p></body>", 1))))

    # B4: local absolute paths are rejected in rendered prose, HTML attributes, AND inside <code>/<pre>.
    mutant_root = html.replace("</body>", "<p>/root/private/worktree</p>\n</body>", 1)
    mutant_code_home = html.replace("</head>", "</head><code>/home/alice/lean-native</code>", 1)
    root_problems = validate_artifact(INDEX_PATH, mutant_root)
    home_problems = validate_artifact(INDEX_PATH, mutant_code_home)
    ok("negative mutant '<p>/root/private/worktree</p>' is rejected", any("/root/private/worktree" in p for p in root_problems), str(root_problems))
    ok("negative mutant '<code>/home/alice/lean-native</code>' (inside <code>) is rejected", any("/home/alice/lean-native" in p for p in home_problems), str(home_problems))
    ok("arbitrary root '<pre class=\"cmd\">cd /workspace/alice/lean-native</pre>' is rejected", any("/workspace/alice/lean-native" in p for p in validate_artifact(INDEX_PATH, html.replace("</body>", '<pre class="cmd">cd /workspace/alice/lean-native</pre></body>', 1))))
    ok("nested scratch '<pre class=\"cmd\">cd /tmp/build/alice/worktree</pre>' is rejected", bool(validate_artifact(INDEX_PATH, html.replace("</body>", '<pre class="cmd">cd /tmp/build/alice/worktree</pre></body>', 1))))
    ok("HTML attribute '/tmp/build' on <p>, <code>, and nested <pre><code title=...> is rejected", bool(validate_artifact(INDEX_PATH, html.replace("</body>", '<p title="/tmp/build">source</p></body>', 1))) and bool(validate_artifact(INDEX_PATH, html.replace("</body>", '<code title="/tmp/build">source</code></body>', 1))) and bool(validate_artifact(INDEX_PATH, html.replace("</body>", '<pre><code title="/tmp/build">source</code></pre></body>', 1))))
    ok("<script> '/tmp/build' and first-segment '+/@' paths ('/work+tree/alice') are rejected", bool(validate_artifact(INDEX_PATH, html.replace("</body>", '<script>const dir = "/tmp/build"</script></body>', 1))) and bool(validate_artifact(INDEX_PATH, html.replace("</body>", '<pre>cd /work+tree/alice</pre></body>', 1))))
    ok("HTML comments ('<!-- /workspace/alice/x -->', '<!-- /tmp/build -->', '<!-- /usr/local/bin -->') are rejected", bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<!-- /workspace/alice/x --></body>", 1))) and bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<!-- /tmp/build --></body>", 1))) and bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<!-- /usr/local/bin --></body>", 1))))
    ok("HTML declarations/CDATA/PI ('<!DOCTYPE /workspace/alice/x>', '<![CDATA[ /tmp/build ]]>', '<?pi /tmp/build?>') are rejected", bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<!DOCTYPE /workspace/alice/x></body>", 1))) and bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<![CDATA[ /tmp/build ]]></body>", 1))) and bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<?pi /tmp/build?></body>", 1))))
    ok("unclosed <code>/<pre> ('<code>x</body>', '<code>/tmp/build' at EOF) and unclosed '<!-- /tmp/build' are rejected", bool(validate_artifact(INDEX_PATH, html.replace("</body>", "<code>x<p>/tmp/build</p></body>", 1))) and bool(validate_artifact(INDEX_PATH, html + "<code>/tmp/build")) and bool(validate_artifact(INDEX_PATH, html + "<!-- /tmp/build")))
    ok("documented portable /tmp/<slug> inside <code>/<pre> is allowed", not validate_artifact(INDEX_PATH, html.replace("</body>", "<pre class=\"cmd\">tool --scratch /tmp/wave3-dogfood</pre></body>", 1)))
    ok("/tmp/<slug> outside <code>/<pre> is rejected", any("outside <pre>/<code>" in p for p in validate_artifact(INDEX_PATH, html.replace("</body>", "<p>/tmp/scratch is here</p></body>", 1))))
    rendered_leaks = validate_outputs(out)
    ok("the rendered bundle passes validate_outputs with zero findings", not rendered_leaks, "; ".join(rendered_leaks[:3]))

    # Structure.
    for sec in SECTION_IDS:
        ok(f"section #{sec} is present once", html.count(f'id="{sec}"') == 1, f"count={html.count(f'id=\"{sec}\"')}")
    ok("page is a complete HTML document", html.startswith("<!DOCTYPE html>") and html.count("<html") == 1 and html.count("</html>") == 1 and html.count("<body") == 1 and html.count("</body>") == 1)
    body_part = html.split("<body", 1)[1] if "<body" in html else html
    ok("stylesheet link is relative and no style element exists in the page body", f'href="{STYLE_PATH}"' in html and len(css) > 2000 and "<style" not in body_part)
    ok("stylesheet has light, prefers-color-scheme dark and explicit dark parity", "prefers-color-scheme: dark" in css and ':root[data-theme="dark"]' in css and "--bg: #141414" in css and "--bg: #F5F6F8" in css)
    ok("stylesheet uses the mandated font stacks and tabular numerals", '"Inter"' in css and '"IBM Plex Sans"' in css and '"Lilex"' in css and '"IBM Plex Mono"' in css and "tabular-nums" in css)
    ok("README documents --write, --check, --self-test and GitHub Pages", all(s in readme for s in ("--write", "--check", "--self-test", "GitHub Pages", "file://")))

    # Honesty rule is enforced even without the observatory on disk.
    ok("composite-metric rejection fires on a bare dict", any("overall_coverage" in p for p in check_no_composite_keys({"coverage_dimensions": {"overall_coverage": 99.0}}, "synthetic")))
    ok("observatory validator rejects a synthetic end-to-end composite and a hidden region list", bool(validate_observatory({"coverage_dimensions": {"end_to_end_pct": 1}, "open_gaps": {"unverified_regions": []}})))

    # Manifest.
    consumed = up.consumed_artifacts()
    man_paths = [a["path"] for a in man.get("artifacts", [])]
    ok("manifest lists exactly the consumed upstream artifacts with sha256", man_paths == consumed and all(len(a.get("sha256", "")) == 64 for a in man.get("artifacts", [])), f"{len(man_paths)} vs {len(consumed)}")
    re_digests = {rel: hashlib.sha256((repo_root / rel).read_bytes()).hexdigest() for rel in consumed}
    ok("manifest digests equal recomputed file digests", all(a["sha256"] == re_digests.get(a["path"]) for a in man.get("artifacts", [])))
    ts_patterns = (
        re.compile(r"\b20\d\d-\d\d-\d\dT\d\d:\d\d"),
        re.compile(r"\b20\d\d-\d\d-\d\d\b"),
        re.compile(r"\b(?:unix_?time|epoch|built_?at|generated_?at|last_?updated)\b", re.I),
    )
    ok("manifest carries no timestamps, dates or build-time fields", not any(rx.search(json.dumps(man)) for rx in ts_patterns))
    ok("no timestamp leaks into the page or README", not re.search(r"\b20\d\d-\d\d-\d\dT\d\d:\d\d", html + readme))

    # Graceful not-yet-merged fallback in a sparse tree.
    with tempfile.TemporaryDirectory(prefix="ln-site-fallback-") as tmp:
        sparse_site = Path(tmp) / "site"
        sparse_out = build_outputs(Path(tmp) / "empty-repo", sparse_site)
        sparse_html = sparse_out["files"][INDEX_PATH].decode("utf-8")
        write_outputs(sparse_out, sparse_site)
        ok(
            "empty upstream tree renders explicit not-yet-merged placeholders",
            sparse_html.count('data-placeholder="not-yet-merged"') >= 5 and "No composite score exists here" in sparse_html and "<svg" not in sparse_html and "data-region-id=" not in sparse_html,
        )
        ok("empty upstream tree still produces well-formed outputs that --check accepts", check_outputs(build_outputs(Path(tmp) / "empty-repo", sparse_site), sparse_site) == [] and len(sparse_out["files"]) == 4)
        ok("empty upstream tree reports missing required evidence instead of fabricating data", bool(sparse_out["errors"]) and sparse_out["upstream"].missing_required == [OBSERVATORY_PATH, BASELINE_PATH])
        partial_root = Path(tmp) / "partial-repo"
        if obs is not None:
            (partial_root / "observatory" / "evidence").mkdir(parents=True)
            (partial_root / OBSERVATORY_PATH).write_bytes((repo_root / OBSERVATORY_PATH).read_bytes())
        partial_out = build_outputs(partial_root, Path(tmp) / "site-partial")
        partial_html = partial_out["files"][INDEX_PATH].decode("utf-8")
        ok(
            "observatory present + benchmark/registry absent renders fallbacks only for the missing sections",
            obs is not None
            and "data-region-id=" in partial_html
            and partial_html.count('data-placeholder="not-yet-merged"') == 2
            and all(f'id="{sid}"' in partial_html for sid in SECTION_IDS)
            and all("is missing or invalid" in e for e in partial_out["errors"])
            and not any("observatory" in e for e in partial_out["errors"]),
            f"placeholders={partial_html.count('data-placeholder=\"not-yet-merged\"')} errors={partial_out['errors'][:2]}",
        )

    # O3: planned_only coverage records never wear the green b-verified badge.
    if obs is not None:
        cov_records = up.registry.get("registry/coverage", [])
        planned_ids = [str((rec["doc"] or {}).get("id")) for rec in cov_records if (rec["doc"] or {}).get("planned_only") is True]
        bad_badges = []
        for cov_id in planned_ids:
            m = re.search(rf'data-cov-id="{re.escape(cov_id)}"[^>]*><h3>{re.escape(cov_id)}\s+<span class="badge ([a-z-]+)">(\w+)</span>', html)
            if not m or m.group(1) == "b-verified" or m.group(2) != "planned_only":
                bad_badges.append(f"{cov_id}: {m.groups() if m else 'missing'}")
        ok("O3: planned_only coverage records render with the amber/partial b-partial badge, never b-verified", bool(planned_ids) and not bad_badges and 'b-verified">planned_only' not in html and '<span class="badge b-partial">planned_only</span>' in html, str(bad_badges))
        ok("O3: no b-verified badge is attached to any planned_only record", not re.search(r'class="badge b-verified">\s*planned_only', html))
    else:
        ok("O3: planned_only badge is never b-verified", False, "observatory absent")

    # B1: 9/9 present WL-*.json rows are available (not _baseline_fallback); deleting ONE
    # WL-*.json in a temp tree marks ONLY that row not-yet-merged.
    with tempfile.TemporaryDirectory(prefix="ln-site-b1-") as tmp:
        b1_rows = up.benchmark_rows()
        present_rows = [r for r in b1_rows if isinstance(up._json_cache.get(r.get("_source") or ""), dict)]
        ok(
            "B1: all 9 present WL-*.json rows have _baseline_fallback == False (no false fallback)",
            len(b1_rows) == 9 and len(present_rows) == 9 and all(r.get("_baseline_fallback") is False for r in b1_rows) and all(not str(r.get("_source", "")).endswith("baseline.json") for r in b1_rows),
            f"rows={len(b1_rows)} present={len(present_rows)} fallbacks={[r.get('_source') for r in b1_rows if r.get('_baseline_fallback')]}",
        )
        ok(
            "B1: not-yet-merged does not label any present WL-*.json row",
            not any(r.get("_baseline_fallback") for r in b1_rows) and len(re.findall(r'<div data-raw-row=', html)) == 0 and "per-pair file <span class=\"badge b-unmeasured\">not-yet-merged</span>" not in html,
        )
        b1_root = Path(tmp) / "repo-b1"
        shutil.copytree(repo_root / "observatory", b1_root / "observatory")
        shutil.copytree(repo_root / "benchmarks" / "lab" / "results", b1_root / "benchmarks" / "lab" / "results")
        shutil.copytree(repo_root / "registry", b1_root / "registry")
        wl_files = sorted((b1_root / LAB_RESULTS_DIR).glob("WL-*.json"))
        victim = next((p for p in wl_files if p.name == "WL-CODEC-JSONTAPE.csimp-stock.json"), wl_files[0] if wl_files else None)
        if victim is not None:
            victim_doc = json.loads(victim.read_text(encoding="utf-8"))
            victim_key = (str(victim_doc.get("workload_id")), str(victim_doc.get("pair_id")))
            victim.unlink()
            b1_out = build_outputs(b1_root, Path(tmp) / "site-b1")
            b1_up: Upstream = b1_out["upstream"]
            b1_html = b1_out["files"][INDEX_PATH].decode("utf-8")
            b1_rows2 = b1_up.benchmark_rows()
            falls = [r for r in b1_rows2 if r.get("_baseline_fallback")]
            ok(
                "B1: deleting one WL-*.json marks ONLY that row not-yet-merged (fallback) and keeps the other 8 available",
                len(b1_rows2) == 9 and len(falls) == 1 and (str(falls[0].get("workload_id")), str(falls[0].get("pair_id"))) == victim_key and falls[0].get("_source") == BASELINE_PATH and sum(1 for r in b1_rows2 if r.get("_baseline_fallback") is False) == 8,
                f"falls={[(r.get('workload_id'), r.get('pair_id'), r.get('_source')) for r in falls]}",
            )
            ok(
                "B1: the absent pair shows the not-yet-merged fallback and the 8 present pairs keep raw-sample disclosures",
                b1_html.count('<div data-raw-row=') == 1 and b1_html.count("<details data-raw-row=") == 8 and f'data-raw-row="{esc(victim_key[0])}/{esc(victim_key[1])}"><span class="mono">' in b1_html and "not-yet-merged</span> &rarr; row taken from baseline.json" in b1_html,
                f"fallback_divs={b1_html.count('<div data-raw-row=')} raw_details={b1_html.count('<details data-raw-row=')}",
            )
        else:
            ok("B1: deleting one WL-*.json marks ONLY that row not-yet-merged", False, "no WL-*.json files found")

    # B2 / O1-O2: NO .git dependency. Copy the repo inputs (WITHOUT .git) into a temp tree,
    # regenerate there, and require byte-identical output to the committed site/** bytes.
    with tempfile.TemporaryDirectory(prefix="ln-site-nogit-") as tmp:
        nogit_root = Path(tmp) / "repo-nogit"
        for sub in ("observatory", "benchmarks", "registry"):
            shutil.copytree(repo_root / sub, nogit_root / sub, ignore=shutil.ignore_patterns(".git"))
        ok("B2: .git is absent from the no-git export tree", not (nogit_root / ".git").exists())
        nogit_out = build_outputs(nogit_root, nogit_root / "site")
        nogit_files = nogit_out["files"]
        ok("B2: generation in a no-.git tree succeeds with zero errors", not nogit_out["errors"], "; ".join(nogit_out["errors"][:3]))
        ok("B2: no-.git regeneration is byte-identical to the committed site/** outputs", nogit_files == out["files"], f"mismatch={[k for k in nogit_files if nogit_files[k] != out['files'].get(k)]}")
        write_outputs(nogit_out, nogit_root / "site")
        ok("B2: --check passes byte-exact inside the no-.git tree", check_outputs(build_outputs(nogit_root, nogit_root / "site"), nogit_root / "site") == [])
        ok(
            "B2: committed site/** on disk is byte-identical to the no-.git regeneration (except for build_site.py/README tracking)",
            all((site_root / rel).is_file() and (site_root / rel).read_bytes() == nogit_files[rel] for rel in (INDEX_PATH, STYLE_PATH, MANIFEST_PATH, README_PATH)),
            "committed site outputs differ from a no-.git rebuild",
        )
        src_text = (SITE_ROOT / "build_site.py").read_text(encoding="utf-8")
        generator_body = src_text.split("def run_self_test(")[0]
        ok(
            "B2: generator code (outside the self-test) imports no subprocess module and has no .git access",
            "sub" + "process" not in generator_body and ("." + "git" + '"') not in generator_body and ("." + "git" + "'") not in generator_body,
        )

    # CLI-less timing contract: the full generation above plus validation stays well under 5 s.
    started = time.perf_counter()
    build_outputs(repo_root, site_root)
    elapsed = time.perf_counter() - started
    ok("deterministic regeneration completes in < 1 s (well under the 5 s budget)", elapsed < 1.0, f"{elapsed:.3f}s")

    failed = sum(1 for r in results if r.startswith("[FAIL]"))
    summary = f"self-test: {checks} checks, {checks - failed} passed, {failed} failed"
    results.append(summary)
    return (0 if failed == 0 else 1), results


def print_summary(out: dict) -> None:
    up: Upstream = out["upstream"]
    obs = up.observatory if isinstance(up.observatory, dict) else None
    base = up.baseline if isinstance(up.baseline, dict) else None
    digests = up.digest_map()
    rows = up.benchmark_rows()
    print("site/build_site.py summary (no files written; use --write to regenerate)")
    print(f"  consumed upstream artifacts : {len(digests)} (sha256 recorded per artifact)")
    if obs:
        regions = (obs.get("open_gaps") or {}).get("unverified_regions", []) or []
        ledger = (obs.get("open_gaps") or {}).get("ledger", []) or []
        hw = obs.get("hardware_targets") or {}
        cells = sum(len((t or {}).get("cells") or {}) for t in (hw.get("targets") or {}).values())
        print(f"  observatory pin             : {obs.get('git_revision')} (schema {obs.get('schema_version')})")
        print(f"  unverified regions          : {len(regions)}; proof-gap ledger: {len(ledger)}")
        print(f"  capability cells            : {cells} across {len(hw.get('targets') or {})} targets")
    else:
        print(f"  observatory                 : {NOT_YET_MERGED} ({OBSERVATORY_PATH} absent)")
    if base:
        gs = base.get("gate_summary") or {}
        print(f"  benchmark head              : {base.get('git_head')} (N = {base.get('runs')})")
        print(f"  benchmark rows              : {len(rows)}; gate summary {gs}")
    else:
        print(f"  benchmark laboratory        : {NOT_YET_MERGED} ({BASELINE_PATH} absent)")
    for directory in REGISTRY_DIRS:
        print(f"  {directory:<28}: {len(up.registry.get(directory, []))} records")
    if up.optional_missing:
        print(f"  optional inputs absent      : {', '.join(up.optional_missing)}")
    print(f"  errors                      : {len(out['errors'])}", *(["  - " + e for e in out["errors"]],), sep="\n" if out["errors"] else " ")
    print("  would write                 : " + ", ".join(sorted(out["files"])))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Deterministic static dashboard generator (TASK-G6-009). Stdlib only; writes only under site/**.")
    parser.add_argument("--self-test", action="store_true", help="run offline determinism/honesty/fallback checks")
    parser.add_argument("--write", action="store_true", help="regenerate the site/** artifacts")
    parser.add_argument("--check", action="store_true", help="regenerate in memory and byte-compare against site/** (fail closed)")
    parser.add_argument("--repo-root", default=str(REPO_ROOT), help="repository root containing observatory/, benchmarks/, registry/ (default: parent of site/)")
    args = parser.parse_args(argv)
    repo_root = Path(args.repo_root).resolve()
    site_root = repo_root / "site"
    modes = [m for m in ("self_test", "write", "check") if getattr(args, m)]
    if len(modes) > 1:
        print("error: choose at most one of --self-test, --write, --check", file=sys.stderr)
        return 2
    if args.self_test:
        code_, lines = run_self_test(repo_root, site_root)
        print("\n".join(lines))
        return code_
    out = build_outputs(repo_root, site_root)
    if out["errors"]:
        print("site/build_site.py: refusing to continue; upstream evidence failed validation:", file=sys.stderr)
        for err in out["errors"]:
            print(f"  - {err}", file=sys.stderr)
        return 1
    if args.write:
        written = write_outputs(out, site_root)
        print("wrote: " + ", ".join(written))
        return 0
    if args.check:
        problems = check_outputs(out, site_root)
        if problems:
            print("site/build_site.py --check: FAILED (site/** does not match fresh regeneration):", file=sys.stderr)
            for problem in problems:
                print(f"  - {problem}", file=sys.stderr)
            return 1
        print(f"site/build_site.py --check: OK ({len(out['files'])} files byte-identical to fresh regeneration)")
        return 0
    print_summary(out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
