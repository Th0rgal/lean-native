#!/usr/bin/env python3
"""Zero-dependency validator for the Shared Interfaces & Optimization Research Registry.

Usage:
  python3 registry/validate_registry.py                 validate registry/** (schemas + records + index)
  python3 registry/validate_registry.py --write-index   regenerate registry/INDEX.md after validation
  python3 registry/validate_registry.py --check-index   validate and require registry/INDEX.md to match
  python3 registry/validate_registry.py --allow-shallow skip historical git object verification in shallow clones
  python3 registry/validate_registry.py --self-test     run built-in valid/invalid examples and mutations

The checker interprets a constrained JSON-Schema subset (type, const, enum, pattern,
minLength, minimum, maximum, exclusiveMinimum, minItems, required, properties,
additionalProperties, items) plus registry-specific semantic rules.
"""

from __future__ import annotations

import fnmatch
import json
import re
import subprocess
import sys
from pathlib import Path

REGISTRY = Path(__file__).resolve().parent
REPO_ROOT = REGISTRY.parent
SCHEMA_DIR = REGISTRY / "schemas"
ACTIVE_RESERVED_GLOBS = (
    # Wave Next-2: AMDGPU + .hsaco ELF64 TV (LLVMAst/** released after LN-G8-02 #286 merged at 8cf845a4)
    "LeanNative/AMDGPU/**",
    "scripts/check_amdgpu_isa_sync.py",
    # Wave Next-3: Perceus .mono <-> .impure TV & 8-Byte <lean/lean.h> Shims
    "LeanNative/Semantics/MonoEval.lean",
    "LeanNative/Semantics/PerceusCert.lean",
    "LeanNative/Proofs/Lowering/Obj*.lean",
    "LeanNative/Proofs/Lowering/PerceusCertProofs.lean",
    "LeanNative/Proofs/Continuity/ObjInterproc.lean",
    "LeanNative/Proofs/Continuity/RuntimeShimLLVMProofs.lean",
    # Wave Next-4: Closures (pap/lean_apply), lean4lean & Multi-ISA CFG TV
    "LeanNative/Semantics/Wave4ClosureSpecs.lean",
    "LeanNative/Semantics/MultiIsaReloc.lean",
    "LeanNative/Proofs/Continuity/ClosureApplyProofs.lean",
    "LeanNative/Proofs/Continuity/MultiIsaCFGTV.lean",
    "verification/lean4lean-bridge/**",
    # Wave Next-5: Binary SPIR-V, Tensor Tiles & @[gpu_kernel] DSL
    "LeanNative/SPIRV/**",
    "LeanNative/GPU/**",
    "verification/spirv-grammar/**",
    "scripts/check_spirv_grammar_sync.py",
    # M1 Foundation: Observatory & Benchmark Lab
    "observatory/**",
    "benchmarks/lab/**",
)
UNSUPPORTED_GLOB_CHARS = set("?[]{}\\")
COLLECTIONS = {
    "optimizations": "optimization.schema.json",
    "workloads": "workload.schema.json",
    "tasks": "research_task.schema.json",
    "candidates": "candidate_record.schema.json",
    "benchmark_results": "benchmark_result.schema.json",
    "coverage": "verification_coverage.schema.json",
}
INDEX_PATH = REGISTRY / "INDEX.md"

SCHEMA_IDS = {
    "optimization.schema.json": "lean-native.optimization.v1",
    "workload.schema.json": "lean-native.workload.v1",
    "benchmark_result.schema.json": "lean-native.benchmark_result.v1",
    "verification_coverage.schema.json": "lean-native.verification_coverage.v1",
    "research_task.schema.json": "lean-native.research_task.v1",
    "candidate_record.schema.json": "lean-native.candidate_record.v1",
}

ALLOWED_TYPES = {"object", "array", "string", "integer", "number", "boolean", "null"}
ALLOWED_KEYWORDS = {
    "$schema", "$id", "title", "description", "type", "const", "enum", "pattern",
    "minLength", "minimum", "maximum", "exclusiveMinimum", "minItems", "required",
    "properties", "additionalProperties", "items",
}


class RegistryError(Exception):
    pass


def _is_type(value, name: str) -> bool:
    if name == "object":
        return isinstance(value, dict)
    if name == "array":
        return isinstance(value, list)
    if name == "string":
        return isinstance(value, str)
    if name == "boolean":
        return isinstance(value, bool)
    if name == "null":
        return value is None
    if name == "integer":
        return isinstance(value, int) and not isinstance(value, bool)
    if name == "number":
        return isinstance(value, (int, float)) and not isinstance(value, bool)
    raise RegistryError(f"unknown schema type {name!r}")


def validate_schema_node(schema, value, path: str = "$") -> list[str]:
    errors: list[str] = []
    t = schema.get("type")
    if t is not None:
        names = t if isinstance(t, list) else [t]
        if not any(_is_type(value, n) for n in names):
            return [f"{path}: expected type {t}, got {type(value).__name__}"]
    if "const" in schema and value != schema["const"]:
        errors.append(f"{path}: expected const {schema['const']!r}, got {value!r}")
    if "enum" in schema and value not in schema["enum"]:
        errors.append(f"{path}: value {value!r} not in enum {schema['enum']}")
    if isinstance(value, str):
        if "minLength" in schema and len(value) < schema["minLength"]:
            errors.append(f"{path}: shorter than minLength {schema['minLength']}")
        if "pattern" in schema and re.search(schema["pattern"], value) is None:
            errors.append(f"{path}: {value!r} does not match pattern {schema['pattern']!r}")
    if _is_type(value, "number"):
        if "minimum" in schema and value < schema["minimum"]:
            errors.append(f"{path}: {value} < minimum {schema['minimum']}")
        if "maximum" in schema and value > schema["maximum"]:
            errors.append(f"{path}: {value} > maximum {schema['maximum']}")
        if "exclusiveMinimum" in schema and value <= schema["exclusiveMinimum"]:
            errors.append(f"{path}: {value} <= exclusiveMinimum {schema['exclusiveMinimum']}")
    if isinstance(value, dict):
        required = schema.get("required", [])
        for key in required:
            if key not in value:
                errors.append(f"{path}: missing required field {key!r}")
        props = schema.get("properties", {})
        additional = schema.get("additionalProperties", True)
        for key, sub in value.items():
            if key in props:
                errors.extend(validate_schema_node(props[key], sub, f"{path}.{key}"))
            elif additional is False:
                errors.append(f"{path}: unexpected field {key!r}")
            elif isinstance(additional, dict):
                errors.extend(validate_schema_node(additional, sub, f"{path}.{key}"))
    if isinstance(value, list):
        if "minItems" in schema and len(value) < schema["minItems"]:
            errors.append(f"{path}: fewer than minItems {schema['minItems']}")
        if "items" in schema:
            for i, item in enumerate(value):
                errors.extend(validate_schema_node(schema["items"], item, f"{path}[{i}]"))
    return errors


def check_schema_definition(schema, name: str) -> list[str]:
    errors: list[str] = []

    def walk(node, p: str):
        if isinstance(node, dict):
            if not p.endswith(".properties"):
                node_type = node.get("type")
                tnames = (node_type if isinstance(node_type, list) else [node_type]) if node_type is not None else []
                obj_keys = [k for k in ("properties", "required", "additionalProperties") if k in node]
                if obj_keys and "object" not in tnames:
                    errors.append(
                        f"{p}: object keywords {obj_keys} require explicit 'object' schema type (got {node_type!r})"
                    )
                arr_keys = [k for k in ("items", "minItems") if k in node]
                if arr_keys and "array" not in tnames:
                    errors.append(
                        f"{p}: array keywords {arr_keys} require explicit 'array' schema type (got {node_type!r})"
                    )
                str_keys = [k for k in ("minLength", "pattern") if k in node]
                if str_keys and "string" not in tnames:
                    errors.append(
                        f"{p}: string keywords {str_keys} require explicit 'string' schema type (got {node_type!r})"
                    )
                num_keys = [k for k in ("minimum", "maximum", "exclusiveMinimum") if k in node]
                if num_keys and not any(t in tnames for t in ("integer", "number")):
                    errors.append(
                        f"{p}: numeric keywords {num_keys} require explicit 'integer' or 'number' schema type (got {node_type!r})"
                    )
            for key, sub in node.items():
                if p.endswith(".properties"):
                    if not isinstance(sub, dict):
                        errors.append(f"{p}: property {key!r} must be a schema object")
                    walk(sub, f"{p}[{key}]")
                    continue
                if key not in ALLOWED_KEYWORDS:
                    errors.append(f"{p}: unsupported schema keyword {key!r}")
                    continue
                if key == "type":
                    names = sub if isinstance(sub, list) else [sub]
                    for n in names:
                        if n not in ALLOWED_TYPES:
                            errors.append(f"{p}: unknown type {n!r}")
                    continue
                if key == "pattern":
                    if not isinstance(sub, str):
                        errors.append(f"{p}: pattern must be a string")
                        continue
                    try:
                        re.compile(sub)
                    except re.error as exc:
                        errors.append(f"{p}: bad pattern: {exc}")
                    continue
                if key == "enum" and not isinstance(sub, list):
                    errors.append(f"{p}: enum must be a list")
                if key == "required" and (not isinstance(sub, list) or not all(isinstance(x, str) for x in sub)):
                    errors.append(f"{p}: required must be a list of strings")
                if key == "additionalProperties" and not isinstance(sub, (bool, dict)):
                    errors.append(f"{p}: additionalProperties must be bool or schema")
                walk(sub, f"{p}.{key}")
        elif isinstance(node, list):
            for i, item in enumerate(node):
                walk(item, f"{p}[{i}]")

    walk(schema, "$")
    if schema.get("$id") != SCHEMA_IDS.get(name):
        errors.append(f"{name}: $id must be {SCHEMA_IDS.get(name)!r}")
    return errors


def load_schema(name: str):
    path = SCHEMA_DIR / name
    if not path.exists():
        raise RegistryError(f"missing schema {name}")
    with path.open(encoding="utf-8") as fh:
        schema = json.load(fh)
    errors = check_schema_definition(schema, name)
    if errors:
        raise RegistryError(f"schema {name} invalid: {errors[0]}")
    return schema


def _segment_overlaps(x: str, y: str) -> bool:
    if x == y or x == "*" or y == "*":
        return True
    if "*" not in x and "*" not in y:
        return False
    if "*" not in x:
        return fnmatch.fnmatchcase(x, y)
    if "*" not in y:
        return fnmatch.fnmatchcase(y, x)
    xp, xs = x.split("*", 1)[0], x.rsplit("*", 1)[-1]
    yp, ys = y.split("*", 1)[0], y.rsplit("*", 1)[-1]
    return (xp.startswith(yp) or yp.startswith(xp)) and (xs.endswith(ys) or ys.endswith(xs))


def _norm_glob_parts(g: str) -> list[str]:
    g = g.strip("/")
    if not g:
        return ["**"]
    parts = [p for p in g.split("/") if p and p != "."]
    # A bare directory name (no '.' or '*' in final segment) denotes that subtree when compared with subpaths.
    if parts and parts[-1] != "**" and "." not in parts[-1] and "*" not in parts[-1]:
        return parts + ["**"]
    return parts


def path_glob_overlaps(a: str, b: str) -> bool:
    """True when two repo-root globs can match a common path (handles arbitrary `**` and `*`)."""
    if a in ("**", "*", "/", ".") or b in ("**", "*", "/", "."):
        return True
    if a == b:
        return True
    ap = _norm_glob_parts(a)
    bp = _norm_glob_parts(b)
    memo: dict[tuple[int, int], bool] = {}

    def match(i: int, j: int) -> bool:
        key = (i, j)
        if key in memo:
            return memo[key]
        if i == len(ap) and j == len(bp):
            res = True
        elif i < len(ap) and ap[i] == "**":
            res = match(i + 1, j) or (j < len(bp) and match(i, j + 1))
        elif j < len(bp) and bp[j] == "**":
            res = match(i, j + 1) or (i < len(ap) and match(i + 1, j))
        elif i < len(ap) and j < len(bp):
            res = _segment_overlaps(ap[i], bp[j]) and match(i + 1, j + 1)
        else:
            res = False
        memo[key] = res
        return res

    return match(0, 0)


def _validate_glob_syntax(g: str, label: str, field: str) -> list[str]:
    bad = sorted(ch for ch in UNSUPPORTED_GLOB_CHARS if ch in g)
    if bad:
        return [f"{label}: {field} {g!r} uses unsupported glob metacharacter(s) {bad}; expand braces and use only '*' / '**'"]
    return []


def check_owner_paths(rec, label: str, allowed_key: str = "owner_paths", prohibited_key: str = "prohibited") -> list[str]:
    errors: list[str] = []
    if allowed_key == "owner_paths":
        op = rec.get("owner_paths", {})
        allowed = op.get("allowed", [])
        prohibited = op.get("prohibited", [])
    else:
        allowed = rec.get(allowed_key, [])
        prohibited = rec.get(prohibited_key, [])
    if not allowed or not prohibited:
        return [f"{label}: owner_paths.allowed and owner_paths.prohibited must be non-empty"]
    for a in allowed:
        errors.extend(_validate_glob_syntax(a, label, allowed_key))
    for p in prohibited:
        errors.extend(_validate_glob_syntax(p, label, prohibited_key))
    for a in allowed:
        for p in prohibited:
            pa = a.rstrip("/")
            pp = p.rstrip("/")
            if path_glob_overlaps(pa, pp):
                errors.append(f"{label}: allowed path {a!r} overlaps prohibited path {p!r}")
    for p in prohibited:
        if p in ("*", "**", "/", "."):
            errors.append(f"{label}: prohibited paths must be scoped, got {p!r}")
    return errors


def check_task_paths(rec, label: str) -> list[str]:
    return check_owner_paths(rec, label, "allowed_paths", "prohibited_paths")


def priority_score(pm: dict) -> float:
    score = (
        pm["measured_potential_1_5"]
        + pm["workload_frequency_1_5"]
        + pm["verification_tractability_1_5"]
        + pm["implementation_simplicity_1_5"]
        + pm["maintenance_low_burden_1_5"]
    ) / 5.0
    return pm["confidence_0_1"] * score


def validate_task(rec, label: str) -> list[str]:
    errors = check_task_paths(rec, label)
    pm = rec.get("priority_model", {})
    required = [
        "measured_potential_1_5", "workload_frequency_1_5",
        "verification_tractability_1_5", "implementation_simplicity_1_5",
        "maintenance_low_burden_1_5", "confidence_0_1", "priority_score",
    ]
    if any(k not in pm for k in required):
        return errors + [f"{label}: priority_model missing required fields"]
    expected = priority_score(pm)
    if abs(float(pm["priority_score"]) - expected) > 1e-9:
        errors.append(
            f"{label}: priority_score {pm['priority_score']} != expected {expected:.6g} "
            "(confidence * mean(5 criteria))"
        )
    if pm["confidence_0_1"] == 0:
        errors.append(f"{label}: confidence_0_1 must be > 0 (explicit evidence required)")
    return errors


def validate_candidate(rec, label: str, benchmarks: dict) -> list[str]:
    errors = check_owner_paths(rec, label)
    measured = rec.get("measured_results", {})
    hypo = rec.get("hypothesis_expected_impact", {})
    if set(measured) & set(hypo):
        errors.append(f"{label}: measured_results and hypothesis_expected_impact share keys")
    b_ids = measured.get("benchmark_results", [])
    is_measured = bool(measured.get("measured", False))
    if is_measured and hypo.get("confidence_0_1", 0) == 0:
        errors.append(f"{label}: confidence_0_1 == 0 candidate must not carry measured=true results")
    if is_measured and not b_ids:
        errors.append(f"{label}: measured_results.measured is true but benchmark_results is empty")
    if not is_measured and b_ids:
        errors.append(f"{label}: measured_results.measured is false but benchmark_results is non-empty")
    for bid in b_ids:
        br = benchmarks.get(bid)
        if br is None:
            errors.append(f"{label}: unknown benchmark_result {bid!r}")
            continue
        if br.get("candidate") != rec.get("id"):
            errors.append(
                f"{label}: benchmark_result {bid!r} belongs to candidate {br.get('candidate')!r}, not {rec.get('id')!r}"
            )
        if br.get("workload") != rec.get("workload"):
            errors.append(
                f"{label}: benchmark_result {bid!r} measures workload {br.get('workload')!r}, not {rec.get('workload')!r}"
            )
        passed = br.get("gate", {}).get("passed", False)
        if rec.get("status") == "promoted" and not passed:
            errors.append(f"{label}: promoted candidate references failing benchmark {bid}")
    decisions = rec.get("decisions", [])
    if rec.get("status") == "promoted":
        if not is_measured or not b_ids:
            errors.append(f"{label}: promoted candidate needs at least one benchmark_result")
        if not any(d.get("decision") == "promote" for d in decisions):
            errors.append(f"{label}: promoted candidate needs a promote decision")
    if rec.get("status") == "rejected_retained":
        if is_measured:
            if not any(d.get("decision") in ("reject", "retain") for d in decisions):
                errors.append(f"{label}: measured rejected_retained candidate needs a reject or retain decision")
        else:
            if not decisions or not all(d.get("decision") == "retain" for d in decisions):
                errors.append(
                    f"{label}: unmeasured rejected_retained candidate must use administrative decision 'retain' (not 'reject')"
                )
    return errors


def validate_benchmark(rec, label: str) -> list[str]:
    errors = check_owner_paths(rec, label)
    p = rec.get("protocol", {})
    m = rec.get("metrics", {})
    c = rec.get("correctness", {})
    g = rec.get("gate", {})
    runs = p.get("runs", 0)
    aa_pairs = p.get("aa_pairs", 0)
    ab_pairs = p.get("ab_pairs", 0)
    if runs < 11 or aa_pairs < 11 or ab_pairs < 11:
        errors.append(f"{label}: protocol runs/aa_pairs/ab_pairs must all be >= 11")
    if c.get("error_count", 0) != 0:
        errors.append(f"{label}: error_count must be 0")
    if not c.get("work_units_matched", False) or not c.get("digests_matched", False):
        errors.append(f"{label}: work_units_matched and digests_matched must both be true")
    r1, r2 = m.get("aa_ref1_median_ns"), m.get("aa_ref2_median_ns")
    ab_ref, ab_opt = m.get("ab_ref_median_ns"), m.get("ab_opt_median_ns")
    if isinstance(r1, int) and isinstance(r2, int) and r1 > 0 and r2 > 0:
        expected_spread = abs(r1 - r2) * 1000 // max(1, min(r1, r2))
        if expected_spread != m.get("aa_spread_permille"):
            errors.append(
                f"{label}: aa_spread_permille {m.get('aa_spread_permille')} != recomputed {expected_spread}"
            )
    else:
        expected_spread = m.get("aa_spread_permille", 0)
    if isinstance(ab_ref, int) and isinstance(ab_opt, int) and ab_ref > 0 and ab_opt > 0:
        expected_gain = ((ab_ref - ab_opt) * 1000 // max(1, ab_ref)) if ab_opt < ab_ref else 0
        if expected_gain != m.get("ab_gain_permille"):
            errors.append(
                f"{label}: ab_gain_permille {m.get('ab_gain_permille')} != recomputed {expected_gain}"
            )
        expected_speedup = (ab_ref * 1000) // max(1, ab_opt)
        if "speedup_x1000" in m and expected_speedup != m.get("speedup_x1000"):
            errors.append(
                f"{label}: speedup_x1000 {m.get('speedup_x1000')} != recomputed {expected_speedup}"
            )
    else:
        expected_gain = m.get("ab_gain_permille", 0)

    exp_runs_11 = (runs >= 11 and aa_pairs >= 11 and ab_pairs >= 11)
    exp_err_0 = (c.get("error_count") == 0)
    exp_match = (c.get("work_units_matched") is True and c.get("digests_matched") is True)
    exp_gain_pos = (expected_gain > 0)
    exp_gain_2x = (expected_gain >= 2 * expected_spread)
    for gkey, exp in (
        ("runs_at_least_11", exp_runs_11),
        ("error_count_zero", exp_err_0),
        ("work_units_digest_matched", exp_match),
        ("ab_gain_positive", exp_gain_pos),
        ("ab_gain_at_least_double_aa_spread", exp_gain_2x),
    ):
        if bool(g.get(gkey, False)) != bool(exp):
            errors.append(f"{label}: gate.{gkey} {g.get(gkey)} != recomputed {exp}")
    computed_passed = exp_runs_11 and exp_err_0 and exp_match and exp_gain_pos and exp_gain_2x
    if bool(g.get("passed", False)) != bool(computed_passed):
        errors.append(f"{label}: gate.passed {g.get('passed')} inconsistent with sub-gates {computed_passed}")
    return errors


def validate_coverage(rec, label: str) -> list[str]:
    errors: list[str] = []
    for i, t in enumerate(rec.get("hardware_targets", [])):
        required = [
            "target", "arch", "status", "proof_mechanism", "checked_artifact",
            "simd_capability", "lowering_supported", "verification_level", "evidence",
        ]
        for key in required:
            if key not in t:
                errors.append(f"{label}: hardware_targets[{i}] missing required field {key!r}")
    seen = set()
    for g in rec.get("gaps", []):
        if g["id"] in seen:
            errors.append(f"{label}: duplicate gap id {g['id']!r}")
        seen.add(g["id"])
    if rec.get("planned_only") is True:
        layers = rec.get("proof_layers", [])
        if not layers:
            errors.append(f"{label}: planned_only coverage must still list proof_layers")
    return errors


def _strip_lean_comments(text: str) -> str:
    """Strip Lean `--` / nested `/- ... -/` comments and blank string/raw-string/char literal contents while preserving line numbers."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    in_str = False
    raw_hashes: int | None = None
    while i < n:
        ch = text[i]
        if depth == 0 and not in_str and raw_hashes is None:
            # Lean raw string literal: r#"..."#, r##"..."##, or r"..."
            if ch == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
                j = i + 1
                while j < n and text[j] == "#":
                    j += 1
                if j < n and text[j] == '"':
                    raw_hashes = j - (i + 1)
                    out.append(" " * (j - i) + '"')
                    i = j + 1
                    continue
            # Lean character literal: 'x', '\"', '\'', '\n', '\x22', '\u{...}' (must not be a trailing prime on an identifier)
            if ch == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'»")):
                j = i + 1
                if j < n and text[j] == "\\":
                    j += 2
                    while j < n and text[j - 1] != "'" and text[j] not in ("'", "\n", "\\"):
                        j += 1
                    if j < n and text[j] == "'":
                        out.append("'" + (" " * (j - i - 1)) + "'")
                        i = j + 1
                        continue
                elif j + 1 < n and text[j] not in ("\\", "\n", "'") and text[j + 1] == "'":
                    out.append("' '")
                    i += 3
                    continue
            if ch == '"':
                in_str = True
                out.append('"')
                i += 1
                continue
            if text[i:i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
                continue
            if text[i:i + 2] == "/-":
                depth = 1
                i += 2
                continue
            out.append(ch)
            i += 1
        elif raw_hashes is not None:
            close_delim = '"' + ("#" * raw_hashes)
            if text[i:i + len(close_delim)] == close_delim:
                out.append('"' + (" " * raw_hashes))
                i += len(close_delim)
                raw_hashes = None
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                if text[i + 1] == "\n":
                    out.append("\n")
                else:
                    out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append('"')
            elif ch == "\n":
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        else:
            if text[i:i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i:i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


LEAN_THEOREM_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"theorem\s+([^\s:({[]+)(?=[\s:({[]|$)"
)


def _effective_lean_fqn_at(source_text: str, tline: int) -> tuple[str | None, str]:
    """Return (declared_theorem_fqn, active_namespace_prefix) at 1-based line `tline`."""
    cleaned = _strip_lean_comments(source_text).splitlines()
    frames: list[tuple[str, str]] = []
    for line in cleaned[:tline - 1]:
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)\s*$", line)
        if m_ns:
            for part in m_ns.group(1).split("."):
                frames.append(("ns", part))
            continue
        m_sec = re.match(r"^\s*section(?:\s+([A-Za-z0-9_.']+))?\s*$", line)
        if m_sec:
            frames.append(("sec", m_sec.group(1) or ""))
            continue
        if re.match(r"^\s*mutual\s*$", line):
            frames.append(("mutual", ""))
            continue
        m_end = re.match(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$", line)
        if m_end:
            target = m_end.group(1)
            if not target:
                if frames:
                    frames.pop()
            else:
                for part in reversed(target.split(".")):
                    if frames and frames[-1][1] == part:
                        frames.pop()
    ns_parts = [val for kind, val in frames if kind == "ns"]
    active_ns = ".".join(ns_parts)
    decl_line = cleaned[tline - 1]
    m_thm = LEAN_THEOREM_DECL_RE.match(decl_line)
    if not m_thm:
        return None, active_ns
    fqn = ".".join(ns_parts + m_thm.group(1).split("."))
    return fqn, active_ns


def validate_optimization(rec, label: str, repo_root: Path | None = None) -> list[str]:
    errors = check_owner_paths(rec, label)
    proofs = rec.get("proofs", {})
    main_thm = proofs.get("main_theorem")
    if not main_thm:
        errors.append(f"{label}: proofs.main_theorem required")
    elif "." not in main_thm:
        errors.append(f"{label}: proofs.main_theorem {main_thm!r} must be a fully qualified name containing '.'")
    mr = rec.get("measured_results", {})
    is_measured = bool(mr.get("measured", False))
    recs = mr.get("records", [])
    if is_measured and rec.get("expected_impact_hypothesis", {}).get("confidence_0_1", 0) == 0:
        errors.append(f"{label}: confidence_0_1 == 0 optimization must not carry measured=true results")
    if is_measured and not recs:
        errors.append(f"{label}: measured_results.measured is true but records is empty")
    if not is_measured and recs:
        errors.append(f"{label}: measured_results.measured is false but records is non-empty")
    if repo_root is not None and main_thm and "." in main_thm:
        for rel in rec.get("source", {}).get("files", []) + proofs.get("files", []):
            if not (repo_root / rel).is_file():
                errors.append(f"{label}: referenced file {rel!r} does not exist")
        tfile = proofs.get("theorem_file")
        tline = proofs.get("theorem_line", 0)
        if tfile:
            tpath = repo_root / tfile
            if not tpath.is_file():
                errors.append(f"{label}: theorem_file {tfile!r} does not exist")
            else:
                source_text = tpath.read_text(encoding="utf-8")
                lines = source_text.splitlines()
                if not (1 <= tline <= len(lines)):
                    errors.append(f"{label}: theorem_line {tline} out of range 1..{len(lines)} in {tfile!r}")
                else:
                    effective_fqn, active_ns = _effective_lean_fqn_at(source_text, tline)
                    if effective_fqn is None:
                        short = main_thm.rsplit(".", 1)[-1]
                        errors.append(
                            f"{label}: {tfile}:{tline} does not declare theorem {short!r}"
                        )
                    elif effective_fqn != main_thm:
                        errors.append(
                            f"{label}: main_theorem {main_thm!r} mismatches effective FQN {effective_fqn!r} "
                            f"at {tfile}:{tline} (active namespace {active_ns!r})"
                        )
    return errors


def _check_git_pinned_source(
    repo_root: Path, rev: str, source: str, allow_shallow: bool = False
) -> str | None:
    """Fail-closed verification that `rev` is an immutable 40-hex commit SHA and `rev:source` resolves."""
    if not isinstance(rev, str) or re.fullmatch(r"[0-9a-f]{40}", rev) is None:
        return f"pinned_revision {rev!r} must be an immutable 40-character lowercase hex commit SHA"
    try:
        has_commit = subprocess.run(
            ["git", "-C", str(repo_root), "cat-file", "-t", f"{rev}^{{commit}}"],
            capture_output=True,
            text=True,
        )
        if has_commit.returncode != 0:
            if allow_shallow:
                return None
            return (
                f"pinned_revision {rev!r} not found in git object database "
                "(fetch full history or pass --allow-shallow)"
            )
        has_blob = subprocess.run(
            ["git", "-C", str(repo_root), "cat-file", "-e", f"{rev}:{source}"],
            capture_output=True,
        )
        if has_blob.returncode != 0:
            return f"pinned source {source!r} does not exist at pinned_revision {rev!r}"
    except OSError as exc:
        if allow_shallow:
            return None
        return f"unable to run git cat-file for pinned_revision {rev!r}: {exc}"
    return None


def validate_cross_links(raw: dict) -> list[str]:
    """Validate reciprocal cross-record invariants across benchmarks, candidates, workloads, and tasks."""
    errors: list[str] = []
    optimizations = set(raw["optimizations"])
    workloads = raw["workloads"]
    candidates = raw["candidates"]
    tasks = raw["tasks"]

    for res in ACTIVE_RESERVED_GLOBS:
        errors.extend(_validate_glob_syntax(res, "ACTIVE_RESERVED_GLOBS", "reserved_glob"))

    for rid, (label, rec) in raw["benchmark_results"].items():
        wl_id = rec.get("workload")
        if wl_id not in workloads:
            errors.append(f"{label}: unknown workload {wl_id!r}")
        else:
            wl_rec = workloads[wl_id][1]
            if wl_rec.get("status") != "active":
                errors.append(
                    f"{label}: benchmark references non-active workload {wl_id!r} (status={wl_rec.get('status')!r})"
                )
            wl_corr = wl_rec.get("correctness", {})
            b_corr = rec.get("correctness", {})
            if "work_units" in wl_corr and b_corr.get("work_units") != wl_corr.get("work_units"):
                errors.append(
                    f"{label}: correctness.work_units {b_corr.get('work_units')} != "
                    f"workload {wl_id!r} correctness.work_units {wl_corr.get('work_units')}"
                )
            if "digest" in wl_corr and b_corr.get("digest") != wl_corr.get("digest"):
                errors.append(
                    f"{label}: correctness.digest {b_corr.get('digest')} != "
                    f"workload {wl_id!r} correctness.digest {wl_corr.get('digest')}"
                )

        cand_id = rec.get("candidate")
        if cand_id not in candidates:
            errors.append(f"{label}: unknown candidate {cand_id!r}")
        else:
            cand_rec = candidates[cand_id][1]
            if cand_rec.get("workload") != wl_id:
                errors.append(
                    f"{label}: workload {wl_id!r} mismatches candidate {cand_id!r} workload {cand_rec.get('workload')!r}"
                )
            cand_mr = cand_rec.get("measured_results", {})
            if not bool(cand_mr.get("measured", False)):
                errors.append(
                    f"{label}: candidate {cand_id!r} has measured_results.measured=false while referenced by {rid!r}"
                )
            if rid not in cand_mr.get("benchmark_results", []):
                errors.append(
                    f"{label}: reverse receipt ownership failed: {rid!r} missing from candidate {cand_id!r} measured_results.benchmark_results"
                )
        for opt in rec.get("optimizations", []):
            if opt not in optimizations:
                errors.append(f"{label}: unknown optimization {opt!r}")

    for _rid, (label, rec) in tasks.items():
        for opt in rec.get("target_optimizations", []):
            if opt not in optimizations:
                errors.append(f"{label}: unknown optimization {opt!r}")
        for wl in rec.get("workloads", []):
            if wl not in workloads:
                errors.append(f"{label}: unknown workload {wl!r}")
        if rec.get("status") == "open":
            for ap in rec.get("allowed_paths", []):
                for res in ACTIVE_RESERVED_GLOBS:
                    if path_glob_overlaps(ap, res):
                        errors.append(
                            f"{label}: open task allowed_path {ap!r} overlaps active reservation {res!r}"
                        )

    open_tasks = [
        (rid, label, rec.get("allowed_paths", []))
        for rid, (label, rec) in sorted(tasks.items())
        if rec.get("status") == "open"
    ]
    for idx, (rid_a, label_a, paths_a) in enumerate(open_tasks):
        for rid_b, _label_b, paths_b in open_tasks[idx + 1:]:
            for pa in paths_a:
                for pb in paths_b:
                    if path_glob_overlaps(pa, pb):
                        errors.append(
                            f"{label_a}: open task {rid_a} allowed_path {pa!r} overlaps open task {rid_b} allowed_path {pb!r}"
                        )
    return errors


def load_records(allow_shallow: bool = False) -> tuple[dict, list[str]]:
    """Load and validate every registry record; returns (records_by_collection, errors)."""
    errors: list[str] = []
    records: dict[str, list[tuple[str, dict]]] = {name: [] for name in COLLECTIONS}
    schemas = {}
    for name in COLLECTIONS.values():
        try:
            schemas[name] = load_schema(name)
        except (RegistryError, json.JSONDecodeError) as exc:
            errors.append(f"schemas/{name}: {exc}")
    if errors:
        return records, errors

    # Load every JSON record file first so cross references (benchmarks) resolve.
    raw: dict[str, dict[str, tuple[str, dict]]] = {name: {} for name in COLLECTIONS}
    for collection, schema_name in COLLECTIONS.items():
        directory = REGISTRY / collection
        if not directory.exists():
            errors.append(f"missing collection directory {collection}/")
            continue
        for path in sorted(directory.glob("*.json")):
            label = f"{collection}/{path.name}"
            try:
                with path.open(encoding="utf-8") as fh:
                    rec = json.load(fh)
            except json.JSONDecodeError as exc:
                errors.append(f"{label}: invalid JSON: {exc}")
                continue
            if not isinstance(rec, dict):
                errors.append(f"{label}: record must be a JSON object")
                continue
            schema = schemas[schema_name]
            rec_errors = validate_schema_node(schema, rec)
            if rec_errors:
                errors.extend(f"{label}: {e}" for e in rec_errors)
                continue
            rid = rec.get("id")
            if not isinstance(rid, str):
                errors.append(f"{label}: missing string id")
                continue
            if rid in raw[collection]:
                errors.append(f"{label}: duplicate id {rid!r}")
                continue
            raw[collection][rid] = (label, rec)

    benchmark_map = {rid: rec for rid, (_, rec) in raw["benchmark_results"].items()}
    optimizations = set(raw["optimizations"])
    workloads = set(raw["workloads"])
    tasks = raw["tasks"]

    for collection in COLLECTIONS:
        for rid, (label, rec) in raw[collection].items():
            if collection == "optimizations":
                errors.extend(validate_optimization(rec, label, repo_root=REPO_ROOT))
                for wl in rec.get("workloads", []):
                    if wl not in workloads:
                        errors.append(f"{label}: unknown workload {wl!r}")
                for tid in rec.get("related_tasks", []):
                    if tid not in tasks:
                        errors.append(f"{label}: unknown related_task {tid!r}")
            elif collection == "workloads":
                errors.extend(check_owner_paths(rec, label))
                inp = rec.get("inputs", {})
                src = inp.get("source")
                if rec.get("status") == "active" and src and not (REPO_ROOT / src).is_file():
                    errors.append(f"{label}: active workload source {src!r} missing")
                if inp.get("pinned"):
                    rev = inp.get("pinned_revision")
                    if not rev:
                        errors.append(f"{label}: pinned workload must set inputs.pinned_revision")
                    elif src:
                        pin_err = _check_git_pinned_source(
                            REPO_ROOT, rev, src, allow_shallow=allow_shallow
                        )
                        if pin_err:
                            errors.append(f"{label}: {pin_err}")
            elif collection == "benchmark_results":
                errors.extend(validate_benchmark(rec, label))
            elif collection == "coverage":
                errors.extend(validate_coverage(rec, label))
            elif collection == "candidates":
                errors.extend(validate_candidate(rec, label, benchmark_map))
                if rec.get("workload") not in workloads:
                    errors.append(f"{label}: unknown workload {rec.get('workload')!r}")
                for opt in rec.get("optimizations", []):
                    if opt not in optimizations:
                        errors.append(f"{label}: unknown optimization {opt!r}")
            elif collection == "tasks":
                errors.extend(validate_task(rec, label))

    errors.extend(validate_cross_links(raw))

    for collection in COLLECTIONS:
        records[collection] = [(rid, rec) for rid, (_, rec) in raw[collection].items()]
    return records, errors


def render_index(records: dict) -> str:
    lines = [
        "# Registry Index",
        "",
        "Generated by `python3 registry/validate_registry.py --write-index`. Do not edit by hand.",
        "",
        "## Optimizations",
        "",
    ]
    for rid, rec in sorted(records.get("optimizations", []), key=lambda kv: kv[0]):
        lines.append(f"- `{rid}` {rec['name']} (status: {rec['status']})")
    lines += ["", "## Workloads", ""]
    for rid, rec in sorted(records.get("workloads", []), key=lambda kv: kv[0]):
        lines.append(f"- `{rid}` {rec['name']} (domain: {rec['domain']})")
    lines += ["", "## Tasks", ""]
    for rid, rec in sorted(records.get("tasks", []), key=lambda kv: kv[0]):
        lines.append(
            f"- `{rid}` {rec['title']} (status: {rec['status']}, priority_score: {rec['priority_model']['priority_score']})"
        )
    lines += ["", "## Candidates", ""]
    for rid, rec in sorted(records.get("candidates", []), key=lambda kv: kv[0]):
        lines.append(f"- `{rid}` {rec['name']} (status: {rec['status']})")
    lines += ["", "## Benchmark Results", ""]
    for rid, rec in sorted(records.get("benchmark_results", []), key=lambda kv: kv[0]):
        lines.append(
            f"- `{rid}` workload {rec['workload']} candidate {rec['candidate']} "
            f"(gate passed: {str(rec['gate']['passed']).lower()}, speedup_x1000: {rec['metrics']['speedup_x1000']})"
        )
    lines += ["", "## Verification Coverage", ""]
    for rid, rec in sorted(records.get("coverage", []), key=lambda kv: kv[0]):
        lines.append(f"- `{rid}` {rec['scope']} (evidence: {rec['evidence_kind']})")
    lines.append("")
    return "\n".join(lines)




def _examples() -> dict[str, dict]:
    """Valid sample records for every schema."""
    owner = {"allowed": ["registry/**"], "prohibited": ["LeanNative/**"]}
    return {
        "optimization": {
            "schema": "lean-native.optimization.v1",
            "id": "OPT-PASS-EXAMPLE",
            "name": "Example pass",
            "category": "transform_pass",
            "status": "landed",
            "summary": "Example summary.",
            "source": {"files": ["LeanNative/Transform/Example.lean"],
                       "entrypoints": [{"symbol": "runModule", "file": "LeanNative/Transform/Example.lean", "line": 1}]},
            "proofs": {"files": ["LeanNative/Proofs/Passes/ExamplePass.lean"],
                       "main_theorem": "Example.passSound",
                       "theorem_file": "LeanNative/Proofs/Passes/ExamplePass.lean",
                       "theorem_line": 1, "axiom_basis": ["propext", "Classical.choice", "Quot.sound"]},
            "verification_level": {"pass_soundness": "pass_sound", "continuity_level": "not_applicable", "scope": "example"},
            "trusted_base_delta": {"kind": "zero", "description": "none"},
            "expected_impact_hypothesis": {"statement": "hypothesis only", "confidence_0_1": 0.5, "basis": "none"},
            "measured_results": {"measured": False, "records": []},
            "workloads": [],
            "owner_paths": owner,
            "fallback": "no rewrite",
            "reproduction": {"commands": ["lake build"]},
        },
        "workload": {
            "schema": "lean-native.workload.v1",
            "id": "WL-EXAMPLE-ONE",
            "name": "Example workload",
            "domain": "numeric",
            "status": "active",
            "description": "Example workload.",
            "inputs": {"source": "benchmarks/Example.lean", "generator": "deterministic", "pinned": True},
            "protocol": {"warmup_runs": 1, "aa_runs": 11, "ab_runs": 11, "interleaved": True,
                         "min_runs_per_gate": 11, "timeout_seconds": 60},
            "correctness": {"work_units": 10, "digest": 42, "error_count_must_be_zero": True},
            "hardware_targets": ["x86_64"],
            "expected_metrics": ["wall_time_ns", "work_units", "digest"],
            "workload_frequency_hypothesis": {"score_1_5": 3, "rationale": "hypothesis"},
            "owner_paths": owner,
            "reproduction": {"commands": ["lean --run benchmarks/Example.lean"]},
        },
        "benchmark_result": {
            "schema": "lean-native.benchmark_result.v1",
            "id": "BENCH-EXAMPLE-ONE",
            "workload": "WL-EXAMPLE-ONE",
            "candidate": "CAND-EXAMPLE-ONE",
            "protocol": {"runs": 11, "aa_pairs": 11, "ab_pairs": 11, "ab_order": "alternating",
                         "warmup_pairs": 1, "command": "lean --run Runner.lean"},
            "environment": {"lean": "4.36.0", "leanc": "clang 23.1.1", "cpu": "example cpu",
                            "kernel": "Linux 6.8.0", "base_commit": "0" * 40},
            "metrics": {"aa_ref1_median_ns": 1004, "aa_ref2_median_ns": 1000, "aa_spread_permille": 4,
                        "ab_ref_median_ns": 1000, "ab_opt_median_ns": 800, "ab_gain_permille": 200,
                        "speedup_x1000": 1250},
            "correctness": {"work_units": 10, "digest": 42, "error_count": 0,
                            "work_units_matched": True, "digests_matched": True},
            "gate": {"name": "benchmarkGate", "runs_at_least_11": True, "error_count_zero": True,
                     "work_units_digest_matched": True, "ab_gain_positive": True,
                     "ab_gain_at_least_double_aa_spread": True, "passed": True},
            "evidence": {"source": "benchmarks/Example.lean", "receipt": "BENCH-EXAMPLE-ONE"},
            "owner_paths": owner,
        },
        "verification_coverage": {
            "schema": "lean-native.verification_coverage.v1",
            "id": "COV-EXAMPLE",
            "scope": "example continuity coverage",
            "evidence_kind": "source + AxiomAudit pure-kernel cone inspection; no ELF artifact observation",
            "planned_only": False,
            "supports": ["execution", "model", "composition"],
            "continuity_contract": {"schema": "continuity.v3", "reviewed_base": "0" * 40,
                                    "trusted_contract": "0" * 40, "source_inventory_sha256": "0" * 64,
                                    "axiom_audit_pure_theorem_count": 1},
            "proof_layers": [{"name": "lnir0_to_emitted_llvm_ir", "level": "L3", "mechanism": "pure kernel",
                              "observed": False, "contract_ceiling": "L3"}],
            "hardware_targets": [{
                "target": "x86_64-linux", "arch": "x86_64", "status": "supported",
                "proof_mechanism": "x86 .text byte decode", "checked_artifact": True,
                "simd_capability": "SSE2 baseline", "lowering_supported": True,
                "verification_level": "L4", "evidence": ["LeanNative/Proofs/Continuity/SipRoundSlice.lean"],
                "notes": "example",
            }],
            "gaps": [{"id": "gap-example", "severity": "low", "current_level": "L0", "target_level": "L3",
                      "blocking_tcb": "frontend", "summary": "example gap", "closure_criteria": "close it"}],
            "regeneration": {"commands": ["python3 -B verification/continuity/report.py --require-l3"],
                             "inputs": ["verification/continuity/report.py"]},
        },
        "research_task": {
            "schema": "lean-native.research_task.v1",
            "id": "TASK-EX-001",
            "title": "Example task",
            "status": "open",
            "goal": "Example goal.",
            "contract": {"statement": "frozen contract", "frozen_revision": "abc1234", "contract_ceiling": "L2"},
            "target_optimizations": ["OPT-PASS-EXAMPLE"],
            "workloads": ["WL-EXAMPLE-ONE"],
            "priority_model": {
                "measured_potential_1_5": 4, "workload_frequency_1_5": 3,
                "verification_tractability_1_5": 4, "implementation_simplicity_1_5": 4,
                "maintenance_low_burden_1_5": 3, "confidence_0_1": 0.625, "priority_score": 2.25,
            },
            "allowed_paths": ["LeanNative/Transform/**"],
            "prohibited_paths": ["LeanNative/Proofs/AxiomAudit.lean", "TRUSTED.md"],
            "rejection_tests": ["mutant rejected"],
            "fallback": "no rewrite",
            "reproduction": {"commands": ["lake build"]},
            "independent_consumer_check": "consumer test",
            "acceptance": {"criteria": ["gate passes"], "benchmark_protocol": "11 interleaved pairs"},
        },
        "candidate_record": {
            "schema": "lean-native.candidate_record.v1",
            "id": "CAND-EXAMPLE-ONE",
            "name": "Example candidate",
            "status": "promoted",
            "workload": "WL-EXAMPLE-ONE",
            "optimizations": ["OPT-PASS-EXAMPLE"],
            "provenance": {"source_repository": "Th0rgal/lean-native", "base_commit": "0" * 40,
                           "pr": "#1", "evidence": ["benchmarks/Wave3Dogfood/receipts.json"]},
            "candidate_contract": {"statement": "csimp replacement equals reference", "proofs": ["Example_eq"],
                                   "replacement": "exampleFast", "reference": "exampleRef"},
            "hypothesis_expected_impact": {"statement": "faster", "confidence_0_1": 0.7, "basis": "hypothesis"},
            "measured_results": {"measured": True, "benchmark_results": ["BENCH-EXAMPLE-ONE"]},
            "decisions": [{"date": "2026-01-01", "decision": "promote", "reason": "gate passed",
                           "evidence": "BENCH-EXAMPLE-ONE"}],
            "owner_paths": owner,
            "reproduction": {"commands": ["lean --run Runner.lean"]},
        },
    }


def run_self_test() -> int:
    """Validate every schema on valid examples and reject targeted mutations."""
    schemas = {name.rsplit(".schema.json", 1)[0]: load_schema(name) for name in SCHEMA_IDS}
    examples = _examples()
    failures: list[str] = []
    checks = 0

    def validate_any(rec: dict, label: str, overrides: dict | None = None) -> list[str]:
        """Auto-detect the collection from the schema tag and apply all semantic checks."""
        tag = rec.get("schema")
        by_tag = {
            "lean-native.optimization.v1": "optimization",
            "lean-native.workload.v1": "workload",
            "lean-native.benchmark_result.v1": "benchmark_result",
            "lean-native.verification_coverage.v1": "verification_coverage",
            "lean-native.research_task.v1": "research_task",
            "lean-native.candidate_record.v1": "candidate_record",
        }
        collection = by_tag.get(tag, "optimization")
        errs = validate_schema_node(schemas[collection], rec)
        if collection == "optimization":
            errs += validate_optimization(rec, label)
        elif collection == "workload":
            errs += check_owner_paths(rec, label)
        elif collection == "benchmark_result":
            errs += validate_benchmark(rec, label)
        elif collection == "verification_coverage":
            errs += validate_coverage(rec, label)
        elif collection == "research_task":
            errs += validate_task(rec, label)
        elif collection == "candidate_record":
            errs += validate_candidate(rec, label, overrides or {"BENCH-EXAMPLE-ONE": examples["benchmark_result"]})
        return errs

    def expect_valid(collection: str, rec: dict, label: str):
        nonlocal checks
        checks += 1
        errs = validate_any(rec, label)
        if errs:
            failures.append(f"{label}: valid example rejected: {errs[0]}")

    def expect_invalid(collection: str, rec: dict, label: str, needle: str):
        nonlocal checks
        checks += 1
        errs = validate_any(rec, label)
        if not any(needle in e for e in errs):
            failures.append(f"{label}: mutation not rejected (wanted {needle!r}; got {errs[:3]})")

    for collection, rec in examples.items():
        expect_valid(collection, rec, f"valid/{collection}")

    def mutate(collection: str, fn, label: str, needle: str):
        rec = json.loads(json.dumps(examples[collection]))
        fn(rec)
        expect_invalid(collection, rec, label, needle)

    # Missing required fields across schemas.
    mutate("optimization", lambda r: r.pop("summary"), "missing-summary", "missing required field 'summary'")
    mutate("workload", lambda r: r.pop("protocol"), "missing-protocol", "missing required field 'protocol'")
    mutate("benchmark_result", lambda r: r.pop("metrics"), "missing-metrics", "missing required field 'metrics'")
    mutate("research_task", lambda r: r.pop("acceptance"), "missing-acceptance", "missing required field 'acceptance'")
    mutate("candidate_record", lambda r: r.pop("decisions"), "missing-decisions", "missing required field 'decisions'")
    mutate("verification_coverage", lambda r: r.pop("gaps"), "missing-gaps", "missing required field 'gaps'")

    # Bad enums.
    mutate("optimization", lambda r: r.update(status="maybe"), "bad-status-enum", "not in enum")
    mutate("workload", lambda r: r.update(domain="cooking"), "bad-domain-enum", "not in enum")
    mutate("research_task", lambda r: r.update(status="lost"), "bad-task-status", "not in enum")
    mutate("candidate_record", lambda r: r.update(status="unsure"), "bad-candidate-status", "not in enum")
    mutate("verification_coverage", lambda r: r.update(planned_only="yes"), "bad-bool", "expected type")

    # Unseparated hypotheses and measurements.
    mutate("optimization",
           lambda r: r["measured_results"].update(expected_impact="hypothesis mixed in"),
           "unseparated-optimization", "unexpected field 'expected_impact'")
    mutate("candidate_record",
           lambda r: r["measured_results"].update(hypothesis="hypothesis mixed in"),
           "unseparated-candidate-field", "unexpected field 'hypothesis'")
    mutate("candidate_record",
           lambda r: r["measured_results"].update(measured=False, benchmark_results=[]) or r.update(status="promoted"),
           "unmeasured-promoted", "needs at least one benchmark_result")
    mutate("candidate_record",
           lambda r: r["candidate_contract"].update(measured_speedup=2.0),
           "contract-measurement-mix", "unexpected field 'measured_speedup'")
    mutate("benchmark_result",
           lambda r: r["metrics"].update(expected_impact="guess"),
           "hypothesis-in-benchmark", "unexpected field 'expected_impact'")
    def promote_failing_benchmark(r):
        r["measured_results"]["benchmark_results"].append("BENCH-EXAMPLE-FAIL")
    failing = json.loads(json.dumps(examples["benchmark_result"]))
    failing["id"] = "BENCH-EXAMPLE-FAIL"
    failing["gate"].update(passed=False, ab_gain_positive=False, ab_gain_at_least_double_aa_spread=False)
    failing["metrics"].update(ab_opt_median_ns=1000, ab_gain_permille=0, speedup_x1000=1000)
    # Validate a promoted candidate against a failing benchmark.
    checks += 1
    cand = json.loads(json.dumps(examples["candidate_record"]))
    cand["measured_results"]["benchmark_results"] = ["BENCH-EXAMPLE-FAIL"]
    errs = validate_candidate(cand, "promoted-on-failed-gate", {"BENCH-EXAMPLE-FAIL": failing})
    if not any("references failing benchmark" in e for e in errs):
        failures.append(f"promoted-on-failed-gate: mutation not rejected (got {errs[:3]})")

    # Cross-candidate / cross-workload benchmark theft rejection.
    checks += 1
    foreign_bench = json.loads(json.dumps(examples["benchmark_result"]))
    foreign_bench["id"] = "BENCH-OTHER"
    foreign_bench["candidate"] = "CAND-OTHER"
    foreign_bench["workload"] = "WL-OTHER"
    cand_theft = json.loads(json.dumps(examples["candidate_record"]))
    cand_theft["measured_results"]["benchmark_results"] = ["BENCH-OTHER"]
    errs = validate_candidate(cand_theft, "benchmark-theft", {"BENCH-OTHER": foreign_bench})
    if not (any("belongs to candidate" in e for e in errs) and any("measures workload" in e for e in errs)):
        failures.append(f"benchmark-theft: mutation not rejected (got {errs[:3]})")

    # Administrative unmeasured rejection must use 'retain', not 'reject'.
    checks += 1
    unmeasured_rej = json.loads(json.dumps(examples["candidate_record"]))
    unmeasured_rej["status"] = "rejected_retained"
    unmeasured_rej["measured_results"] = {"measured": False, "benchmark_results": []}
    unmeasured_rej["decisions"] = [{"date": "2026-12-10", "decision": "reject", "reason": "no run", "evidence": "none"}]
    errs = validate_candidate(unmeasured_rej, "unmeasured-reject", {})
    if not any("administrative decision 'retain'" in e for e in errs):
        failures.append(f"unmeasured-reject: mutation not rejected (got {errs[:3]})")

    # Optimization measured=True with empty records rejected.
    mutate("optimization",
           lambda r: r["measured_results"].update(measured=True, records=[]),
           "opt-measured-empty-records", "records is empty")

    # Overlapping allowed/prohibited paths (including recursive middle `**`).
    mutate("research_task",
           lambda r: r["prohibited_paths"].append("LeanNative/Transform/WordPeephole.lean"),
           "overlap-task", "overlaps prohibited path")
    checks += 1
    if not path_glob_overlaps("LeanNative/**/Parse.lean", "LeanNative/Backend/LLVMAst/Parse.lean"):
        failures.append("middle-recursive-glob: expected LeanNative/**/Parse.lean overlap")
    mutate("workload",
           lambda r: r["owner_paths"]["prohibited"].append("registry/workloads"),
           "overlap-workload", "overlaps prohibited path")
    mutate("candidate_record",
           lambda r: r["owner_paths"].update(prohibited=["registry"]),
           "overlap-candidate", "overlaps prohibited path")

    # Priority formula checks across multiple non-2.25 inputs (defeating constant-stub validators).
    checks += 1
    t2 = json.loads(json.dumps(examples["research_task"]))
    t2["priority_model"].update(
        measured_potential_1_5=5, workload_frequency_1_5=5, verification_tractability_1_5=4,
        implementation_simplicity_1_5=3, maintenance_low_burden_1_5=3,
        confidence_0_1=0.8, priority_score=3.2,
    )
    if validate_any(t2, "valid-non-2.25-priority"):
        failures.append("valid-non-2.25-priority: unexpectedly rejected")
    mutate("research_task",
           lambda r: r["priority_model"].update(priority_score=9.5),
           "bad-priority-score", "priority_score")
    mutate("research_task",
           lambda r: r["priority_model"].update(confidence_0_1=0.8),
           "stale-priority-on-confidence-change", "priority_score")
    mutate("research_task",
           lambda r: r["priority_model"].update(measured_potential_1_5=6),
           "priority-out-of-range", "> maximum 5")
    mutate("research_task",
           lambda r: r["priority_model"].update(confidence_0_1=1.5),
           "confidence-out-of-range", "> maximum 1")

    # Benchmark gate arithmetic & semantic evidence reconstruction.
    # Note: example has ref1=1004, ref2=1000 -> min=1000 -> spread=4 (if divisor were ref1=1004, 4000//1004 == 3!).
    mutate("benchmark_result",
           lambda r: r["metrics"].update(aa_spread_permille=3),
           "spread-ref1-vs-min-divisor", "aa_spread_permille")
    mutate("benchmark_result",
           lambda r: r["metrics"].update(ab_opt_median_ns=999999),
           "slower-opt-unupdated-gain", "ab_gain_permille")
    mutate("benchmark_result",
           lambda r: r["metrics"].update(speedup_x1000=9999),
           "forged-speedup", "speedup_x1000")
    mutate("benchmark_result",
           lambda r: r["correctness"].update(digests_matched=False),
           "digest-mismatch-accepted", "digests_matched")
    mutate("benchmark_result",
           lambda r: r["gate"].update(passed=False),
           "gate-passed-conjunction-only", "gate.passed")
    mutate("benchmark_result",
           lambda r: r["protocol"].update(runs=5),
           "too-few-runs", ">=")
    mutate("benchmark_result",
           lambda r: r["gate"].update(error_count_zero=False, passed=False) or r["correctness"].update(error_count=1),
           "benchmark-error-count", "error_count")

    # Root-level schema definition keyword check.
    checks += 1
    bad_schema = json.loads(json.dumps(schemas["workload"]))
    bad_schema["required"] = "id"
    if not check_schema_definition(bad_schema, "workload.schema.json"):
        failures.append("root-schema-keyword-type: expected string 'required' to be rejected")

    # Full production cross-reference loader check.
    checks += 1
    _, live_errs = load_records()
    if live_errs:
        failures.append(f"live-records-in-self-test: {live_errs[0]}")

    # R1: Orphaned benchmark receipt (reverse receipt ownership) rejected.
    checks += 1
    cand_orphan = json.loads(json.dumps(examples["candidate_record"]))
    cand_orphan.update(status="rejected_retained")
    cand_orphan["measured_results"] = {"measured": False, "benchmark_results": []}
    cand_orphan["decisions"] = [{"date": "2026-12-10", "decision": "retain", "reason": "admin", "evidence": "none"}]
    raw_orphan = {
        "optimizations": {"OPT-PASS-EXAMPLE": ("opt", examples["optimization"])},
        "workloads": {"WL-EXAMPLE-ONE": ("wl", examples["workload"])},
        "benchmark_results": {"BENCH-EXAMPLE-ONE": ("bench", examples["benchmark_result"])},
        "candidates": {"CAND-EXAMPLE-ONE": ("cand", cand_orphan)},
        "tasks": {},
        "coverage": {},
    }
    orphan_errs = validate_cross_links(raw_orphan)
    if not (any("measured=false" in e for e in orphan_errs) and any("reverse receipt ownership failed" in e for e in orphan_errs)):
        failures.append(f"orphaned-benchmark-receipt: expected rejection (got {orphan_errs[:3]})")

    # R2: Benchmark correctness digest / work_units mismatch against active workload oracle rejected.
    checks += 1
    bad_digest_bench = json.loads(json.dumps(examples["benchmark_result"]))
    bad_digest_bench["correctness"]["digest"] = 0
    raw_bad_digest = {
        "optimizations": {"OPT-PASS-EXAMPLE": ("opt", examples["optimization"])},
        "workloads": {"WL-EXAMPLE-ONE": ("wl", examples["workload"])},
        "benchmark_results": {"BENCH-EXAMPLE-ONE": ("bench", bad_digest_bench)},
        "candidates": {"CAND-EXAMPLE-ONE": ("cand", examples["candidate_record"])},
        "tasks": {},
        "coverage": {},
    }
    digest_errs = validate_cross_links(raw_bad_digest)
    if not any("correctness.digest" in e for e in digest_errs):
        failures.append(f"benchmark-workload-digest-mismatch: expected rejection (got {digest_errs[:3]})")

    checks += 1
    bad_wu_bench = json.loads(json.dumps(examples["benchmark_result"]))
    bad_wu_bench["correctness"]["work_units"] = 999
    raw_bad_wu = dict(raw_bad_digest, benchmark_results={"BENCH-EXAMPLE-ONE": ("bench", bad_wu_bench)})
    wu_errs = validate_cross_links(raw_bad_wu)
    if not any("correctness.work_units" in e for e in wu_errs):
        failures.append(f"benchmark-workload-work-units-mismatch: expected rejection (got {wu_errs[:3]})")

    # R3: Unqualified main_theorem rejected, and closed namespace before theorem line rejected.
    mutate("optimization",
           lambda r: r["proofs"].update(main_theorem="passSound"),
           "unqualified-main-theorem", "fully qualified name")
    checks += 1
    closed_ns_src = "namespace Foo.Bar\ntheorem inside : True := trivial\nend Foo.Bar\ntheorem outside : True := trivial\n"
    fqn_inside, _ = _effective_lean_fqn_at(closed_ns_src, 2)
    fqn_outside, ns_outside = _effective_lean_fqn_at(closed_ns_src, 4)
    if fqn_inside != "Foo.Bar.inside" or fqn_outside != "outside" or ns_outside != "":
        failures.append(f"closed-namespace-tracking: unexpected ({fqn_inside!r}, {fqn_outside!r}, {ns_outside!r})")

    # R4: Active reservation overlap (e.g. verification/lean4lean-bridge/**) and '?' / brace glob syntax rejected.
    checks += 1
    t_res = json.loads(json.dumps(examples["research_task"]))
    t_res["allowed_paths"].append("verification/lean4lean-bridge/**")
    raw_res = {
        "optimizations": {"OPT-PASS-EXAMPLE": ("opt", examples["optimization"])},
        "workloads": {"WL-EXAMPLE-ONE": ("wl", examples["workload"])},
        "benchmark_results": {},
        "candidates": {},
        "tasks": {"TASK-EX-001": ("task", t_res)},
        "coverage": {},
    }
    res_errs = validate_cross_links(raw_res)
    if not any("overlaps active reservation" in e for e in res_errs):
        failures.append(f"active-reservation-overlap: expected rejection (got {res_errs[:3]})")
    mutate("research_task",
           lambda r: r["allowed_paths"].append("benchmarks/l?b/**"),
           "question-mark-glob-rejected", "unsupported glob metacharacter")

    # R5: Bogus pinned_revision fails closed unless allow_shallow=True, and mutable git refs ALWAYS fail closed.
    checks += 1
    pin_err = _check_git_pinned_source(REPO_ROOT, "0" * 40, "benchmarks/HotPolyBenchmark.lean", allow_shallow=False)
    if not pin_err or "not found in git object database" not in pin_err:
        failures.append(f"fail-closed-git-pin: expected rejection of 0*40 rev (got {pin_err!r})")
    for mutable_ref in ("HEAD", "main", "HEAD~1"):
        checks += 1
        merr = _check_git_pinned_source(REPO_ROOT, mutable_ref, "benchmarks/HotPolyBenchmark.lean", allow_shallow=True)
        if not merr or "40-character lowercase hex commit SHA" not in merr:
            failures.append(f"mutable-git-ref-{mutable_ref}: expected rejection (got {merr!r})")
    mutate("workload",
           lambda r: r["inputs"].update(pinned_revision="HEAD"),
           "workload-schema-rejects-mutable-ref", "does not match pattern")

    # R3 extra: string literal "theorem passSound" rejected; raw string r#"..."# rejected;
    # char literal '"' handled; trailing apostrophe and Unicode subscript preserved (not truncated).
    checks += 1
    fake_str_src = 'namespace Example\ndef note := "theorem passSound"\nend Example\n'
    fqn_fake, _ = _effective_lean_fqn_at(fake_str_src, 2)
    if fqn_fake is not None:
        failures.append(f"string-literal-theorem-spoof: expected None, got {fqn_fake!r}")
    checks += 1
    raw_str_src = 'namespace Example\ndef note := r#"a single " inside\ntheorem passSound : True := trivial\n"#\nend Example\n'
    fqn_raw, _ = _effective_lean_fqn_at(raw_str_src, 3)
    if fqn_raw is not None:
        failures.append(f"raw-string-theorem-spoof: expected None, got {fqn_raw!r}")
    checks += 1
    char_lit_src = "namespace Example\ndef q : Char := '\"'\ntheorem afterQuote : True := trivial\nend Example\n"
    fqn_char, _ = _effective_lean_fqn_at(char_lit_src, 3)
    if fqn_char != "Example.afterQuote":
        failures.append(f"char-literal-quote-handling: expected 'Example.afterQuote', got {fqn_char!r}")
    checks += 1
    prime_src = "namespace Example\n@[simp] theorem passSound' : True := trivial\nend Example\n"
    fqn_prime, _ = _effective_lean_fqn_at(prime_src, 2)
    if fqn_prime != "Example.passSound'":
        failures.append(f"apostrophe-theorem-truncation: expected 'Example.passSound\\'', got {fqn_prime!r}")
    checks += 1
    unicode_src = "namespace Example\ntheorem passSound\u2081 : True := trivial\nend Example\n"
    fqn_unicode, _ = _effective_lean_fqn_at(unicode_src, 2)
    if fqn_unicode != "Example.passSound\u2081":
        failures.append(f"unicode-identifier-truncation: expected 'Example.passSound\\u2081', got {fqn_unicode!r}")

    # Schema structural sanity: object keywords on array schema rejected, and hardware_targets enums/types enforced.
    checks += 1
    misplaced_array_schema = json.loads(json.dumps(schemas["verification_coverage"]))
    misplaced_array_schema["properties"]["hardware_targets"] = {
        "type": "array",
        "required": ["target"],
        "properties": {"target": {"type": "string"}},
    }
    if not any("object keywords" in e for e in check_schema_definition(misplaced_array_schema, "verification_coverage.schema.json")):
        failures.append("array-with-object-keywords: expected schema definition error")
    checks += 1
    typeless_minitems_schema = json.loads(json.dumps(schemas["verification_coverage"]))
    typeless_minitems_schema["properties"]["hardware_targets"] = {"minItems": 1}
    if not any("array keywords" in e for e in check_schema_definition(typeless_minitems_schema, "verification_coverage.schema.json")):
        failures.append("typeless-minitems-schema: expected schema definition error")
    checks += 1
    multichar_escape_src = (
        'namespace Example\n'
        'def hexQuote : Char := \'\\x22\'\n'
        'def swallowProbe : String := "namespace Fake1 \'"\n'
        'def multiStr : String := "line1 \\"namespace Fake2\\"\n'
        'line2 \\\\" -- still in string?"\n'
        'theorem afterHexCharAndMultiline : True := trivial\n'
        'end Example\n'
    )
    stripped_mc = _strip_lean_comments(multichar_escape_src)
    fqn_mc, _ = _effective_lean_fqn_at(multichar_escape_src, 6)
    if "\\x22" in stripped_mc or "Fake1" in stripped_mc or "Fake2" in stripped_mc or fqn_mc != "Example.afterHexCharAndMultiline":
        failures.append(f"multichar-char-escape-and-multiline-string: expected blanked escapes and 'Example.afterHexCharAndMultiline', got {fqn_mc!r}")
    mutate("verification_coverage",
           lambda r: r["hardware_targets"][0].update(status="fantasy"),
           "bad-hw-target-status-enum", "not in enum")
    mutate("verification_coverage",
           lambda r: r["hardware_targets"][0].update(verification_level="L9"),
           "bad-hw-target-level-enum", "not in enum")
    mutate("verification_coverage",
           lambda r: r["hardware_targets"][0].update(checked_artifact="yes"),
           "bad-hw-target-bool-type", "expected type")

    # Confidence 0 with measured=true rejected on candidate and optimization.
    mutate("candidate_record",
           lambda r: r["hypothesis_expected_impact"].update(confidence_0_1=0),
           "confidence-0-measured-candidate", "confidence_0_1 == 0")
    mutate("optimization",
           lambda r: r["expected_impact_hypothesis"].update(confidence_0_1=0) or r["measured_results"].update(measured=True, records=["BENCH-EXAMPLE-ONE"]),
           "confidence-0-measured-optimization", "confidence_0_1 == 0")

    # Hardware target coverage requirement (all capability fields per target).
    mutate("verification_coverage",
           lambda r: r["hardware_targets"][0].pop("simd_capability"),
           "missing-simd-capability", "missing required field 'simd_capability'")

    if failures:
        for failure in failures:
            print(f"SELF-TEST FAIL {failure}", file=sys.stderr)
        print(f"self-test failed: {len(failures)} of {checks} checks", file=sys.stderr)
        return 1
    print(f"self-test ok: {checks} checks")
    return 0


def main(argv: list[str]) -> int:
    flags = set(argv[1:])
    unknown = flags - {"--self-test", "--write-index", "--check-index", "--allow-shallow"}
    if unknown:
        print(f"unknown arguments: {sorted(unknown)}", file=sys.stderr)
        return 2

    if "--self-test" in flags:
        return run_self_test()

    records, errors = load_records(allow_shallow=("--allow-shallow" in flags))
    if errors:
        for error in errors:
            print(f"ERROR {error}", file=sys.stderr)
        print(f"registry validation failed: {len(errors)} error(s)", file=sys.stderr)
        return 1
    total = sum(len(v) for v in records.values())
    if "--write-index" in flags:
        INDEX_PATH.write_text(render_index(records), encoding="utf-8")
        print(f"wrote {INDEX_PATH.relative_to(REGISTRY.parent)}")
    if "--check-index" in flags:
        if not INDEX_PATH.exists():
            print("ERROR registry/INDEX.md missing; run --write-index", file=sys.stderr)
            return 1
        expected = render_index(records)
        actual = INDEX_PATH.read_text(encoding="utf-8")
        if actual != expected:
            print("ERROR registry/INDEX.md is stale; run --write-index", file=sys.stderr)
            return 1
    print(f"registry validation ok: {total} record(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
