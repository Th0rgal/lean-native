#!/usr/bin/env python3
"""Proof & Verification Observatory collector (G5 + G3 Target Capability Matrix, M1).

Deterministic, stdlib-only inventory of the lean-native verification evidence at a pinned
git revision. Emits:

  observatory/evidence/verification_observatory.json  (schema lean-native.verification_coverage.v1)
  observatory/REPORT.md
  observatory/README.md

Modes:
  --self-test   enforce the epistemic-honesty rules and evidence cross-checks (fail closed)
  --write       (re)generate the three artifacts
  --check       regenerate and byte-compare against the committed artifacts
  (no flags)    print a compact summary

Epistemic honesty rules (enforced by --self-test):
  1. Independent stage percentages are NEVER added or averaged to estimate end-to-end
     verification. End-to-end claims come only from composed workloads with explicit
     denominators.
  2. Theorem counts, Lean file counts and proof LOC are kernel-hygiene inventory under
     `axiom_audit`, never the principal measure of correctness. Semantic coverage is
     reported strictly by explicit denominators: `declaration_census` (syntactic
     eligibility), `stage_contracts` (conditional theorems + unresolved premises,
     including whole-module closure), and `composed_workloads` (end-to-end semantic
     spans such as SipRound and inc64).
  3. Every hardware target is evaluated across the 8 G3 distinctions with honest
     statuses from {verified, partial, simulator_only, in_flight_wave, unsupported,
     not_measured}; unsupported and unverified regions stay prominently visible.
  4. Generated artifacts contain no private machine IDs and no credentials.

The collector is additive-only by design: it reads repository evidence and writes
nothing outside observatory/**. It auto-discovers scripts/check_*_sync.py gates and
LeanNative/{AMDGPU,SPIRV,GPU}/ target directories so Waves 2-5 merges keep working
without collector edits.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path

OBS_ROOT = Path(__file__).resolve().parent
REPO_ROOT = OBS_ROOT.parent
EVIDENCE_DIR = OBS_ROOT / "evidence"
JSON_PATH = EVIDENCE_DIR / "verification_observatory.json"
REPORT_PATH = OBS_ROOT / "REPORT.md"
README_PATH = OBS_ROOT / "README.md"

SCHEMA_VERSION = "lean-native.verification_coverage.v1"

TOP_LEVEL_KEYS = [
    "schema_version",
    "git_revision",
    "continuity_tree_sha256",
    "evidence_tree_sha256",
    "axiom_audit",
    "trusted_base",
    "coverage_dimensions",
    "hardware_targets",
    "external_bridges",
    "open_gaps",
    "reproduction_commands",
]

G3_DISTINCTIONS = [
    "implemented_lowering",
    "compiles",
    "simulator_or_interpreter",
    "hardware_execution",
    "differential_testing",
    "formal_semantic_evidence",
    "binary_or_artifact_validation",
    "remaining_external_assumptions",
]

TARGET_ORDER = [
    "x86_64",
    "aarch64",
    "riscv32_64",
    "llvm_ir",
    "nvidia_cuda",
    "amdgpu",
    "apple_metal",
    "spirv",
    "tpu_stablehlo",
    "embedded_mcu",
]

STATUS_VALUES = {
    "verified",
    "partial",
    "simulator_only",
    "in_flight_wave",
    "unsupported",
    "not_measured",
}

STATUS_LEGEND = {
    "verified": "kernel-checked theorem or committed pinned evidence establishes this distinction at this revision (scope in note)",
    "partial": "committed evidence exists but with explicit open scope recorded in the note",
    "simulator_only": "evidence exists only through an in-repo simulator/evaluator; no hardware involved",
    "in_flight_wave": "a wave is actively adding this; verification status not yet measured by the observatory",
    "unsupported": "no implementation exists at this revision",
    "not_measured": "the observatory has no evidence source for this distinction at this revision",
}

COMPOSITION_RULE = (
    "Stage percentages and theorem counts are independent and conditional. They must NEVER be "
    "added or averaged to estimate end-to-end verification. End-to-end claims come only from "
    "composed_workloads with explicit denominators, and only from the stage that actually "
    "discharges them."
)

FORBIDDEN_COMPOSITE_KEY_SUBSTRINGS = [
    "end_to_end_percent",
    "combined_percent",
    "average_percent",
    "overall_percent",
    "aggregate_percent",
    "weighted_percent",
    "mean_coverage",
    "sum_of_stages",
    "total_coverage_pct",
    "overall_coverage",
    "total_coverage",
    "combined_coverage",
    "composite_coverage",
    "aggregate_coverage",
    "overall_score",
]

FORBIDDEN_SECRET_PATTERNS = [
    "/" + "var/lib/orb-" + "node",
    "/" + "var/lib/sandboxed-" + "node",
    "/home/",
    "/Users/",
    "orb-mac-tether",
    "dgx-" + "spark",
    "managed-" + "mm",
    "nip" + "pur",
    "ash" + "ur",
    "umb" + "rel",
    "lease_token",
    "api_key",
    "apikey",
    "ghp_",
    "github_pat_",
    "AKIA",
    "BEGIN RSA PRIVATE KEY",
    "BEGIN OPENSSH PRIVATE KEY",
    "password",
]
UUID_V4_LIKE_RE = re.compile(r"\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b", re.I)

FUTURE_TARGET_DIRS = {
    "amdgpu": "AMDGPU",
    "spirv": "SPIRV",
    "nvidia_cuda": "GPU",
}

BRIDGE_CURATION = {
    "check_runtime_abi_sync.py": {
        "category": "internal_abi_gate",
        "purpose": (
            "1-to-1 C-ABI signature agreement between LeanNative/Backend/RuntimeAbi.lean and "
            "runtime/lean_native_rt.c (parameter counts and ABI slot types)."
        ),
        "upstream": None,
    },
    "check_lean_mlir_bridge_sync.py": {
        "category": "external_bridge",
        "purpose": (
            "Byte-identical synchronization of TargetIR and LLVMAst Syntax/Eval with the "
            "opencompl/lean-mlir InstCombine bisimulation package, plus upstream commit pins."
        ),
        "upstream": "opencompl/lean-mlir",
    },
    "check_lnsym_bridge_sync.py": {
        "category": "external_bridge",
        "purpose": (
            "Byte-identical mirror of the LNSym namespace (Backend/Semantics.lean) and clmul64 "
            "(IR/Types.lean) with the leanprover/LNSym Arm64 formal bisimulation package."
        ),
        "upstream": "leanprover/LNSym",
    },
    "check_sail_riscv_bridge_sync.py": {
        "category": "external_bridge",
        "purpose": (
            "Byte-identical mirror of riscvDivU64Spec/riscvRemU64Spec and clmul64 with the "
            "opencompl/sail-riscv-lean RV64IM/Zbc formal bisimulation package."
        ),
        "upstream": "opencompl/sail-riscv-lean",
    },
    "check_lachesis_bridge_sync.py": {
        "category": "external_bridge",
        "purpose": (
            "Byte-identical mirror of CUDA Syntax/Eval/LachesisBridge slices with the "
            "builtin-pb/lachesis PTX weak-memory certification package, plus bridgedTheorems "
            "audit (>= 8 theorems, zero sorryAx/native_decide)."
        ),
        "upstream": "builtin-pb/lachesis",
    },
}

VERIFICATION_PACKAGE_KINDS = {
    "continuity": "proof_continuity_inventory",
    "c2-lake-packages": "verified_fixture_package",
    "lean-mlir-bridge": "external_bridge",
    "lnsym-bridge": "external_bridge",
    "sail-riscv-bridge": "external_bridge",
    "lachesis-bridge": "external_bridge",
    "con-leche-bridge": "replay_audit_bridge",
    "rv32-sail": "sail_model_refinement",
    "h31-recursive-corpus": "recursive_corpus_research",
}

REQUIRED_UNVERIFIED_REGION_IDS = [
    "float-float32-not-native",
    "multithreaded-mrc-negative",
    "diverging-and-stuck-runs",
    "general-expr-to-lcnf",
    "clang-outside-elf-tv-cone",
    "cuda-no-device-execution",
    "metal-paravirtual-device-only",
    "gpu-general-refineson",
    "wave4-isa-lowering-not-started",
    "wave3-dogfood-outside-audit",
    "stock-emitc-io-harness",
    "metal-tpu-embedded-outside-audit",
]

REGION_EVIDENCE_ANCHORS = {
    "float-float32-not-native": ("docs/WAVE1_CENSUS_RECEIPT.json", "lean-ui"),
    "multithreaded-mrc-negative": ("TRUSTED.md", "Not tested"),
    "diverging-and-stuck-runs": ("docs/VERIFICATION.md", "divergence equivalence"),
    "general-expr-to-lcnf": ("verification/continuity/report.py", "gap-frontend-lcnf-semantics"),
    "clang-outside-elf-tv-cone": ("verification/continuity/report.py", "gap-general-clang-x86-translation-validation"),
    "cuda-no-device-execution": ("SPEC_CARDS/WAVE2_GPU_CUDA.md", "OPEN"),
    "metal-paravirtual-device-only": (".github/workflows/metal-device-smoke.yml", "macos-15"),
    "gpu-general-refineson": ("SPEC_CARDS/WAVE2_GPU_CUDA.md", "general Gate 2"),
    "wave4-isa-lowering-not-started": ("docs/ROADMAP_V3.md", "Not started"),
    "wave3-dogfood-outside-audit": ("SPEC_CARDS/WAVE3_CERTIFIED_OPTIMIZATION.md", "Wave3Dogfood"),
    "stock-emitc-io-harness": ("verification/continuity/report.py", "gap-stock-emitc-io-harness"),
    "metal-tpu-embedded-outside-audit": ("LeanNative/Proofs/AxiomAudit.lean", "pureKernelTheorems"),
}


def git(*args: str) -> str:
    return subprocess.check_output(["git", "-C", str(REPO_ROOT), *args], text=True).strip()


def git_revision() -> str:
    rev = git("rev-parse", "HEAD")
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise ValueError(f"git rev-parse HEAD did not return a 40-char sha: {rev!r}")
    return rev


def is_ancestor(candidate: str, descendant: str) -> bool:
    try:
        subprocess.check_call(
            ["git", "-C", str(REPO_ROOT), "merge-base", "--is-ancestor", candidate, descendant],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        return True
    except subprocess.CalledProcessError:
        return False


def compute_evidence_tree_sha256() -> str:
    """Deterministic SHA-256 over all tracked paths and working-tree bytes outside observatory/ and site/."""
    raw = subprocess.check_output(
        ["git", "-C", str(REPO_ROOT), "ls-files", "-z", "--", ".", ":(exclude)observatory", ":(exclude)site"]
    )
    outer = hashlib.sha256()
    for entry in sorted(p for p in raw.decode("utf-8").split("\0") if p):
        target = REPO_ROOT / entry
        if target.is_symlink():
            kind = "symlink"
            digest = hashlib.sha256(os.readlink(target).encode("utf-8")).hexdigest()
        elif target.is_file():
            kind = "file"
            digest = hashlib.sha256(target.read_bytes()).hexdigest()
        else:
            kind = "missing"
            digest = "0" * 64
        outer.update(f"{kind}\0{entry}\0{digest}\n".encode("utf-8"))
    return outer.hexdigest()


def load_continuity():
    """Import verification/continuity/report.py as the single source of reviewed truth."""
    path = REPO_ROOT / "verification" / "continuity" / "report.py"
    if not path.is_file():
        raise FileNotFoundError(f"missing continuity evidence module: {path}")
    spec = importlib.util.spec_from_file_location("lean_native_continuity_report", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def parse_pure_kernel_theorems() -> list[str]:
    text = (REPO_ROOT / "LeanNative" / "Proofs" / "AxiomAudit.lean").read_text(encoding="utf-8")
    match = re.search(r"def pureKernelTheorems\s*:\s*List Name\s*:=\s*\[(.*?)\n  \]", text, re.S)
    if match is None:
        raise ValueError("could not parse pureKernelTheorems in LeanNative/Proofs/AxiomAudit.lean")
    return re.findall(r"``([A-Za-z0-9_.']+)", match.group(1))


def theorem_family(name: str) -> str:
    parts = name.split(".")
    if len(parts) >= 3:
        return ".".join(parts[1:3])
    return parts[1] if len(parts) == 2 else parts[0]


def collect_axiom_audit(cont) -> dict:
    names = parse_pure_kernel_theorems()
    unique = sorted(set(names))
    families: dict[str, int] = {}
    for name in unique:
        families[theorem_family(name)] = families.get(theorem_family(name), 0) + 1
    audit_text = (REPO_ROOT / "LeanNative" / "Proofs" / "AxiomAudit.lean").read_text(encoding="utf-8")
    bvdecide_present = "bvDecideTheorems" in audit_text
    ratchet = cont.trust_ratchet_counts()
    return {
        "role": "kernel_hygiene_inventory",
        "not_a_correctness_measure": True,
        "note": (
            "Theorem counts measure kernel hygiene (how much is registered in the pure-kernel "
            "axiom audit), NOT semantic correctness. Semantic coverage lives under "
            "coverage_dimensions with explicit denominators. Do not scale or combine these "
            "counts into any coverage estimate."
        ),
        "source": "LeanNative/Proofs/AxiomAudit.lean",
        "pure_kernel_theorem_entries": len(names),
        "pure_kernel_theorem_unique": len(unique),
        "duplicate_entries": len(names) - len(unique),
        "families": dict(sorted(families.items())),
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "bv_decide_theorems": 0 if not bvdecide_present else None,
        "bv_decide_removed": not bvdecide_present,
        "trust_ratchet": {
            "limits": dict(cont.TRUST_RATCHET),
            "current": {k: ratchet[k] for k in sorted(ratchet)},
        },
        "enforcement": {
            "command": "#verify_lean_native_axioms (runs when LeanNativeProofs is built)",
            "mechanism": (
                "Lean.collectAxioms per registered theorem plus a direct ConstantInfo cone walk; "
                "fails closed on duplicates, missing theorems, non-standard axioms, and "
                "executable-cone violations."
            ),
            "evidence": ["LeanNative/Proofs/AxiomAudit.lean", "LeanNative/Tests/ZeroBvSpecLock.lean"],
        },
    }


def collect_trusted_base(cont) -> dict:
    text = (REPO_ROOT / "TRUSTED.md").read_text(encoding="utf-8")
    if "\n## Not trusted\n" not in text:
        raise ValueError("TRUSTED.md missing '## Not trusted' boundary heading")
    trusted_body, not_trusted = text.split("\n## Not trusted\n", 1)
    sections = [ln[3:].strip() for ln in trusted_body.splitlines() if ln.startswith("## ")]
    subsections = [ln[4:].strip() for ln in trusted_body.splitlines() if ln.startswith("### ")]
    entries = [
        {"path": path, "lines": int(lines)}
        for path, lines in re.findall(r"^`([^`]+)`,\s+(\d+)\s+lines\b", trusted_body, re.M)
    ]
    ratchet = cont.trust_ratchet_counts()
    not_trusted_items: list[str] = []
    for raw_ln in not_trusted.splitlines():
        if raw_ln.startswith("- "):
            not_trusted_items.append(raw_ln[2:].strip())
        elif raw_ln.startswith(("  ", "\t")) and raw_ln.strip() and not_trusted_items:
            not_trusted_items[-1] = not_trusted_items[-1] + " " + raw_ln.strip()
        elif raw_ln.startswith("## "):
            break
    not_trusted_items = [item.rstrip(",.") for item in not_trusted_items]
    return {
        "policy": (
            "Everything lean-native trusts beyond the pure Lean kernel is listed in TRUSTED.md "
            "with exact line counts; 'lean-native lint' enforces trusted-listed/trusted-size and "
            "the no-sorry / no-forbidden-tcb rules."
        ),
        "trusted_sections": sections,
        "trusted_subsections": subsections,
        "trusted_file_entries": entries,
        "not_trusted_kernel_checked": not_trusted_items,
        "ratchet": {
            "limits": dict(cont.TRUST_RATCHET),
            "current": {k: ratchet[k] for k in sorted(ratchet)},
        },
        "architecture_doc": "docs/TRUSTED_BASE.md",
    }


def collect_declaration_census() -> dict:
    receipt = json.loads((REPO_ROOT / "docs" / "WAVE1_CENSUS_RECEIPT.json").read_text(encoding="utf-8"))
    projects = []
    for project in receipt["projects"]:
        proved = int(project["proved"])
        fallback = int(project["fallback"])
        denominator = proved + fallback
        recomputed = round(100.0 * proved / denominator, 2) if denominator else 0.0
        if abs(recomputed - float(project["coverage_pct"])) > 0.011:
            raise ValueError(
                f"census receipt coverage_pct mismatch for {project['project']}: "
                f"recorded {project['coverage_pct']} vs recomputed {recomputed}"
            )
        projects.append({
            "project": project["project"],
            "repo": project["repo"],
            "commit": project["commit"],
            "modules": int(project["modules"]),
            "numerator": proved,
            "denominator": denominator,
            "fallback": fallback,
            "coverage_pct": float(project["coverage_pct"]),
            "denominator_kind": "syntactic_eligibility",
            "acceptance": list(project["acceptance"]),
            "above_threshold": bool(project["above_threshold"]),
            "fallback_reasons": dict(project["fallback_reasons"]),
            "missing_runtime_shims": dict(project["missing_runtime_shims"]),
        })

    card = (REPO_ROOT / "SPEC_CARDS" / "WAVE1_COMPILER_COVERAGE.md").read_text(encoding="utf-8")
    table_row = re.compile(
        r"^\|\s*`?(lean-sys|lean-ui|\*\*Both\*\*)`?\s*\|(.+)\|\s*$", re.M
    )
    cell_num = re.compile(r"(\d+)(?:\s*\((\d+(?:\.\d+)?)%\))?")
    projection = []
    for match in table_row.finditer(card):
        repo = match.group(1).replace("**", "").strip("`")
        cells = [cell_num.findall(cell) for cell in match.group(2).split("|")]
        if len(cells) != 8 or any(not c for c in cells):
            raise ValueError(f"could not parse census projection row for {repo}")
        def num(cell_list):
            return int(cell_list[0][0]), (float(cell_list[0][1]) if cell_list[0][1] else None)
        exec_decls, _ = num(cells[0])
        baseline, baseline_pct = num(cells[1])
        projected, projected_pct = num(cells[7])
        projection.append({
            "repo": repo,
            "exec_decls": exec_decls,
            "baseline_clean": {
                "numerator": baseline,
                "denominator": exec_decls,
                "pct": baseline_pct,
            },
            "rejection_classes": {
                "io_est": int(cells[2][0][0]),
                "closure": int(cells[3][0][0]),
                "byte_array_or_array": int(cells[4][0][0]),
                "string_literal": int(cells[5][0][0]),
                "big_nat": int(cells[6][0][0]),
            },
            "projected_wave1_upper_bound": {
                "numerator": projected,
                "denominator": exec_decls,
                "pct": projected_pct,
            },
            "denominator_kind": "syntactic_eligibility_projection",
        })
    if not projection:
        raise ValueError("no census projection rows parsed from SPEC_CARDS/WAVE1_COMPILER_COVERAGE.md")

    rows_text = (REPO_ROOT / "LeanNative" / "Driver" / "Wave1Rows.lean").read_text(encoding="utf-8")
    rows = [
        {"row": name, "description": desc}
        for name, desc in re.findall(r'name := "(R\d)"\s*\n\s*description := "([^"]+)"', rows_text)
    ]
    if len(rows) != 4:
        raise ValueError(f"expected 4 Wave 1 row programs, parsed {len(rows)}")

    return {
        "denominator_kind": "syntactic_eligibility",
        "note": (
            "Census numbers count syntactic admission eligibility (assembleModule + "
            "lowerDeclToFn), i.e. which declarations the native pipeline could accept. They "
            "are NOT semantic correctness. The rejection-projection table is an upper-bound "
            "pre-filter: a declaration counted under one class may hit a later rejection. "
            "Never combine these percentages with stage_contracts or composed_workloads."
        ),
        "wave1_realworld_receipt": {
            "source": "docs/WAVE1_CENSUS_RECEIPT.json",
            "schema": receipt["schema"],
            "lean_native_base_commit": receipt["lean_native_base_commit"],
            "backend": receipt["backend"],
            "command": receipt["command"],
            "ok": bool(receipt["ok"]),
            "projects": projects,
        },
        "rejection_projection": {
            "source": "SPEC_CARDS/WAVE1_COMPILER_COVERAGE.md",
            "rows": projection,
        },
        "wave1_row_programs": {
            "source": "LeanNative/Driver/Wave1Rows.lean",
            "rows": rows,
            "differential": (
                "lean-native self-test builds each row and requires stdout to equal "
                "`lean --run` on the same source, bit for bit."
            ),
        },
    }


def collect_stage_contracts(cont) -> dict:
    boundaries = {}
    for key, parents, module, name, src, dst, needs, check, trust, risk, close in cont.EDGES:
        contracts = [
            {"module": f"LeanNative/{m}.lean", "theorem": n} for m, n in cont.CONTRACTS.get(key, [])
        ]
        slice_level = "L0"
        slice_proofs = []
        if key in cont.SLICE_INSTANCES:
            slice_level = cont.SLICE_INSTANCES[key][0]
            slice_proofs = [
                {"module": f"LeanNative/{m}.lean", "theorem": n}
                for m, n in cont.SLICE_INSTANCES[key][1]
            ]
        denominator = {
            "front": "no declaration is discharged: Lean source elaboration is trusted (L0 frontend TCB)",
            "lcnf": "no declaration is discharged: .impure LCNF operational semantics is an open obligation (L0)",
            "ingest": "all 8 SipRound & SipMain declarations (IngestCert.validateDecl) for the slice; conforming fragment only",
            "opt": "selected SipRound slice cone (arbitrary 64-bit UInt64 pairs for pipeOwnOK/pipeOwnAdm)",
            "cone": "selected SipRound slice cone (live SipMain.lean selected-cone equality)",
            "lower": "selected SipRound slice cone (scalar call-closed DAG fragment)",
            "heap": "boxed UInt64 slice cells (abstract ObjShims oracle; parsed lean.h core shims)",
            "attrs": "selected SipRound slice cone (.x86_64 narrow conventions)",
            "print": "selected SipRound slice cone (universal LLVMAst.execFn == spec for all 2^128 pairs)",
            "stock": "no declaration observed offline; L4 only with an authenticated artifact receipt",
            "object": "no declaration observed offline; L4 slice .text only with an authenticated artifact receipt",
            "link": "no declaration observed offline; L4 only with an authenticated artifact receipt",
            "run": "no declaration observed offline; L4 only with an authenticated artifact receipt",
        }[key]
        boundaries[key] = {
            "upstream": list(parents),
            "slice_level_offline": slice_level,
            "slice_level_with_authenticated_receipt": "L4" if key in cont.L4_ONLY_NODES else slice_level,
            "observed_offline": False,
            "tcb": trust,
            "risk": risk,
            "source": src,
            "target": dst,
            "requires": needs,
            "mechanism": check,
            "implementation": f"LeanNative/{module}.lean" if module else None,
            "conditional": True,
            "denominator": denominator,
            "contract_theorems": contracts,
            "contract_theorem_count": len(contracts),
            "slice_instance_theorems": slice_proofs,
            "slice_instance_theorem_count": len(slice_proofs),
            "unresolved_premises": [close],
        }
    return {
        "denominator_kind": "conditional_theorems_and_unresolved_premises",
        "composition_rule": COMPOSITION_RULE,
        "note": (
            "Each stage theorem is conditional: it holds for the slice fragment and premises "
            "listed in the continuity map, with the unresolved closure criterion recorded per "
            "stage. Levels mirror verification/continuity/report.py (offline, no artifact "
            "receipt): front/lcnf L0, ingest L1, heap L2, opt/cone/lower/attrs/print L3, "
            "stock/object/link/run L0 until an authenticated continuity.artifact.v1 receipt "
            "exists (none is committed at this revision)."
        ),
        "boundaries": boundaries,
        "whole_module_closure": {
            "per_declaration": "assembleModule + lowerDeclToFn (census default acceptance)",
            "whole_module": "lowerModuleChecked / verifyModuleRoundtrip (census --roundtrip, build-exe)",
            "evidence": ["LeanNative/Driver/Census.lean", "LeanNative/Driver/BuildExe.lean"],
            "note": (
                "Per-declaration syntactic eligibility does not imply whole-module closure; "
                "report both separately and never derive a composed percentage from them."
            ),
        },
        "certified_paths_offline": [
            {
                "id": "lnir0_to_emitted_llvm_ir",
                "maturity_level": "L3",
                "root_declarations": ["l_sipRoundV1", "l_rotl64Sip", "l_sipRoundV0"],
                "unverified_upstream_tcb": ["front", "lcnf", "ingest (L1 syntactic IngestCert only)"],
                "residual_trust": ["kernel", "abi"],
            }
        ],
        "certified_paths_with_receipt": "lnir0_to_validated_x86_64_elf (L4) requires an authenticated receipt; see reproduction_commands",
    }


def collect_composed_workloads(cont) -> dict:
    return {
        "denominator_kind": "end_to_end_semantic_spans",
        "composition_rule": COMPOSITION_RULE,
        "note": (
            "These are the only end-to-end semantic spans. Each states its own denominator; "
            "none may be derived by combining stage percentages."
        ),
        "sip_round_slice": {
            "fixture": cont.SIP,
            "root_declaration": "l_sipRoundV1",
            "helper_declaration": "l_rotl64Sip",
            "ingest_syntactic_declarations": 8,
            "l3_certified_roots": ["l_sipRoundV1", "l_rotl64Sip", "l_sipRoundV0"],
            "l4_receipt_bound_roots": ["l_sipRoundV1", "l_rotl64Sip"],
            "denominator": (
                "8 L1 syntactically validated ingest declarations across SipRound.lean & SipMain.lean; "
                "3 L3 certified LLVM roots (l_sipRoundV1, l_rotl64Sip, l_sipRoundV0, retaining L1 ingest as upstream trust); "
                "2 receipt-bound L4 x86-64 ELF .text roots (l_sipRoundV1, l_rotl64Sip)"
            ),
            "program_sha256": cont.PROGRAM,
            "offline_level": "L3 certified path lnir0_to_emitted_llvm_ir (all 2^128 UInt64 pairs)",
            "l4_level": (
                "requires an authenticated continuity.artifact.v1 receipt generated by "
                "verification/continuity/validate_artifact.py --require-l4; no receipt is "
                "committed at this revision, so offline stock/object/link/run remain L0"
            ),
            "entry_semantics": "LNIR0 / OmniEval on production-ingested sipRoundRawModule",
            "exit_semantics": (
                "LLVMAst.parseModule/ExtAttrs.emitModuleLLVMExtAttr? (L3); validated Linux "
                "x86-64 ELF with kernel-decoded .text (L4, receipt-bound)"
            ),
            "boxed_companion_slice": (
                "sipRoundV1Boxed_emitted_llvm_bytemem_correct proves emitted LLVM ByteMem "
                "simulation conditional on ObjShims oracle + HeapMemS (heap stage remains L2 "
                "offline pending 8-byte <lean/lean.h> header and parsed shim reconciliation)"
            ),
            "evidence": [
                "verification/continuity/report.py",
                "verification/continuity/validate_artifact.py",
                "LeanNative/Proofs/Continuity/SipRoundSlice.lean",
                "LeanNative/Tests/ContinuitySliceTests.lean",
                cont.SIP,
            ],
        },
        "inc64": {
            "span": "LCNF ingest -> LCNFEval/OmniEval simulation -> LLVM emit, end to end",
            "denominator": "the inc64 declaration (positive) and del (rejection witness)",
            "theorems": [
                "LeanNative.Proofs.Continuity.inc64_lcnf_emitted_end_to_end",
                "LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn",
                "LeanNative.Proofs.Continuity.del_lcnf_rejected_both",
            ],
            "evidence": [
                "LeanNative/Proofs/Continuity/IngestEmitContinuity.lean",
                "LeanNative/Tests/IngestEmitSpecLock.lean",
            ],
        },
        "wave1_row_programs": {
            "span": "R1 closures, R2 exclusive sets, R3 slices/COW push, R4 IO/world erasure",
            "denominator": "4 row programs, each compared bit-for-bit against `lean --run`",
            "differential": "lean-native self-test (CI Tier-0 row-4 gate with falsifying witness)",
            "evidence": [
                "LeanNative/Driver/Wave1Rows.lean",
                ".github/workflows/ci.yml",
            ],
        },
        "rv32_signer_corpus": {
            "span": "unified Sail signer lifecycle: capture, sealed snapshot, multi-step refinement",
            "denominator": "RV32Permissions.run / mappedRun refinement over the pinned Lean_RV32D Sail model",
            "theorems": [
                "refine_run (verification/rv32-sail/SignerStep.lean)",
                "refine_mappedRun (verification/rv32-sail/SignerMapped.lean)",
                "Retires.append (verification/rv32-sail/SignerUnified.lean)",
            ],
            "evidence": [
                "verification/rv32-sail/SignerUnified.lean",
                "verification/rv32-sail/SignerStep.lean",
                "verification/rv32-sail/SignerMapped.lean",
                "SPEC_CARDS/RV32_SAIL_UNIFIED.md",
            ],
        },
    }


def cell(status: str, note: str, evidence: list[str]) -> dict:
    return {"status": status, "note": note, "evidence": list(evidence)}


def hardware_matrix() -> dict[str, dict[str, dict]]:
    m: dict[str, dict[str, dict]] = {name: {} for name in TARGET_ORDER}

    m["x86_64"]["implemented_lowering"] = cell(
        "verified",
        "LNIR0 -> LLVMAst -> x86-64 SysV zeroext conventions; kernel-proven pipeline_lower_sim_fn, "
        "ext-attr continuity and emit continuity on the slice cone.",
        ["LeanNative/Backend/LLVMLower.lean", "LeanNative/Backend/ExtAttrs.lean",
         "LeanNative/IR/Types.lean", "LeanNative/Proofs/Continuity/AttrContinuity.lean"],
    )
    m["x86_64"]["compiles"] = cell(
        "verified",
        "clang -O3 hybrid build reproducibly exercised by Tier-0 CI (validate_artifact.py runs a "
        "real build-exe); clang/LLVM/linker remain TCB per TRUSTED.md.",
        [".github/workflows/ci.yml", "verification/continuity/validate_artifact.py", "TRUSTED.md"],
    )
    m["x86_64"]["simulator_or_interpreter"] = cell(
        "verified",
        "Pure-kernel variable-length x86-64 byte decoder plus fuel-bounded evaluator "
        "(X86Machine) and LLVMAst.execFn semantics.",
        ["LeanNative/Semantics/X86Machine.lean", "LeanNative/Backend/LLVMAst/Eval.lean"],
    )
    m["x86_64"]["hardware_execution"] = cell(
        "partial",
        "Live ELF execution, byte gates and the rot18 binary mutant are reproducible via "
        "validate_artifact.py --require-l4 and run in every Tier-0 CI job, but artifact receipts "
        "are ephemeral (RUNNER_TEMP) and none is committed at this revision, so the offline "
        "continuity report stays planned_only (stock/object/link/run L0 at rest).",
        [".github/workflows/ci.yml", "verification/continuity/validate_artifact.py",
         "verification/continuity/report.py"],
    )
    m["x86_64"]["differential_testing"] = cell(
        "verified",
        "Pinned vectors (1,2)->15032795139 and (2^64-1,1)->1073750016, 32+ deterministic PRNG "
        "property vectors, out-of-range rejection, and live byte-24 rot18 mutant controls in "
        "validate_artifact.py; kernel-proved equality for all 2^128 input pairs on slice kernels.",
        ["verification/continuity/validate_artifact.py",
         "LeanNative/Proofs/Continuity/SipRoundSlice.lean"],
    )
    m["x86_64"]["formal_semantic_evidence"] = cell(
        "partial",
        "Slice .text (29-byte l_sipRoundV1, 17-byte l_rotl64Sip) decoded and proved equivalent "
        "in the pure kernel for all 2^128 inputs; general Clang -O2/-O3 output is NOT "
        "translation-validated (gap-general-clang-x86-translation-validation, L0 general).",
        ["LeanNative/Proofs/Continuity/X86TranslationValidation.lean",
         "LeanNative/Semantics/X86Machine.lean", "verification/continuity/report.py"],
    )
    m["x86_64"]["binary_or_artifact_validation"] = cell(
        "partial",
        "Slice .text bytes, ELF symbol partition and _lean_main relocation are validated "
        "mechanically; general Clang output is not decoded in-kernel.",
        ["verification/continuity/validate_artifact.py", "verification/continuity/report.py"],
    )
    m["x86_64"]["remaining_external_assumptions"] = cell(
        "partial",
        "All 7 TRUST classes remain (kernel, frontend, dispatch, runtime, abi, toolchain, host); "
        "the surface is enumerated in TRUSTED.md and ratcheted by TRUST_RATCHET, but clang "
        "outside the ELF-TV slice cone and the host/OS/CPU are fully trusted.",
        ["TRUSTED.md", "verification/continuity/report.py"],
    )

    m["aarch64"]["implemented_lowering"] = cell(
        "partial",
        "TargetArch.arm64 (aarch64-unknown-linux-gnu) triple/data layout exists; AAPCS64 leaves "
        "narrow-integer upper bits unspecified so Linux arm64 emits without zeroext "
        "(ExtAttrs returns the module unchanged); call-site ext-attr correctness is kernel-proved "
        "for x86-64 only (attrs closure criterion: validate against live arm64/riscv64/macos ABI).",
        ["LeanNative/IR/Types.lean", "LeanNative/Backend/ExtAttrs.lean",
         "verification/continuity/report.py"],
    )
    m["aarch64"]["compiles"] = cell(
        "partial",
        "Tier-1 CI builds LeanNative & Proofs natively on arm64 and runs lint + self-tests there "
        "(non-blocking); no arm64 native artifact validation.",
        [".github/workflows/ci.yml", "profiles/arm64_apple_m3.json"],
    )
    m["aarch64"]["simulator_or_interpreter"] = cell(
        "not_measured",
        "No in-repo arm64 machine model; the LNSym bridge carries upstream Arm64 bisimulation "
        "semantics (see external_bridges).",
        [],
    )
    m["aarch64"]["hardware_execution"] = cell(
        "partial",
        "Non-blocking Tier-1 ubuntu-24.04-arm job runs './.lake/build/bin/lean-native self-test', "
        "compiling and executing host-targeted arm64 hybrid binaries for Wave 1 rows R1-R4 plus "
        "a sentinel; no arm64 continuity artifact receipt is committed at this revision.",
        [".github/workflows/ci.yml", "LeanNative/Driver/Main.lean", "LeanNative/IR/Types.lean"],
    )
    m["aarch64"]["differential_testing"] = cell(
        "partial",
        "Tier-1 arm64 'lean-native self-test' compares host-compiled arm64 hybrid binaries on "
        "Wave 1 rows R1-R4 and sentinel outputs against expected values (non-blocking job).",
        [".github/workflows/ci.yml", "LeanNative/Driver/Main.lean"],
    )
    m["aarch64"]["formal_semantic_evidence"] = cell(
        "partial",
        "External Arm64 bisimulation bridge pinned at leanprover/LNSym (byte-identical mirror of "
        "the LNSym namespace and clmul64); this is model synchronization, not a pipeline "
        "correctness proof.",
        ["verification/lnsym-bridge/", "scripts/check_lnsym_bridge_sync.py"],
    )
    m["aarch64"]["binary_or_artifact_validation"] = cell(
        "unsupported",
        "No arm64 machine-code decoder or ELF validator at this revision.",
        [],
    )
    m["aarch64"]["remaining_external_assumptions"] = cell(
        "partial",
        "Toolchain (clang/LLVM for the aarch64 triple), host and kernel; the arm64 C ABI "
        "extension convention is not validated against live lowering.",
        ["TRUSTED.md", "LeanNative/Backend/ExtAttrs.lean"],
    )

    rv32_thm_count = sum(1 for n in parse_pure_kernel_theorems() if "RV32" in n)
    m["riscv32_64"]["implemented_lowering"] = cell(
        "partial",
        "Hosted riscv64 triple (LP64 zeroext) and embedded riscv32imac target exist; the RV32 "
        "verification corpus is a semantics/refinement track, not an LNIR0 lowering path. Wave 4 "
        "direct ISA lowering via checked register allocation (lnsym/sail-riscv bridges) is not "
        "started (docs/ROADMAP_V3.md).",
        ["LeanNative/IR/Types.lean", "LeanNative/Embedded/Targets.lean", "docs/ROADMAP_V3.md"],
    )
    m["riscv32_64"]["compiles"] = cell(
        "partial",
        "Tier-0 CI compiles and links bare-metal RV32 ELFs via 'clang-18 --target=riscv32-unknown-elf "
        "-fuse-ld=lld-18' in scripts/check_rv32_scalar.py and scripts/check_rv32_buffers.py; no "
        "hosted riscv64-linux CI build exists at this revision.",
        [".github/workflows/ci.yml", "scripts/check_rv32_scalar.py", "scripts/check_rv32_buffers.py"],
    )
    m["riscv32_64"]["simulator_or_interpreter"] = cell(
        "verified",
        "In-kernel RV32 semantics (RV32Scalar, RV32Permissions, RV32Kernels, ...) plus the "
        "verification/rv32-sail package refining the pinned generated Lean_RV32D Sail model "
        "(control flow, bare data memory, unified signer).",
        ["LeanNative/Semantics/RV32Scalar.lean", "verification/rv32-sail/",
         "scripts/check_rv32_sail_unified.sh"],
    )
    m["riscv32_64"]["hardware_execution"] = cell(
        "not_measured",
        "No RV32 hardware or emulator execution at this revision; RV32 relink/mutation checks "
        "run host-side on kernel images.",
        [],
    )
    m["riscv32_64"]["differential_testing"] = cell(
        "verified",
        "CI Tier-0 relinks RV32 scalar/buffer entries and rejects mutated images; spec cards "
        "record kernel-checked positive witnesses plus mutant refutations per RV32 workload.",
        ["scripts/test_rv32_linked.py", "scripts/check_rv32_buffers.py",
         "scripts/check_rv32_scalar.py", ".github/workflows/ci.yml"],
    )
    m["riscv32_64"]["formal_semantic_evidence"] = cell(
        "verified",
        f"{rv32_thm_count} RV32-named theorems registered in pureKernelTheorems; Sail refinement "
        "theorems (refine_run, refine_mappedRun) audited against {propext, Quot.sound} by "
        "scripts/check_rv32_sail_unified.sh; sail-riscv-bridge pins opencompl/sail-riscv-lean.",
        ["LeanNative/Proofs/AxiomAudit.lean", "verification/rv32-sail/Refinement.lean",
         "scripts/check_rv32_sail_unified.sh", "scripts/check_sail_riscv_bridge_sync.py"],
    )
    m["riscv32_64"]["binary_or_artifact_validation"] = cell(
        "partial",
        "RV32Leaf.lean implements decode32/decode16 instruction decoding with code-byte validation "
        "theorems, and scripts/check_rv32_scalar.py + scripts/test_rv32_linked.py validate ELF32 "
        "headers, PT_LOAD ranges, .text bytes, and mutated linked images; general RV64 ELF "
        "validation is not implemented.",
        ["LeanNative/Semantics/RV32Leaf.lean", "scripts/check_rv32_scalar.py",
         "scripts/test_rv32_linked.py"],
    )
    m["riscv32_64"]["remaining_external_assumptions"] = cell(
        "partial",
        "The generated Sail model (Lean_RV32D) is an external pinned artifact bridged by Sail "
        "extraction and replay gates; any future cross-build adds toolchain/host assumptions.",
        ["scripts/rv32_sail_common.sh", "SPEC_CARDS/RV32_SAIL_UNIFIED.md"],
    )

    m["llvm_ir"]["implemented_lowering"] = cell(
        "verified",
        "LNIR0 -> LLVMAst (13-constructor LNIR0.Code across 12 conceptual categories, VeIR-checked subset, S1 vbin vector lowering); "
        "ppModule roundtrip is kernel-proved.",
        ["LeanNative/Backend/LLVMLower.lean", "LeanNative/Backend/SimdLower.lean",
         "LeanNative/Backend/ExtAttrs.lean"],
    )
    m["llvm_ir"]["compiles"] = cell(
        "verified",
        "llvm-as and clang consume emitted .ll in CI (emit-llvm + llvm-as-18 acceptance); "
        "LLVM codegen remains TCB.",
        [".github/workflows/ci.yml", "verification/continuity/validate_artifact.py"],
    )
    m["llvm_ir"]["simulator_or_interpreter"] = cell(
        "verified",
        "LLVMAst.execFn semantics with parseModule inverse (ppModule_roundtrip, "
        "verifyModuleRoundtrip) and VeIR <-> LLVMAst agreement.",
        ["LeanNative/Backend/LLVMAst/Eval.lean", "LeanNative/Backend/LLVMAst/Parse.lean",
         "LeanNative/Backend/VeIRValidator.lean"],
    )
    m["llvm_ir"]["hardware_execution"] = cell(
        "not_measured",
        "LLVM IR is not hardware; host execution is accounted under the x86_64 row.",
        [],
    )
    m["llvm_ir"]["differential_testing"] = cell(
        "verified",
        "VeIR <-> LLVMAst agreement theorems (veir64_add_agrees_llvmAst and siblings) plus "
        "printer/parser inversion and poison-mutant refutation.",
        ["LeanNative/Proofs/VeIRValidatorProofs.lean", "LeanNative/Backend/VeIRValidator.lean"],
    )
    m["llvm_ir"]["formal_semantic_evidence"] = cell(
        "partial",
        "ppModule_roundtrip is kernel-proved for WellFormed modules and LLVMAst/TargetIR are "
        "byte-mirrored against opencompl/lean-mlir; LNIR0 -> LLVMAst lowering simulation covers "
        "the non-recursive scalar call-closed slice cone (report.py), leaving recursion, closures, "
        "and general modules open.",
        ["verification/lean-mlir-bridge/", "scripts/check_lean_mlir_bridge_sync.py",
         "LeanNative/Backend/LLVMAst/PP.lean", "verification/continuity/report.py"],
    )
    m["llvm_ir"]["binary_or_artifact_validation"] = cell(
        "partial",
        "Emitted .ll is hash-pinned in the L4 receipt schema (lnir_ll_sha256); IR-to-machine-code "
        "fidelity is the clang TCB.",
        ["verification/continuity/report.py"],
    )
    m["llvm_ir"]["remaining_external_assumptions"] = cell(
        "partial",
        "clang/LLVM codegen and linker (toolchain TCB) and the lean-mlir upstream model.",
        ["TRUSTED.md", "docs/TRUSTED_BASE.md"],
    )

    m["nvidia_cuda"]["implemented_lowering"] = cell(
        "partial",
        "map-shaped loops only (i32/i64 straight-line copy/add/sub/mul/band/bor/bxor); every "
        "other shape lowers to none (lowerMapKernel_none_of_rejected). The general RefinesOn "
        "gate is OPEN (SPEC_CARDS/WAVE2_GPU_CUDA.md).",
        ["LeanNative/CUDA/MapLower.lean", "LeanNative/CUDA/Proofs.lean",
         "SPEC_CARDS/WAVE2_GPU_CUDA.md"],
    )
    m["nvidia_cuda"]["compiles"] = cell(
        "verified",
        "Real NVIDIA ptxas 12.9.86 assembles all 5 emitted fixtures for sm_70 and sm_90 in CI "
        "with a negative control (sm_80 recorded as a local run in SPEC_CARDS/WAVE2_GPU_CUDA.md); "
        "assembler acceptance proves text validity, not semantics.",
        [".github/workflows/cuda-ptxas.yml", "LeanNative/CUDA/PTXFixtures.lean",
         "SPEC_CARDS/WAVE2_GPU_CUDA.md"],
    )
    m["nvidia_cuda"]["simulator_or_interpreter"] = cell(
        "verified",
        "evalPTXKernel SIMT evaluator with a data-race detector under one deterministic schedule "
        "(tid order within a CTA, grid order across CTAs); it does not check special-register "
        "operand widths.",
        ["LeanNative/CUDA/Eval.lean"],
    )
    m["nvidia_cuda"]["hardware_execution"] = cell(
        "unsupported",
        "No kernel has run on NVIDIA hardware and there is no device test (Wave 2 GPU gate "
        "OPEN). This is a prominent visible limit: CUDA physical GPU execution never happens, "
        "not even in CI.",
        ["SPEC_CARDS/WAVE2_GPU_CUDA.md", "docs/ROADMAP_V3.md"],
    )
    m["nvidia_cuda"]["differential_testing"] = cell(
        "partial",
        "Kernel-checked mutant refutations (dropBlockOffset race, oobGuard tail clobber), frozen "
        "KernelPost witnesses and Lachesis exchange_safe/drop_unsafe; concrete launches only, no "
        "general theorem.",
        ["LeanNative/CUDA/Proofs.lean", "LeanNative/CUDA/LachesisBridge.lean"],
    )
    m["nvidia_cuda"]["formal_semantic_evidence"] = cell(
        "partial",
        "4 CUDA theorems registered in pureKernelTheorems (drf_cta_serial_equivalence, "
        "barExchangeKernel_eval, dropBarExchangeKernel_race, mapDoubleKernel_eval); the Lachesis "
        "weak-memory bridge pins builtin-pb/lachesis; general lowering correctness is OPEN.",
        ["LeanNative/Proofs/AxiomAudit.lean", "verification/lachesis-bridge/",
         "SPEC_CARDS/WAVE_NEXT1_LACHESIS_PTX.md"],
    )
    m["nvidia_cuda"]["binary_or_artifact_validation"] = cell(
        "unsupported",
        "No SASS/cubin validation; PTX text is assembler-checked only.",
        [],
    )
    m["nvidia_cuda"]["remaining_external_assumptions"] = cell(
        "partial",
        "ptxas, the NVIDIA driver and physical GPU (never exercised), general MapShape "
        "correctness, and the frozen MapPre input-cell constraints.",
        ["SPEC_CARDS/WAVE2_GPU_CUDA.md", "SPEC_CARDS/WAVE2_SIMD_GPU.md"],
    )

    for target in ("amdgpu", "spirv"):
        dirname = FUTURE_TARGET_DIRS[target]
        m[target]["implemented_lowering"] = cell(
            "unsupported",
            f"No {dirname} target exists at this revision; the collector auto-discovers "
            f"LeanNative/{dirname}/ when a wave adds it.",
            [],
        )
        for distinction in G3_DISTINCTIONS[1:]:
            m[target][distinction] = cell(
                "unsupported",
                f"No {dirname} implementation exists at this revision, so this distinction is "
                "not applicable yet.",
                [],
            )

    m["apple_metal"]["implemented_lowering"] = cell(
        "partial",
        "Metal 3.0 MSL map lowering (lowerMapKernel, lowerStagedStencilKernel); the lane-stream "
        "lift through execNonBarrierStmt is unproved and the Wave 2 GPU gate is OPEN.",
        ["LeanNative/Metal/Syntax.lean", "SPEC_CARDS/WAVE2_GPU_METAL.md"],
    )
    m["apple_metal"]["compiles"] = cell(
        "partial",
        "Device smoke compiles and dispatches one kernel on the macOS-15 runner's virtualised "
        "Apple Paravirtual device; MSL barrier 'proofs' count tokens in printed text, they do "
        "not parse MSL or model a Metal compiler.",
        [".github/workflows/metal-device-smoke.yml", "scripts/metal-smoke/"],
    )
    m["apple_metal"]["simulator_or_interpreter"] = cell(
        "verified",
        "In-repo MSL/SIMT threadgroup evaluator (Dim3 grids, ByteMemory, execNonBarrierStmt) "
        "covering concrete kernels and inputs.",
        ["LeanNative/Metal/Eval.lean"],
    )
    m["apple_metal"]["hardware_execution"] = cell(
        "partial",
        "The device smoke is a compile-and-dispatch check of one kernel on a virtualised Apple "
        "Paravirtual device, not bare-metal Apple-silicon GPU hardware, and it is not a proof.",
        [".github/workflows/metal-device-smoke.yml", "SPEC_CARDS/WAVE2_GPU_METAL.md"],
    )
    m["apple_metal"]["differential_testing"] = cell(
        "partial",
        "Per-op agreement (lowerPrimOp_agrees) plus AST read-back (metalMapLane_refines); no "
        "chained evaluator differential through the emitted statements.",
        ["LeanNative/Metal/MapLowerProofs.lean", "LeanNative/Metal/Proofs.lean"],
    )
    m["apple_metal"]["formal_semantic_evidence"] = cell(
        "partial",
        "Metal theorems are NOT registered in pureKernelTheorems (AxiomAudit is untouched by the "
        "Metal wave); no general gpuKernelContract theorem exists.",
        ["LeanNative/Metal/Proofs.lean", "SPEC_CARDS/WAVE2_GPU_METAL.md"],
    )
    m["apple_metal"]["binary_or_artifact_validation"] = cell(
        "unsupported",
        "No metallib/air binary validation.",
        [],
    )
    m["apple_metal"]["remaining_external_assumptions"] = cell(
        "partial",
        "The Apple Metal compiler, the paravirtualised device, MSL semantics, and the general "
        "RefinesOn obligation.",
        ["SPEC_CARDS/WAVE2_GPU_METAL.md"],
    )

    m["tpu_stablehlo"]["implemented_lowering"] = cell(
        "unsupported",
        "No LNIR0 -> StableHLO lowering exists at this revision: LeanNativeTPU is a standalone "
        "StableHLO typed-AST parser and tensor evaluator package, disconnected from the "
        "compiler pipeline (only the layering lint references it).",
        ["LeanNative/TPU/Syntax.lean", "LeanNative/Lint/TrustedGate.lean"],
    )
    m["tpu_stablehlo"]["compiles"] = cell(
        "not_measured",
        "No StableHLO compiler or runtime appears in CI at this revision.",
        [],
    )
    m["tpu_stablehlo"]["simulator_or_interpreter"] = cell(
        "partial",
        "An in-repo StableHLO tensor evaluator exists (typed AST, dense buffers, reduction/"
        "compare/dot_general ops) but is not connected to LNIR0.",
        ["LeanNative/TPU/Eval.lean", "LeanNative/TPU/Syntax.lean"],
    )
    m["tpu_stablehlo"]["hardware_execution"] = cell(
        "not_measured",
        "No TPU execution at this revision.",
        [],
    )
    m["tpu_stablehlo"]["differential_testing"] = cell(
        "not_measured",
        "No differential vectors against a reference StableHLO interpreter at this revision.",
        [],
    )
    m["tpu_stablehlo"]["formal_semantic_evidence"] = cell(
        "partial",
        "TPU parser/evaluator lemmas exist in LeanNative/TPU/Proofs.lean but are NOT registered "
        "in pureKernelTheorems (outside the axiom audit).",
        ["LeanNative/TPU/Proofs.lean"],
    )
    m["tpu_stablehlo"]["binary_or_artifact_validation"] = cell(
        "unsupported",
        "No StableHLO flatbuffer/binary validation.",
        [],
    )
    m["tpu_stablehlo"]["remaining_external_assumptions"] = cell(
        "partial",
        "The StableHLO specification and any compiler/runtime are entirely external; the "
        "in-repo model is a hand-written subset.",
        ["LeanNative/TPU/Syntax.lean"],
    )

    m["embedded_mcu"]["implemented_lowering"] = cell(
        "partial",
        "thumbv6m/thumbv7em/thumbv8m.main/riscv32imac triples and data layouts plus an "
        "isFreestandingModule admission check (no externs, no alloca); the admission check is a "
        "decidable Bool, not a proved-total property.",
        ["LeanNative/Embedded/Targets.lean", "LeanNative/Embedded/Freestanding.lean"],
    )
    m["embedded_mcu"]["compiles"] = cell(
        "partial",
        "Tier-0 CI compiles and links bare-metal riscv32-unknown-elf slices via clang-18/lld-18 "
        "in scripts/check_rv32_scalar.py; Cortex-M/ESP32 target profiles have no dedicated MCU "
        "SDK build in CI at this revision.",
        [".github/workflows/ci.yml", "scripts/check_rv32_scalar.py", "LeanNative/Embedded/Targets.lean"],
    )
    m["embedded_mcu"]["simulator_or_interpreter"] = cell(
        "not_measured",
        "No MCU instruction model at this revision.",
        [],
    )
    m["embedded_mcu"]["hardware_execution"] = cell(
        "not_measured",
        "No MCU hardware execution at this revision.",
        [],
    )
    m["embedded_mcu"]["differential_testing"] = cell(
        "not_measured",
        "No MCU differential vectors at this revision.",
        [],
    )
    m["embedded_mcu"]["formal_semantic_evidence"] = cell(
        "partial",
        "One theorem in LeanNative/Embedded (isFreestandingModule_triple); Embedded theorems are "
        "not registered in pureKernelTheorems.",
        ["LeanNative/Embedded/Freestanding.lean"],
    )
    m["embedded_mcu"]["binary_or_artifact_validation"] = cell(
        "unsupported",
        "No ELF/HEX binary validation for MCU targets.",
        [],
    )
    m["embedded_mcu"]["remaining_external_assumptions"] = cell(
        "not_measured",
        "Cross-linker, freestanding runtime and MCU hardware are entirely external with no "
        "TRUSTED.md accounting yet.",
        [],
    )
    return m


def discover_future_target_dirs() -> dict[str, bool]:
    return {dirname: (REPO_ROOT / "LeanNative" / dirname).is_dir()
            for dirname in sorted(set(FUTURE_TARGET_DIRS.values()))}


def collect_hardware_targets() -> dict:
    matrix = hardware_matrix()
    discovered = discover_future_target_dirs()
    bumped: list[str] = []
    for target, dirname in FUTURE_TARGET_DIRS.items():
        if discovered[dirname]:
            for distinction in ("implemented_lowering", "compiles", "formal_semantic_evidence"):
                current = matrix[target][distinction]
                if current["status"] == "unsupported":
                    matrix[target][distinction] = cell(
                        "in_flight_wave",
                        f"LeanNative/{dirname}/ exists at this revision (wave in flight); the "
                        "observatory has not yet measured its verification status. Extend the "
                        "curated matrix when the wave lands.",
                        [f"LeanNative/{dirname}/"],
                    )
                    bumped.append(f"{target}.{distinction}")
    targets = {}
    for name in TARGET_ORDER:
        targets[name] = {
            "cells": {d: matrix[name][d] for d in G3_DISTINCTIONS},
        }
    return {
        "distinctions": list(G3_DISTINCTIONS),
        "legend": dict(STATUS_LEGEND),
        "status_vocabulary": sorted(STATUS_VALUES),
        "targets": targets,
        "discovered_target_dirs": discovered,
        "auto_bumped_cells": sorted(bumped),
        "note": (
            "Statuses describe the verification state of each distinction at the pinned "
            "revision, based on evidence committed or reproducibly derivable from the "
            "repository. Cells with status unsupported or not_measured claim no verification; "
            "their notes explain why and may cite evidence recording the absence. --self-test "
            "existence-checks every cited evidence path and requires evidence for every "
            "positive status."
        ),
    }


def parse_sync_script(script: Path) -> dict:
    text = script.read_text(encoding="utf-8")
    pins = sorted(set(re.findall(r'"([0-9a-f]{40})"', text)))
    urls = sorted(set(re.findall(r'https://github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+?)(?:\.git)?"', text)))
    toolchains = sorted(set(re.findall(r'"(leanprover/lean4:[^"]+)"', text)))
    purpose_match = re.search(r'"""(.*?)"""', text, re.S)
    purpose = ""
    if purpose_match:
        purpose = " ".join(purpose_match.group(1).split())
        if len(purpose) > 400:
            purpose = purpose[:400].rsplit(" ", 1)[0] + " ..."
    return {
        "script": f"scripts/{script.name}",
        "purpose": purpose,
        "pinned_commits": pins,
        "upstream_urls": urls,
        "pinned_toolchains": toolchains,
    }


def collect_external_bridges() -> dict:
    sync_scripts = sorted((REPO_ROOT / "scripts").glob("check_*_sync.py"))
    bridges = []
    for script in sync_scripts:
        parsed = parse_sync_script(script)
        curated = BRIDGE_CURATION.get(script.name)
        entry = dict(parsed)
        entry["curated"] = curated is not None
        if curated:
            entry["category"] = curated["category"]
            entry["purpose"] = curated["purpose"]
            if curated["upstream"]:
                entry["upstream"] = curated["upstream"]
        else:
            entry["category"] = "discovered_not_curated"
        bridges.append(entry)

    verification_dir = REPO_ROOT / "verification"
    packages = []
    if verification_dir.is_dir():
        for child in sorted(verification_dir.iterdir()):
            if not child.is_dir():
                continue
            kind = VERIFICATION_PACKAGE_KINDS.get(child.name, "discovered_package")
            packages.append({
                "path": f"verification/{child.name}/",
                "kind": kind,
                "curated": child.name in VERIFICATION_PACKAGE_KINDS,
            })

    return {
        "note": (
            "Sync gates are auto-discovered from scripts/check_*_sync.py so Waves 2-5 merges "
            "appear without collector edits; discovered-but-uncurated gates are reported with "
            "their parsed pins. Pins are quoted from the gate scripts themselves."
        ),
        "sync_gates": bridges,
        "verification_packages": packages,
    }


def collect_open_gaps(cont) -> dict:
    ledger = [
        {
            "id": gap["id"],
            "boundaries": list(gap["boundaries"]),
            "severity": gap["severity"],
            "current_level": gap["current_level"],
            "target_level": gap["target_level"],
            "blocking_tcb": gap["blocking_tcb"],
            "summary": gap["summary"],
            "closure_criteria": gap["closure_criteria"],
        }
        for gap in cont.PROOF_GAP_LEDGER
    ]
    unverified_regions = [
        {
            "id": "float-float32-not-native",
            "topic": "Float / Float32",
            "detail": (
                "Float/Float32 declarations are rejected by LCNFIngest and delegated to the "
                "stock backend (70 lean-ui census declarations fell back for this reason). "
                "They have no native semantic coverage."
            ),
            "evidence": ["SPEC_CARDS/WAVE1_COMPILER_COVERAGE.md", "docs/WAVE1_CENSUS_RECEIPT.json"],
        },
        {
            "id": "multithreaded-mrc-negative",
            "topic": "multithreaded m_rc < 0 reference counts",
            "detail": (
                "Concurrent multi-threaded m_rc < 0 (MT) atomic reference-count transitions "
                "inside OmniEval are unmodeled; the model covers single-threaded positive "
                "reference counts (rc >= 1). Listed under TRUSTED.md 'Not tested'."
            ),
            "evidence": ["TRUSTED.md"],
        },
        {
            "id": "diverging-and-stuck-runs",
            "topic": "diverging / stuck / failing runs",
            "detail": (
                "Ingest and pass soundness theorems assume a terminating source evaluation; "
                "divergence preservation and behavior on failing or stuck runs remain open "
                "(documented under docs/VERIFICATION.md 'Explicitly Open Verification Obligations')."
            ),
            "evidence": ["docs/VERIFICATION.md"],
        },
        {
            "id": "general-expr-to-lcnf",
            "topic": "general higher-order Expr -> LCNF frontend passes",
            "detail": (
                "General Lean source / Expr -> .impure LCNF compiler soundness is unproved; "
                "front and lcnf remain L0. Only the locked SipRound slice has first-order "
                "kernel Lean.Expr evaluation (ExprDenote + ExprLCNFSpecLock)."
            ),
            "evidence": ["verification/continuity/report.py", "LeanNative/Proofs/Continuity/ExprToLCNFContinuity.lean"],
        },
        {
            "id": "clang-outside-elf-tv-cone",
            "topic": "clang -O2/-O3 outside the ELF-TV slice cone",
            "detail": (
                "Only the slice kernels (29B/17B .text) and the core lean.h shims "
                "(clang -O2 -DNDEBUG) are translation-validated; general Clang -O2/-O3 output "
                "is not decoded in-kernel. Clang/LLVM remain TCB (gap-general-clang-x86-"
                "translation-validation, L0 general)."
            ),
            "evidence": ["TRUSTED.md", "verification/continuity/report.py"],
        },
        {
            "id": "cuda-no-device-execution",
            "topic": "CUDA physical GPU execution",
            "detail": (
                "No CUDA kernel has ever run on NVIDIA hardware; there is no device test and "
                "none runs in CI. ptxas acceptance proves PTX text validity only. The Wave 2 "
                "GPU gate (general RefinesOn + device run) is OPEN."
            ),
            "evidence": ["SPEC_CARDS/WAVE2_GPU_CUDA.md", "docs/ROADMAP_V3.md"],
        },
        {
            "id": "metal-paravirtual-device-only",
            "topic": "Metal bare-metal execution",
            "detail": (
                "The Metal device smoke runs on GitHub's macOS-15 runner with a virtualised "
                "Apple Paravirtual device: a compile-and-dispatch check of one kernel, not "
                "bare-metal GPU hardware and not a proof."
            ),
            "evidence": ["SPEC_CARDS/WAVE2_GPU_METAL.md", ".github/workflows/metal-device-smoke.yml"],
        },
        {
            "id": "gpu-general-refineson",
            "topic": "general GPU RefinesOn (CUDA and Metal)",
            "detail": (
                "No theorem says that for every admitted map shape, launch and heap, the "
                "lowered kernel evaluates as OmniEval/KernelPost prescribes. Evaluator evidence "
                "covers frozen shapes on concrete launches only."
            ),
            "evidence": ["SPEC_CARDS/WAVE2_GPU_CUDA.md", "SPEC_CARDS/WAVE2_GPU_METAL.md"],
        },
        {
            "id": "wave4-isa-lowering-not-started",
            "topic": "Wave 4 direct ISA lowering",
            "detail": (
                "No PR lowers LLVMAst through regalloc2-style checked allocation into the "
                "lnsym or sail-riscv bridges; LLVMAst -> clang remains the default CPU codegen "
                "path (docs/ROADMAP_V3.md: 'Not started')."
            ),
            "evidence": ["docs/ROADMAP_V3.md"],
        },
        {
            "id": "wave3-dogfood-outside-audit",
            "topic": "Wave 3 dogfood proofs outside the axiom audit",
            "detail": (
                "Dogfood proofs are outside lakefile.lean, CI, and pureKernelTheorems; putting "
                "them in the axiom audit needs a lake target for benchmarks/Wave3Dogfood."
            ),
            "evidence": ["docs/ROADMAP_V3.md", "SPEC_CARDS/WAVE3_CERTIFIED_OPTIMIZATION.md"],
        },
        {
            "id": "stock-emitc-io-harness",
            "topic": "stock EmitC _lean_main IO marshaling",
            "detail": (
                "_lean_main stdin/stdout Nat-to-UInt64 marshaling remains compiled by stock "
                "EmitC; only relocation and dispatch are validated beyond that (TCB-bounded, "
                "gap-stock-emitc-io-harness)."
            ),
            "evidence": ["verification/continuity/report.py"],
        },
        {
            "id": "metal-tpu-embedded-outside-audit",
            "topic": "Metal/TPU/Embedded theorems outside pureKernelTheorems",
            "detail": (
                "LeanNativeMetal, LeanNativeTPU and LeanNativeEmbedded theorems are not "
                "registered in AxiomAudit.pureKernelTheorems, so they are outside the "
                "in-kernel transitive axiom audit."
            ),
            "evidence": ["SPEC_CARDS/WAVE2_GPU_METAL.md", "LeanNative/Proofs/AxiomAudit.lean"],
        },
    ]
    return {
        "ledger": ledger,
        "ledger_count": len(ledger),
        "ratchet": dict(cont.TRUST_RATCHET),
        "unverified_regions": unverified_regions,
        "note": (
            "The ledger is the reviewed proof-gap inventory from verification/continuity/"
            "report.py (ratcheted by TRUST_RATCHET). unverified_regions makes unsupported and "
            "unverified areas prominent; they are first-class observatory findings, not "
            "footnotes."
        ),
    }


def collect_reproduction_commands(cont) -> list[dict]:
    commands = [
        {"command": "python3 observatory/collect_observatory.py --self-test",
         "purpose": "enforce the epistemic-honesty rules and evidence cross-checks"},
        {"command": "python3 observatory/collect_observatory.py --check",
         "purpose": "byte-compare the committed observatory artifacts against regeneration"},
        {"command": "python3 observatory/collect_observatory.py --write",
         "purpose": "regenerate the observatory artifacts"},
        {"command": "python3 verification/continuity/report.py --require-l3",
         "purpose": "executable proof-continuity inventory; requires the L3 LNIR0->emitted-LLVM path"},
        {"command": "python3 verification/continuity/test_report.py",
         "purpose": "continuity report + AxiomAudit verifier + L4 receipt gate self-tests (CI Tier-0)"},
        {"command": "python3 verification/continuity/validate_artifact.py --self-test",
         "purpose": "ELF artifact validator self-tests (CI Tier-0)"},
        {"command": "python3 verification/continuity/validate_artifact.py --require-l4 --out <receipt.json>",
         "purpose": "run the live hybrid build and emit an authenticated continuity.artifact.v1 receipt"},
        {"command": "python3 verification/continuity/report.py --artifact-receipt <receipt.json> --require-l3 --require-certified",
         "purpose": "continuity report promoted to the L4 certified x86-64 ELF path"},
        {"command": "python3 verification/continuity/slice.py > program.bin",
         "purpose": "materialize the pinned SipRound fixture plus harness (program_sha256 pin)"},
        {"command": "lake build LeanNative LeanNativeProofs LeanNativeTests",
         "purpose": "build the core plus #verify_lean_native_axioms (pure-kernel axiom audit runs at build time)"},
        {"command": "lake build LeanNativeCUDA LeanNativeMetal LeanNativeTPU LeanNativeEmbedded",
         "purpose": "build the opt-in GPU/TPU/embedded targets (Tier-1 CI)"},
        {"command": "./.lake/build/bin/lean-native lint && ./.lake/build/bin/lean-native self-test",
         "purpose": "TCB/twins/TRUSTED.md lint (0 findings) and the Wave 1 row differential self-test"},
        {"command": "./.lake/build/bin/lean-native backend-plan --backend=hybrid --program R1 (repeat R2 R3 R4)",
         "purpose": "Wave 1 row-4 gate with the Float falsifying witness (CI Tier-0)"},
        {"command": "bash scripts/check_rv32_sail_ctrl_mem.sh /path/to/Lean_RV32D",
         "purpose": "RV32 Sail control-flow + bare data-memory replay gates against the pinned generated Sail model"},
        {"command": "bash scripts/check_rv32_sail_unified.sh /path/to/Lean_RV32D",
         "purpose": "RV32 unified signer refinement replay gates"},
        {"command": "python3 scripts/check_rv32_scalar.py --elf-out <work>/kernels.elf && python3 scripts/test_rv32_linked.py <work>/kernels.elf",
         "purpose": "relink RV32 scalar fixtures and reject linked mutations (CI Tier-0)"},
    ]
    for script in sorted((REPO_ROOT / "scripts").glob("check_*_sync.py")):
        commands.append({
            "command": f"python3 scripts/{script.name} --self-test && python3 scripts/{script.name}",
            "purpose": f"sync gate: {BRIDGE_CURATION.get(script.name, {}).get('purpose', 'discovered gate; run --self-test first')}",
        })
    commands.append({
        "command": "CI reference: .github/workflows/ci.yml (Tier-0 x86_64), cuda-ptxas.yml, metal-device-smoke.yml, roadmap-conformance.yml",
        "purpose": "the workflows wire the commands above into blocking (Tier-0) and non-blocking (Tier-1) jobs",
    })
    return commands


def collect(revision: str | None = None, cont=None) -> dict:
    if cont is None:
        cont = load_continuity()
    if revision is None:
        revision = git_revision()
    doc = {
        "schema_version": SCHEMA_VERSION,
        "git_revision": revision,
        "continuity_tree_sha256": cont.TREE,
        "evidence_tree_sha256": compute_evidence_tree_sha256(),
        "axiom_audit": collect_axiom_audit(cont),
        "trusted_base": collect_trusted_base(cont),
        "coverage_dimensions": {
            "composition_rule": COMPOSITION_RULE,
            "declaration_census": collect_declaration_census(),
            "stage_contracts": collect_stage_contracts(cont),
            "composed_workloads": collect_composed_workloads(cont),
        },
        "hardware_targets": collect_hardware_targets(),
        "external_bridges": collect_external_bridges(),
        "open_gaps": collect_open_gaps(cont),
        "reproduction_commands": collect_reproduction_commands(cont),
    }
    return doc


def canonical_json(doc: dict) -> str:
    return json.dumps(doc, indent=2, sort_keys=True, ensure_ascii=True) + "\n"

def status_short(status: str) -> str:
    return {
        "verified": "verified",
        "partial": "partial",
        "simulator_only": "sim-only",
        "in_flight_wave": "in-flight",
        "unsupported": "unsupported",
        "not_measured": "not measured",
    }[status]


def md_table(headers: list[str], rows: list[list[str]]) -> str:
    out = ["| " + " | ".join(headers) + " |",
           "|" + "|".join([" :--- "] * len(headers)) + "|"]
    for row in rows:
        out.append("| " + " | ".join(str(c) for c in row) + " |")
    return "\n".join(out)


def render_report(doc: dict) -> str:
    rev = doc["git_revision"]
    hw = doc["hardware_targets"]
    cov = doc["coverage_dimensions"]
    gaps = doc["open_gaps"]
    lines: list[str] = []
    a = lines.append

    a("# Proof & Verification Observatory")
    a("")
    a(f"Snapshot of the lean-native verification evidence at revision `{rev}`")
    a(f"(continuity tree `{doc['continuity_tree_sha256'][:16]}...`). Generated by "
      "`observatory/collect_observatory.py`; regenerate with `--write`, verify with `--check`.")
    a("")
    a("## Epistemic rules (read first)")
    a("")
    a(f"- {cov['composition_rule']}")
    a("- Theorem counts under `axiom_audit` are kernel-hygiene inventory, never the principal "
      "measure of correctness. Semantic coverage is reported only through explicit "
      "denominators: `declaration_census` (syntactic eligibility), `stage_contracts` "
      "(conditional theorems + unresolved premises, incl. whole-module closure) and "
      "`composed_workloads` (end-to-end semantic spans).")
    a("- Hardware rows use the 8 G3 distinctions with honest statuses; `unsupported` and "
      "`not_measured` cells are findings, not gaps in this report.")
    a("")

    a("## Unverified and unsupported regions (prominent)")
    a("")
    a(md_table(["Region", "Status", "Detail", "Evidence"],
               [[r["topic"], "unverified", r["detail"], ", ".join(f"`{e}`" for e in r["evidence"])]
                for r in gaps["unverified_regions"]]))
    a("")
    a("### Reviewed proof-gap ledger (ratcheted)")
    a("")
    a(md_table(["Gap", "Severity", "Levels", "TCB", "Closure criterion"],
               [[f"`{g['id']}`", g["severity"],
                 f"{g['current_level']} -> {g['target_level']}",
                 f"`{g['blocking_tcb']}`", g["closure_criteria"]]
                for g in gaps["ledger"]]))
    a("")

    a("## Hardware target capability matrix (G3)")
    a("")
    a("Statuses: " + "; ".join(f"`{k}` = {v}" for k, v in hw["legend"].items()))
    a("")
    header = ["Target"] + [d.replace("_", " ") for d in hw["distinctions"]]
    rows = []
    for name in TARGET_ORDER:
        cells = hw["targets"][name]["cells"]
        rows.append([f"**{name}**"] + [status_short(cells[d]["status"]) for d in hw["distinctions"]])
    a(md_table(header, rows))
    a("")
    for name in TARGET_ORDER:
        cells = hw["targets"][name]["cells"]
        a(f"### {name}")
        a("")
        a(md_table(["Distinction", "Status", "Note", "Evidence"],
                   [[f"`{d}`", f"`{cells[d]['status']}`", cells[d]["note"],
                     ", ".join(f"`{e}`" for e in cells[d]["evidence"]) or "-"]
                    for d in hw["distinctions"]]))
        a("")
    if any(hw["discovered_target_dirs"].values()):
        a("Discovered future target directories: "
          + ", ".join(f"`LeanNative/{d}/`" for d, present in hw["discovered_target_dirs"].items() if present))
        a("")

    a("## Coverage dimensions")
    a("")
    a("### Declaration census (syntactic eligibility, NOT semantic correctness)")
    a("")
    census = cov["declaration_census"]
    receipt = census["wave1_realworld_receipt"]
    a(md_table(["Project", "Commit", "Modules", "Proved / denominator", "Coverage", "Acceptance"],
               [[f"`{p['project']}`", f"`{p['commit'][:10]}`", p["modules"],
                 f"{p['numerator']} / {p['denominator']}", f"{p['coverage_pct']}%",
                 ", ".join(p["acceptance"])]
                for p in receipt["projects"]]))
    a("")
    a("Rejection projection (upper-bound pre-filter):")
    a("")
    a(md_table(["Repo", "Exec decls", "Baseline clean", "IO/EST", "Closure", "ByteArray/Array",
                "String lit", "Big Nat", "Projected (upper bound)"],
               [[f"`{r['repo']}`", r["exec_decls"],
                 f"{r['baseline_clean']['numerator']} ({r['baseline_clean']['pct']}%)",
                 r["rejection_classes"]["io_est"], r["rejection_classes"]["closure"],
                 r["rejection_classes"]["byte_array_or_array"],
                 r["rejection_classes"]["string_literal"], r["rejection_classes"]["big_nat"],
                 f"{r['projected_wave1_upper_bound']['numerator']} "
                 f"({r['projected_wave1_upper_bound']['pct']}%)"]
                for r in census["rejection_projection"]["rows"]]))
    a("")
    a("### Stage contracts (conditional theorems + unresolved premises)")
    a("")
    stages = cov["stage_contracts"]
    a(md_table(["Stage", "Level (offline)", "TCB", "Risk", "Contracts", "Slice theorems",
                "Denominator", "Unresolved premise"],
               [[f"`{k}`", f"`{v['slice_level_offline']}`", f"`{v['tcb']}`", v["risk"],
                 v["contract_theorem_count"], v["slice_instance_theorem_count"],
                 v["denominator"], v["unresolved_premises"][0]]
                for k, v in stages["boundaries"].items()]))
    a("")
    wmc = stages["whole_module_closure"]
    a(f"Whole-module closure: per-declaration acceptance is `{wmc['per_declaration']}`; "
      f"whole-module acceptance is `{wmc['whole_module']}`. {wmc['note']}")
    a("")
    a("### Composed workloads (end-to-end semantic spans)")
    a("")
    workloads = cov["composed_workloads"]
    sip = workloads["sip_round_slice"]
    a(md_table(["Workload", "Denominator", "Level", "Evidence"],
               [["SipRound slice", sip["denominator"],
                 f"offline {sip['offline_level']}; L4 {sip['l4_level']}",
                 ", ".join(f"`{e}`" for e in sip["evidence"][:4])],
                ["inc64", workloads["inc64"]["denominator"],
                 "kernel-checked end-to-end ingest->emit witness",
                 ", ".join(f"`{e}`" for e in workloads["inc64"]["evidence"])]],
                ))
    a("")
    a(f"Wave 1 rows: {workloads['wave1_row_programs']['differential']}")
    a("")
    a(f"RV32 signer corpus: {workloads['rv32_signer_corpus']['denominator']}")
    a("")

    ax = doc["axiom_audit"]
    a("## Axiom audit (kernel-hygiene inventory)")
    a("")
    a(f"{ax['pure_kernel_theorem_unique']} unique theorems registered in "
      "`LeanNative/Proofs/AxiomAudit.lean` (axioms restricted to "
      + ", ".join(f"`{x}`" for x in ax["allowed_axioms"])
      + f"; bv_decide theorems: {ax['bv_decide_theorems']}, removed: {ax['bv_decide_removed']}).")
    a("")
    a(f"{ax['note']}")
    a("")
    a(md_table(["Family", "Theorems"], [[f"`{k}`", v] for k, v in ax["families"].items()]))
    a("")

    tb = doc["trusted_base"]
    a("## Trusted base")
    a("")
    a(f"{tb['policy']}")
    a("")
    a(md_table(["Trusted file", "Lines"],
               [[f"`{e['path']}`", e["lines"]] for e in tb["trusted_file_entries"]]))
    a("")
    a("Kernel-checked (not trusted) highlights: "
      + "; ".join(item.split("(")[0].strip() for item in tb["not_trusted_kernel_checked"][:6])
      + "; ... (full list in TRUSTED.md and the JSON).")
    a("")

    a("## External bridges and sync gates")
    a("")
    eb = doc["external_bridges"]
    a(md_table(["Gate", "Category", "Upstream pins", "Toolchains", "Curated"],
               [[f"`{g['script']}`", g["category"],
                 ", ".join(f"`{p[:10]}`" for p in g["pinned_commits"]) or "-",
                 ", ".join(f"`{t}`" for t in g["pinned_toolchains"]) or "-",
                 "yes" if g["curated"] else "no"]
                for g in eb["sync_gates"]]))
    a("")
    a("Verification packages: "
      + ", ".join(f"`{p['path']}` ({p['kind']})" for p in eb["verification_packages"]))
    a("")

    a("## Reproduction commands")
    a("")
    for entry in doc["reproduction_commands"]:
        a(f"- `{entry['command']}` - {entry['purpose']}")
    a("")
    return "\n".join(lines)


def render_readme(doc: dict) -> str:
    lines: list[str] = []
    a = lines.append
    a("# Proof & Verification Observatory")
    a("")
    a("Deterministic, stdlib-only inventory of the lean-native verification evidence "
      "(G5 + G3 Target Capability Matrix, M1). It answers, per hardware target and per "
      "compiler stage, what is actually verified, what is only simulated, what is in flight, "
      "and what is unsupported - with explicit denominators and evidence links.")
    a("")
    a("## Files")
    a("")
    a("- `collect_observatory.py` - the collector (Python 3.11+, stdlib only).")
    a("- `evidence/verification_observatory.json` - machine-readable snapshot "
      f"(schema `{SCHEMA_VERSION}`).")
    a("- `REPORT.md` - human-readable tables rendered from the same snapshot.")
    a("- `README.md` - this file.")
    a("")
    a("## Usage")
    a("")
    a("```sh")
    a("python3 observatory/collect_observatory.py --self-test   # epistemic-honesty checks (fail closed)")
    a("python3 observatory/collect_observatory.py --write       # regenerate all three artifacts")
    a("python3 observatory/collect_observatory.py --check       # byte-compare committed artifacts")
    a("python3 observatory/collect_observatory.py               # compact summary")
    a("```")
    a("")
    a("## Epistemic honesty rules (enforced by --self-test)")
    a("")
    a(f"1. {cov_rule(doc)}")
    a("2. Theorem/file/LOC counts are kernel-hygiene inventory under `axiom_audit` "
      "(`not_a_correctness_measure: true`), never the principal measure of correctness. "
      "Semantic coverage uses explicit denominators only: `declaration_census` "
      "(syntactic eligibility), `stage_contracts` (conditional theorems + unresolved "
      "premises, incl. whole-module closure), `composed_workloads` (end-to-end spans such "
      "as SipRound and inc64).")
    a("3. Every hardware target is scored across the 8 G3 distinctions with statuses from "
      "{verified, partial, simulator_only, in_flight_wave, unsupported, not_measured}; "
      "unsupported regions (Float/Float32, multithreaded `m_rc < 0`, diverging runs, general "
      "Expr -> LCNF, clang outside the ELF-TV cone, CUDA device execution) stay prominent.")
    a("4. Generated artifacts contain no private machine IDs and no credentials; the "
      "self-test scans for them.")
    a("")
    a("## Evidence sources")
    a("")
    a("- `verification/continuity/report.py` - reviewed continuity map, contracts, slice "
      "instances, gap ledger and TRUST_RATCHET (imported directly; single source of truth).")
    a("- `LeanNative/Proofs/AxiomAudit.lean` - pure-kernel theorem registry.")
    a("- `TRUSTED.md`, `docs/TRUSTED_BASE.md` - trusted base and mechanical gates.")
    a("- `docs/WAVE1_CENSUS_RECEIPT.json`, `SPEC_CARDS/*.md` - census and spec-card evidence.")
    a("- `scripts/check_*_sync.py` - bridge/ABI sync gates (auto-discovered).")
    a("")
    a("## Determinism and revision pinning")
    a("")
    a("Output is deterministic for a given working tree and HEAD (sorted JSON keys, no "
      "timestamps). `git_revision` pins the observed revision and `evidence_tree_sha256` "
      "pins the SHA-256 over all tracked paths and bytes outside `observatory/**` and "
      "`site/**`; `--check` accepts a snapshot whose recorded revision is an ancestor of "
      "HEAD (or a pre-squash commit after a GitHub squash-merge) only when no evidence path "
      "outside `observatory/**` and `site/**` changed (`evidence_tree_sha256` matches), so "
      "additive observatory/site commits and squash-merges keep the committed snapshot "
      "checkable while any evidence change forces regeneration.")
    a("")
    a("## Scope")
    a("")
    a("The collector writes only under `observatory/**` and reads repository evidence; it "
      "never runs the Lean toolchain or a compiler. Live observations (ELF receipts, ptxas, "
      "device smokes) are referenced through their reproduction commands, not re-executed.")
    a("")
    return "\n".join(lines)


def cov_rule(doc: dict) -> str:
    return doc["coverage_dimensions"]["composition_rule"]


def walk_objects(node, path="$"):
    if isinstance(node, dict):
        yield path, node
        for key, value in node.items():
            yield from walk_objects(value, f"{path}.{key}")
    elif isinstance(node, list):
        for index, value in enumerate(node):
            yield from walk_objects(value, f"{path}[{index}]")


def check_no_composite_metrics(doc: dict) -> list[str]:
    problems = []
    for path, obj in walk_objects(doc):
        for key in obj:
            lowered = key.lower()
            for forbidden in FORBIDDEN_COMPOSITE_KEY_SUBSTRINGS:
                if forbidden in lowered:
                    problems.append(f"{path}.{key}: forbidden composite metric key")
            if lowered == "pct" or lowered.endswith("_pct") or "percent" in lowered:
                if "denominator" not in obj or "numerator" not in obj:
                    problems.append(
                        f"{path}.{key}: percentage field without explicit numerator/denominator"
                    )
    if not doc["coverage_dimensions"].get("composition_rule"):
        problems.append("coverage_dimensions.composition_rule missing")
    return problems


def check_evidence_paths(doc: dict) -> list[str]:
    problems = []
    hw = doc["hardware_targets"]
    for name in TARGET_ORDER:
        cells = hw["targets"][name]["cells"]
        for distinction in G3_DISTINCTIONS:
            c = cells[distinction]
            if c["status"] not in STATUS_VALUES:
                problems.append(f"hardware_targets.{name}.{distinction}: bad status {c['status']!r}")
            if not c["note"].strip():
                problems.append(f"hardware_targets.{name}.{distinction}: empty note")
            if c["status"] in ("verified", "partial", "simulator_only", "in_flight_wave") and not c["evidence"]:
                problems.append(f"hardware_targets.{name}.{distinction}: missing evidence")
            for evidence in c["evidence"]:
                target = evidence.rstrip("/")
                if not (REPO_ROOT / target).exists():
                    problems.append(
                        f"hardware_targets.{name}.{distinction}: evidence path missing: {evidence}"
                    )
    return problems


def check_no_secrets(texts: dict[str, str]) -> list[str]:
    problems = []
    for label, text in texts.items():
        for pattern in FORBIDDEN_SECRET_PATTERNS:
            if pattern.lower() in text.lower():
                problems.append(f"{label}: forbidden pattern {pattern!r}")
        m_uuid = UUID_V4_LIKE_RE.search(text)
        if m_uuid:
            problems.append(f"{label}: forbidden UUID-like identifier {m_uuid.group(0)!r}")
    return problems


def run_self_test(cont) -> tuple[bool, list[str]]:
    results: list[str] = []
    ok_all = True

    def record(name: str, problems: list[str]):
        nonlocal ok_all
        if problems:
            ok_all = False
            results.append(f"FAIL {name}")
            for problem in problems:
                results.append(f"     - {problem}")
        else:
            results.append(f"PASS {name}")

    doc = collect(cont=cont)
    doc2 = collect(cont=cont)

    record("determinism",
           [] if canonical_json(doc) == canonical_json(doc2) else ["collect() is not deterministic"])
    record("schema_exact_top_level_keys",
           [] if list(doc.keys()) == TOP_LEVEL_KEYS
           else [f"top-level keys differ from required: {sorted(set(doc.keys()) ^ set(TOP_LEVEL_KEYS))}"])
    record("schema_version",
           [] if doc["schema_version"] == "lean-native.verification_coverage.v1"
           else [f"schema_version is {doc['schema_version']!r}"])
    record("git_revision_format",
           [] if re.fullmatch(r"[0-9a-f]{40}", doc["git_revision"])
           else [f"git_revision is not a 40-char sha: {doc['git_revision']!r}"])
    record("continuity_tree_pin",
           [] if doc["continuity_tree_sha256"] == cont.TREE and re.fullmatch(r"[0-9a-f]{64}", doc["continuity_tree_sha256"])
           else ["continuity_tree_sha256 does not match verification/continuity/report.py TREE"])
    record("evidence_tree_pin",
           [] if re.fullmatch(r"[0-9a-f]{64}", doc["evidence_tree_sha256"])
           else ["evidence_tree_sha256 is not a 64-char lowercase hex sha256"])

    record("no_composite_stage_metrics", check_no_composite_metrics(doc))

    ax = doc["axiom_audit"]
    ax_problems = []
    if ax["role"] != "kernel_hygiene_inventory" or ax["not_a_correctness_measure"] is not True:
        ax_problems.append("axiom_audit must be flagged as kernel-hygiene inventory, not correctness")
    if ax["pure_kernel_theorem_unique"] <= 0:
        ax_problems.append("no pure-kernel theorems parsed")
    if ax["duplicate_entries"] != 0:
        ax_problems.append(f"{ax['duplicate_entries']} duplicate theorem entries")
    if ax["bv_decide_theorems"] != 0 or not ax["bv_decide_removed"]:
        ax_problems.append("bvDecideTheorems present; TRUST_RATCHET requires 0")
    if ax["trust_ratchet"]["current"]["bv_decide_theorems"] != 0:
        ax_problems.append("trust ratchet reports nonzero bv_decide theorems")
    record("axiom_audit_hygiene_flags", ax_problems)

    names = set(parse_pure_kernel_theorems())
    audited = cont.load_pure_kernel_audit_set()
    set_problems = []
    stripped = {n.rstrip("'") for n in names}
    if audited != stripped:
        missing = audited - stripped
        extra = stripped - audited
        if missing:
            set_problems.append(f"report.py audit set has {len(missing)} names unexplained: {sorted(missing)[:3]}")
        if extra:
            set_problems.append(f"observatory parser has {len(extra)} unexplained names: {sorted(extra)[:3]}")
    record("axiom_set_matches_audit_source", set_problems)

    tb = doc["trusted_base"]
    ratchet_problems = []
    for metric, limit_key in (
        ("bv_decide_theorems", "max_bv_decide_theorems"),
        ("trusted_sections", "max_trusted_sections"),
        ("trusted_subsections", "max_trusted_subsections"),
        ("trusted_file_entries", "max_trusted_file_entries"),
        ("open_gaps", "max_open_gaps"),
    ):
        current = tb["ratchet"]["current"][metric]
        limit = tb["ratchet"]["limits"][limit_key]
        if current > limit:
            ratchet_problems.append(f"{metric} {current} exceeds ratchet {limit}")
    if len(tb["trusted_file_entries"]) != tb["ratchet"]["current"]["trusted_file_entries"]:
        ratchet_problems.append("parsed TRUSTED.md file entries disagree with ratchet count")
    if any(item.endswith((" and", " or", ",")) for item in tb["not_trusted_kernel_checked"]) or len(tb["not_trusted_kernel_checked"]) < 10:
        ratchet_problems.append("TRUSTED.md '## Not trusted' multiline list item appears truncated")
    record("trusted_base_ratchet", ratchet_problems)

    stages = doc["coverage_dimensions"]["stage_contracts"]
    stage_problems = []
    expected_boundaries = {key for key, *_ in cont.EDGES}
    if set(stages["boundaries"]) != expected_boundaries:
        stage_problems.append("stage boundaries differ from continuity EDGES")
    for key, node in stages["boundaries"].items():
        if not node["denominator"]:
            stage_problems.append(f"{key}: missing denominator")
        if not node["unresolved_premises"]:
            stage_problems.append(f"{key}: missing unresolved premises")
        if key in ("front", "lcnf"):
            if node["slice_level_offline"] != "L0" or node["observed_offline"] is not False:
                stage_problems.append(f"{key}: frontend must fail closed at L0 offline")
            if node["slice_instance_theorems"]:
                stage_problems.append(f"{key}: frontend must carry no discharged slice instances")
    record("stage_contracts_structure", stage_problems)

    try:
        continuity_report = cont.report()
    except ValueError as exc:
        record("stage_levels_match_continuity_report",
               [f"continuity inventory unavailable (run on a clean reviewed tree): {exc}"])
        continuity_report = None
    if continuity_report is not None:
        level_problems = []
        for key, node in stages["boundaries"].items():
            reported = continuity_report["boundaries"][key]["slice_level"]
            if reported != node["slice_level_offline"]:
                level_problems.append(
                    f"{key}: observatory says {node['slice_level_offline']}, continuity report says {reported}"
                )
            if continuity_report["boundaries"][key]["observed"] is not False:
                level_problems.append(f"{key}: continuity report observes offline claims")
        if [p["id"] for p in continuity_report["certified_paths"]] != ["lnir0_to_emitted_llvm_ir"]:
            level_problems.append("unexpected offline certified paths in continuity report")
        else:
            cp_roots = continuity_report["certified_paths"][0].get("root_declarations", [])
            sip_roots = doc["coverage_dimensions"]["composed_workloads"]["sip_round_slice"]["l3_certified_roots"]
            if cp_roots != sip_roots:
                level_problems.append(f"sip_round_slice l3_certified_roots {sip_roots} != continuity {cp_roots}")
        record("stage_levels_match_continuity_report", level_problems)

    record("hardware_matrix_complete", check_evidence_paths(doc))

    def validate_unverified_regions(regs: list[dict]) -> list[str]:
        probs: list[str] = []
        if set(REGION_EVIDENCE_ANCHORS) != set(REQUIRED_UNVERIFIED_REGION_IDS):
            probs.append(
                f"REGION_EVIDENCE_ANCHORS keys {sorted(REGION_EVIDENCE_ANCHORS)} != REQUIRED_UNVERIFIED_REGION_IDS"
            )
        reg_ids = {r["id"] for r in regs}
        for req_id in REQUIRED_UNVERIFIED_REGION_IDS:
            if req_id not in reg_ids:
                probs.append(f"missing required unverified region: {req_id}")
        for r in regs:
            if not r["topic"].strip() or not r["detail"].strip():
                probs.append(f"region {r['id']}: empty topic or detail")
            if not r.get("evidence"):
                probs.append(f"region {r['id']}: empty evidence list")
            for evidence in r.get("evidence", []):
                if not (REPO_ROOT / evidence.rstrip("/")).exists():
                    probs.append(f"region {r['id']}: evidence path missing: {evidence}")
            if r["id"] not in REGION_EVIDENCE_ANCHORS:
                probs.append(f"region {r['id']}: missing mandatory REGION_EVIDENCE_ANCHORS entry")
            else:
                anchor_path, anchor_sub = REGION_EVIDENCE_ANCHORS[r["id"]]
                if anchor_path not in r.get("evidence", []):
                    probs.append(
                        f"region {r['id']}: anchor file {anchor_path} missing from region evidence {r.get('evidence')}"
                    )
                ap = REPO_ROOT / anchor_path
                if not ap.is_file():
                    probs.append(f"region {r['id']}: anchor file missing on disk: {anchor_path}")
                elif anchor_sub not in ap.read_text(encoding="utf-8"):
                    probs.append(f"region {r['id']}: anchor {anchor_sub!r} missing from {anchor_path}")
        return probs

    regions = doc["open_gaps"]["unverified_regions"]
    record("prominent_unverified_regions", validate_unverified_regions(regions))
    if doc["open_gaps"]["ledger_count"] != len(cont.PROOF_GAP_LEDGER):
        record("gap_ledger_count", ["ledger count differs from continuity report"])
    else:
        record("gap_ledger_count", [])

    discovered = sorted(p.name for p in (REPO_ROOT / "scripts").glob("check_*_sync.py"))
    listed = sorted(Path(g["script"]).name for g in doc["external_bridges"]["sync_gates"])
    record("bridge_sync_auto_discovery",
           [] if discovered == listed else [f"discovered {discovered} vs listed {listed}"])
    pin_problems = []
    expectations = {
        "check_lean_mlir_bridge_sync.py": "b8c4a771319a044854a4bbb49b8821381ef86ff8",
        "check_lnsym_bridge_sync.py": "49f8a1d9e46f8dcfc345f4bc15d35b0ba845ff5c",
        "check_sail_riscv_bridge_sync.py": "51c635c460125ac87955d061fcd902ce03b8011f",
        "check_lachesis_bridge_sync.py": "52a52d7825e892590faa7e020fa6247598e65591",
    }
    for gate in doc["external_bridges"]["sync_gates"]:
        name = Path(gate["script"]).name
        if name in expectations and expectations[name] not in gate["pinned_commits"]:
            pin_problems.append(f"{name}: expected upstream pin not parsed from script")
    record("bridge_pin_parsing", pin_problems)

    census = doc["coverage_dimensions"]["declaration_census"]
    census_problems = []
    for project in census["wave1_realworld_receipt"]["projects"]:
        if project["numerator"] + project["fallback"] != project["denominator"]:
            census_problems.append(f"{project['project']}: numerator+fallback != denominator")
        if project["denominator"] <= 0:
            census_problems.append(f"{project['project']}: empty denominator")
    if not census["rejection_projection"]["rows"]:
        census_problems.append("no rejection projection rows")
    record("census_explicit_denominators", census_problems)

    report_md = render_report(doc)
    readme_md = render_readme(doc)
    matrix_problems = []
    for name in TARGET_ORDER:
        if name not in report_md:
            matrix_problems.append(f"REPORT.md missing target {name}")
    for distinction in G3_DISTINCTIONS:
        if distinction.replace("_", " ") not in report_md:
            matrix_problems.append(f"REPORT.md missing distinction {distinction}")
    if "--self-test" not in report_md:
        matrix_problems.append("REPORT.md missing reproduction commands")
    record("reports_render_completely", matrix_problems)

    secret_problems = check_no_secrets({
        "verification_observatory.json": canonical_json(doc),
        "REPORT.md": report_md,
        "README.md": readme_md,
    })
    record("no_secrets_or_machine_ids", secret_problems)

    # Adversarial negative controls: verify every guard actually rejects bad inputs.
    neg_problems = []
    bad_comp = json.loads(canonical_json(doc))
    bad_comp["coverage_dimensions"]["overall_coverage"] = 93.1
    if not check_no_composite_metrics(bad_comp):
        neg_problems.append("check_no_composite_metrics failed to reject overall_coverage")
    if not check_no_secrets({"probe": "host 123e4567-e89b-12d3-a456-426614174000"}):
        neg_problems.append("check_no_secrets failed to reject UUID")
    canon_str = canonical_json(doc)
    rev_now = doc["git_revision"]
    extra_json = canon_str[:-2] + ',\n  "extra": null\n}\n'
    if check_comparison(doc, extra_json, rev_now)[0]:
        neg_problems.append("check_comparison failed to reject extra null key")
    dup_json = '{\n  "schema_version": "bogus",\n' + canon_str[2:]
    if check_comparison(doc, dup_json, rev_now)[0]:
        neg_problems.append("check_comparison failed to reject duplicate schema_version key")
    int_bool_json = canon_str.replace('"not_a_correctness_measure": true', '"not_a_correctness_measure": 1', 1)
    if check_comparison(doc, int_bool_json, rev_now)[0]:
        neg_problems.append("check_comparison failed to reject boolean->integer replacement")
    crlf_json_bytes = canon_str.replace("\n", "\r\n").encode("utf-8")
    if verify_artifact_bytes(
        doc,
        crlf_json_bytes,
        report_md.encode("utf-8"),
        readme_md.encode("utf-8"),
        rev_now,
    )[0]:
        neg_problems.append("verify_artifact_bytes failed to reject CRLF JSON artifact")
    crlf_report_bytes = report_md.replace("\n", "\r\n").encode("utf-8")
    if verify_artifact_bytes(
        doc,
        canon_str.encode("utf-8"),
        crlf_report_bytes,
        readme_md.encode("utf-8"),
        rev_now,
    )[0]:
        neg_problems.append("verify_artifact_bytes failed to reject CRLF REPORT.md artifact")
    stripped_regions = [dict(r, evidence=[]) if r["id"] == "gpu-general-refineson" else dict(r) for r in regions]
    if not validate_unverified_regions(stripped_regions):
        neg_problems.append("validate_unverified_regions failed to reject empty evidence on gpu-general-refineson")
    squash_pin = "f" * 40 if rev_now != "f" * 40 else "e" * 40
    squash_ok_json = canonical_json(dict(doc, git_revision=squash_pin))
    if not check_comparison(doc, squash_ok_json, rev_now)[0]:
        neg_problems.append("check_comparison failed to accept squash-merged pin with identical evidence_tree_sha256")
    squash_bad_tree_json = canonical_json(dict(doc, git_revision=squash_pin, evidence_tree_sha256="0" * 64))
    if check_comparison(doc, squash_bad_tree_json, rev_now)[0]:
        neg_problems.append("check_comparison failed to reject non-ancestor pin with mismatched evidence_tree_sha256")
    record("adversarial_negative_controls", neg_problems)

    return ok_all, results


def cmd_self_test() -> int:
    cont = load_continuity()
    ok, results = run_self_test(cont)
    for line in results:
        print(line)
    print(f"\nself-test: {'PASS' if ok else 'FAIL'} ({sum(1 for r in results if r.startswith('PASS'))} passed, "
          f"{sum(1 for r in results if r.startswith('FAIL'))} failed)")
    return 0 if ok else 1


def cmd_write() -> int:
    cont = load_continuity()
    doc = collect(cont=cont)
    EVIDENCE_DIR.mkdir(parents=True, exist_ok=True)
    JSON_PATH.write_text(canonical_json(doc), encoding="utf-8")
    REPORT_PATH.write_text(render_report(doc), encoding="utf-8")
    README_PATH.write_text(render_readme(doc), encoding="utf-8")
    print(f"wrote {JSON_PATH.relative_to(REPO_ROOT)}")
    print(f"wrote {REPORT_PATH.relative_to(REPO_ROOT)}")
    print(f"wrote {README_PATH.relative_to(REPO_ROOT)}")
    return 0


def _loads_no_duplicate_keys(text: str):
    def hook(pairs: list[tuple[str, object]]) -> dict:
        out: dict[str, object] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"duplicate JSON key {k!r}")
            out[k] = v
        return out

    return json.loads(text, object_pairs_hook=hook)


def check_comparison(doc: dict, disk_text: str, revision: str) -> tuple[bool, list[str]]:
    """Byte-exact comparison against canonical regeneration with strict ancestor-pin rule."""
    problems: list[str] = []
    try:
        disk = _loads_no_duplicate_keys(disk_text)
    except ValueError as exc:
        return False, [f"invalid or non-canonical JSON on disk: {exc}"]
    if not isinstance(disk, dict):
        return False, ["on-disk JSON is not an object"]
    if canonical_json(doc) == disk_text:
        return True, []
    pinned = disk.get("git_revision")
    if not isinstance(pinned, str) or not re.fullmatch(r"[0-9a-f]{40}", pinned):
        return False, [f"on-disk git_revision is not a 40-char lowercase hex sha: {pinned!r}"]
    expected_for_pin = canonical_json(dict(doc, git_revision=pinned))
    if disk_text != expected_for_pin:
        differing = [k for k in sorted(set(doc) | set(disk)) if k != "git_revision" and doc.get(k) != disk.get(k)]
        if differing:
            return False, [f"regenerated snapshot differs from disk in keys: {differing}"]
        return False, ["on-disk JSON is non-canonical or has modified types/keys relative to canonical regeneration"]
    if pinned != revision:
        disk_ev_tree = disk.get("evidence_tree_sha256")
        doc_ev_tree = doc.get("evidence_tree_sha256")
        ev_tree_ok = (
            isinstance(disk_ev_tree, str)
            and bool(re.fullmatch(r"[0-9a-f]{64}", disk_ev_tree))
            and disk_ev_tree == doc_ev_tree
        )
        if is_ancestor(pinned, revision):
            changed = git("diff", "--name-only", pinned, revision, "--", ".", ":(exclude)observatory", ":(exclude)site")
            if changed:
                problems.append(
                    "evidence changed since the on-disk revision pin; regenerate with --write:\n"
                    + "\n".join(f"       {path}" for path in changed.splitlines()[:20])
                )
            elif not ev_tree_ok:
                problems.append("working-tree evidence differs from on-disk evidence_tree_sha256; regenerate with --write")
        elif not ev_tree_ok:
            problems.append(
                f"on-disk git_revision {pinned} is not an ancestor of HEAD {revision} and evidence_tree_sha256 does not match"
            )
    return (len(problems) == 0), problems


def verify_artifact_bytes(
    doc: dict,
    disk_json_bytes: bytes,
    disk_report_bytes: bytes,
    disk_readme_bytes: bytes,
    revision: str,
) -> tuple[bool, list[str], str]:
    """Strict byte-exact verification across JSON, REPORT.md, and README.md (no CRLF normalization)."""
    try:
        disk_json = disk_json_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        return False, [f"json: invalid UTF-8 bytes on disk: {exc}"], ""
    if b"\r" in disk_json_bytes:
        return False, ["json: non-canonical CR byte detected in verification_observatory.json"], ""
    ok_json, problems = check_comparison(doc, disk_json, revision)
    if not ok_json:
        return False, [f"json: {p}" for p in problems], ""
    disk = json.loads(disk_json)
    pinned_revision = disk["git_revision"]
    report_doc = dict(doc, git_revision=pinned_revision)
    problems_md: list[str] = []
    if disk_report_bytes != render_report(report_doc).encode("utf-8"):
        problems_md.append("markdown: REPORT.md bytes differ from canonical UTF-8 regeneration")
    if disk_readme_bytes != render_readme(report_doc).encode("utf-8"):
        problems_md.append("markdown: README.md bytes differ from canonical UTF-8 regeneration")
    if problems_md:
        return False, problems_md, pinned_revision
    return True, [], pinned_revision


def cmd_check() -> int:
    cont = load_continuity()
    revision = git_revision()
    if not JSON_PATH.is_file() or not REPORT_PATH.is_file() or not README_PATH.is_file():
        print("check: artifacts missing; run --write first")
        return 1
    doc = collect(revision=revision, cont=cont)
    ok, problems, pinned_revision = verify_artifact_bytes(
        doc,
        JSON_PATH.read_bytes(),
        REPORT_PATH.read_bytes(),
        README_PATH.read_bytes(),
        revision,
    )
    if not ok:
        for problem in problems:
            print(f"FAIL {problem}")
        return 1
    print(f"check: OK (snapshot pinned at {pinned_revision[:10]}, verified against HEAD {revision[:10]})")
    return 0


def cmd_summary() -> int:
    cont = load_continuity()
    doc = collect(cont=cont)
    ax = doc["axiom_audit"]
    hw = doc["hardware_targets"]
    print(f"revision:            {doc['git_revision']}")
    print(f"continuity tree:     {doc['continuity_tree_sha256'][:16]}...")
    print(f"pure-kernel theorems: {ax['pure_kernel_theorem_unique']} (hygiene inventory, not correctness)")
    print(f"trusted files:       {len(doc['trusted_base']['trusted_file_entries'])}")
    print(f"sync gates:          {len(doc['external_bridges']['sync_gates'])}")
    print(f"open gaps:           {doc['open_gaps']['ledger_count']} ledger + "
          f"{len(doc['open_gaps']['unverified_regions'])} unverified regions")
    print("hardware digest:")
    for name in TARGET_ORDER:
        cells = hw["targets"][name]["cells"]
        digest = " ".join(f"{d.split('_')[0]}:{status_short(cells[d]['status'])}" for d in G3_DISTINCTIONS)
        print(f"  {name:<14} {digest}")
    print("\nrun --self-test / --write / --check for full behavior")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--self-test", action="store_true",
                        help="enforce epistemic-honesty rules and evidence cross-checks")
    parser.add_argument("--check", action="store_true",
                        help="regenerate and byte-compare the committed artifacts")
    parser.add_argument("--write", action="store_true",
                        help="(re)generate observatory/evidence/verification_observatory.json, REPORT.md, README.md")
    args = parser.parse_args(argv)
    if sum((args.self_test, args.check, args.write)) > 1:
        parser.error("choose at most one of --self-test, --check, --write")
    if args.self_test:
        return cmd_self_test()
    if args.write:
        return cmd_write()
    if args.check:
        return cmd_check()
    return cmd_summary()


if __name__ == "__main__":
    raise SystemExit(main())
