#!/usr/bin/env python3
"""Wave 4B: Exact Model Synchronization & Upstream Pin Gate for `verification/lean4lean-bridge/`.

Verifies:
1. `verification/lean4lean-bridge/Lean4LeanBridge/MirroredModel.lean` contains a byte-identical
   slice of `LeanNative/Semantics/ExprDenote.lean` (`ExprVal`, `lookup`, `unfoldApps`,
   `valMatchesTypeExpr`, `isSupportedValueType`).
2. `verification/lean4lean-bridge/lean-toolchain` pins `leanprover/lean4:v4.36.0`, and both
   `lakefile.toml` and `lake-manifest.json` pin `https://github.com/digama0/lean4lean.git` at
   commit `d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436` (`batteries @ v4.36.0`,
   `b4b25a3886a16daacaf6615c2eea7170a6e8f458`).
3. Unless explicitly offline, require `.lake/packages/lean4lean`. The upstream `Lean4Lean/Theory/VExpr.lean` and
   `Lean4Lean/Theory/VLevel.lean` source slices the agreement proof depends on
   (`VExpr` inductive, `VLevel.ofLevel`, `VLevel.eval`, `VLevel.WF`) match pinned SHA-256
   digests, so an upstream move is detected before the bridge build diverges.
4. `Lean4LeanBridge` proof modules contain `#verify_lean4lean_bridge_axioms` (>= 50 unique audited
   theorems via `Lean.collectAxioms` and `bridgedTheorems.Nodup`) and zero `sorry`, `sorryAx`,
   `admit`, `axiom`, `native_decide`, `bv_decide`, `trustCompiler`, or `ofReduceBool` tokens
   outside Lean comments/strings.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
BRIDGE_DIR = ROOT_DIR / "verification" / "lean4lean-bridge"

PINNED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
PINNED_LEAN4LEAN_REV = "d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436"
PINNED_BATTERIES_REV = "b4b25a3886a16daacaf6615c2eea7170a6e8f458"

EXPRDENOTE_REL = "LeanNative/Semantics/ExprDenote.lean"

PINNED_SLICE_DIGESTS: dict[str, str] = {
    EXPRDENOTE_REL: "d2242a53521fd40624b61f5d5a62df9db8cd4a601c7093a5443fced6b8aa3846",
}

VEXPR_REL = "Lean4Lean/Theory/VExpr.lean"
VLEVEL_REL = "Lean4Lean/Theory/VLevel.lean"

PINNED_UPSTREAM_DIGESTS: dict[str, str] = {
    VEXPR_REL: "53fbfb527c1883de11968b73f8d42458404c06b4859a0600b398035b7186df38",
    VLEVEL_REL: "139e592fdcdd9b424503d921962b682832b50d27384640fbec0ef705a01aca09",
}

MIN_AUDITED_THEOREMS = 50

FORBIDDEN_PROOF_TOKENS = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|bv_decide|trustCompiler|ofReduceBool)\b",
    re.M,
)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    depth = 0
    in_str = False
    i = 0
    while i < len(text):
        if depth == 0 and not in_str and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        elif not in_str and text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < len(text):
                out.append("  ")
                i += 2
            elif text[i] == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text[i] == '"':
            in_str = True
            out.append('"')
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def extract_canonical_exprdenote_slice(text: str) -> str:
    start_marker = "/-- First-order result values produced by evaluating pure kernel `Lean.Expr` terms. -/"
    end_marker = "/-- Checks canonical homogeneous `BEq` instances for `UInt64`, `UInt32`, and `Bool`. -/"
    s_idx = text.find(start_marker)
    e_idx = text.find(end_marker, s_idx if s_idx >= 0 else 0)
    if s_idx < 0 or e_idx < 0:
        raise ValueError(f"Could not locate ExprVal..isSupportedValueType slice in {EXPRDENOTE_REL}")
    return text[s_idx:e_idx]


def extract_upstream_vexpr_slice(text: str) -> str:
    start_marker = "inductive VExpr where"
    end_marker = "\ninstance : Inhabited VExpr"
    s_idx = text.find(start_marker)
    e_idx = text.find(end_marker, s_idx if s_idx >= 0 else 0)
    if s_idx < 0 or e_idx < 0:
        raise ValueError(f"Could not locate VExpr inductive slice in {VEXPR_REL}")
    return text[s_idx:e_idx]


def extract_upstream_vlevel_slice(text: str) -> str:
    start_marker = "variable (ls : List Name) in\ndef ofLevel : Lean.Level → Option VLevel"
    end_marker = "\ntheorem WF.of_ofLevel"
    s_idx = text.find(start_marker)
    e_idx = text.find(end_marker, s_idx if s_idx >= 0 else 0)
    if s_idx < 0 or e_idx < 0:
        raise ValueError(f"Could not locate VLevel.ofLevel slice in {VLEVEL_REL}")
    return text[s_idx:e_idx]


def extract_mirrored_slice(text: str, rel: str) -> str:
    b_tag = f"-- BEGIN MIRRORED SLICE: {rel}\n"
    e_tag = f"\n-- END MIRRORED SLICE: {rel}"
    s_idx = text.find(b_tag)
    e_idx = text.find(e_tag, s_idx if s_idx >= 0 else 0)
    if s_idx < 0 or e_idx < 0:
        raise ValueError(f"Missing mirrored slice markers for {rel}")
    return text[s_idx + len(b_tag) : e_idx]


def render_mirrored_model(exprdenote_slice: str) -> str:
    return (
        "import Lean\n\n"
        "/-!\n"
        "# Wave 4B Mirrored `LeanNative.Semantics.ExprDenote` Model\n\n"
        "This module contains an exact, byte-synchronized slice of "
        "`LeanNative/Semantics/ExprDenote.lean`\n"
        "(`ExprVal`, `lookup`, `unfoldApps`, `valMatchesTypeExpr`, `isSupportedValueType`), so the\n"
        "upstream `digama0/lean4lean` kernel anchor in `Lean4LeanBridge.Agreement` is stated over\n"
        "the same first-order `ExprVal` domain the `LeanNative` compiler uses.\n\n"
        "Enforced byte-for-byte against the root `LeanNative` compiler by "
        "`scripts/check_lean4lean_bridge_sync.py`.\n"
        "-/\n\n"
        "namespace LeanNative.Semantics.ExprDenote\n\n"
        "open Lean\n\n"
        f"-- BEGIN MIRRORED SLICE: {EXPRDENOTE_REL}\n"
        f"{exprdenote_slice}\n"
        f"-- END MIRRORED SLICE: {EXPRDENOTE_REL}\n\n"
        "end LeanNative.Semantics.ExprDenote\n"
    )


def check_bridge_tree(root_dir: Path, sync_mirrors: bool = False, *,
                      offline_pins_only: bool = False) -> dict[str, object]:
    bridge_root = root_dir / "verification" / "lean4lean-bridge"
    errors: list[str] = []

    if not bridge_root.is_dir():
        return {"ok": False, "errors": [f"Missing bridge directory: {bridge_root}"]}

    expr_path = root_dir / EXPRDENOTE_REL
    mirrored_path = bridge_root / "Lean4LeanBridge" / "MirroredModel.lean"
    slice_digests: dict[str, str] = {}

    if not expr_path.is_file():
        errors.append(f"Missing canonical file: {expr_path}")

    if expr_path.is_file():
        try:
            c_expr = extract_canonical_exprdenote_slice(expr_path.read_text(encoding="utf-8"))
            slice_digests[EXPRDENOTE_REL] = sha256_bytes(c_expr.encode("utf-8"))
            for rel_key, expected_sha in PINNED_SLICE_DIGESTS.items():
                actual_sha = slice_digests.get(rel_key)
                if actual_sha != expected_sha:
                    errors.append(
                        f"Canonical slice SHA-256 mismatch for {rel_key}: "
                        f"{actual_sha} != {expected_sha}"
                    )
            if sync_mirrors:
                mirrored_path.parent.mkdir(parents=True, exist_ok=True)
                mirrored_path.write_text(render_mirrored_model(c_expr), encoding="utf-8")
            if not mirrored_path.is_file():
                errors.append(f"Missing mirrored model file: {mirrored_path}")
            else:
                m_txt = mirrored_path.read_text(encoding="utf-8")
                m_expr = extract_mirrored_slice(m_txt, EXPRDENOTE_REL)
                if m_expr != c_expr:
                    errors.append(
                        f"Drift detected in {EXPRDENOTE_REL} slice "
                        "(run `python3 scripts/check_lean4lean_bridge_sync.py --sync`)"
                    )
        except Exception as exc:
            errors.append(f"Slice extraction failed: {exc}")

    upstream_digests: dict[str, str] = {}
    pkg = bridge_root / ".lake" / "packages" / "lean4lean"
    if not pkg.is_dir() and not offline_pins_only:
        errors.append(f"Missing upstream lean4lean checkout: {pkg}")
    elif pkg.is_dir():
        for rel, extractor in (
            (VEXPR_REL, extract_upstream_vexpr_slice),
            (VLEVEL_REL, extract_upstream_vlevel_slice),
        ):
            src = pkg / rel
            if not src.is_file():
                errors.append(f"Missing upstream file: {src}")
                continue
            try:
                sentinel = extractor(src.read_text(encoding="utf-8"))
                upstream_digests[rel] = sha256_bytes(sentinel.encode("utf-8"))
                expected = PINNED_UPSTREAM_DIGESTS[rel]
                if upstream_digests[rel] != expected:
                    errors.append(
                        f"Upstream lean4lean slice SHA-256 mismatch for {rel}: "
                        f"{upstream_digests[rel]} != {expected}"
                    )
            except Exception as exc:
                errors.append(f"Upstream slice extraction failed for {rel}: {exc}")

    # Verify toolchain, lakefile.toml, and lake-manifest.json
    tc_file = bridge_root / "lean-toolchain"
    if not tc_file.is_file():
        errors.append(f"Missing {tc_file}")
    elif tc_file.read_text(encoding="utf-8").strip() != PINNED_TOOLCHAIN:
        errors.append(
            f"lean-toolchain mismatch: {tc_file.read_text(encoding='utf-8').strip()!r} != {PINNED_TOOLCHAIN!r}"
        )

    lakefile = bridge_root / "lakefile.toml"
    if not lakefile.is_file():
        errors.append(f"Missing {lakefile}")
    else:
        lf_txt = lakefile.read_text(encoding="utf-8")
        if "https://github.com/digama0/lean4lean.git" not in lf_txt:
            errors.append("lakefile.toml missing https://github.com/digama0/lean4lean.git")
        if PINNED_LEAN4LEAN_REV not in lf_txt:
            errors.append(f"lakefile.toml missing pinned rev {PINNED_LEAN4LEAN_REV}")

    manifest = bridge_root / "lake-manifest.json"
    if not manifest.is_file():
        errors.append(f"Missing committed {manifest}")
    else:
        try:
            mf = json.loads(manifest.read_text(encoding="utf-8"))
            if mf.get("name") != "«lean4lean-bridge»":
                errors.append(
                    f"lake-manifest.json root `name` must be '«lean4lean-bridge»', got {mf.get('name')!r}"
                )
            pkgs = {p.get("name"): p for p in mf.get("packages", [])}
            l4l_pkg = pkgs.get("lean4lean")
            if not l4l_pkg or l4l_pkg.get("rev") != PINNED_LEAN4LEAN_REV:
                errors.append(
                    f"lake-manifest.json lean4lean rev mismatch: "
                    f"{l4l_pkg.get('rev') if l4l_pkg else None} != {PINNED_LEAN4LEAN_REV}"
                )
            bat_pkg = pkgs.get("batteries")
            if not bat_pkg or bat_pkg.get("rev") != PINNED_BATTERIES_REV:
                errors.append(
                    f"lake-manifest.json batteries rev mismatch: "
                    f"{bat_pkg.get('rev') if bat_pkg else None} != {PINNED_BATTERIES_REV}"
                )
        except Exception as exc:
            errors.append(f"Invalid lake-manifest.json: {exc}")

    notice = bridge_root / "NOTICE"
    if not notice.is_file():
        errors.append(f"Missing Apache-2.0 attribution {notice}")
    elif "Apache License" not in notice.read_text(encoding="utf-8"):
        errors.append("NOTICE must carry the upstream Apache-2.0 attribution")

    # Scan proof files for forbidden tokens and axiom audit gate
    root_bridge_lean = bridge_root / "Lean4LeanBridge.lean"
    bridged_refs: list[str] = []
    if not root_bridge_lean.is_file():
        errors.append(f"Missing {root_bridge_lean}")
    else:
        rb_stripped = strip_lean_comments_and_strings(root_bridge_lean.read_text(encoding="utf-8"))
        if "#verify_lean4lean_bridge_axioms" not in rb_stripped:
            errors.append("Lean4LeanBridge.lean missing `#verify_lean4lean_bridge_axioms` gate")
        if "Lean.collectAxioms" not in rb_stripped:
            errors.append("Lean4LeanBridge.lean missing `Lean.collectAxioms` audit")
        if "bridgedTheorems.Nodup" not in rb_stripped:
            errors.append("Lean4LeanBridge.lean missing `bridgedTheorems.Nodup` uniqueness theorem")
        bridged_refs = re.findall(r"``Lean4LeanBridge\.[A-Za-z0-9_?']+", rb_stripped)
        if len(bridged_refs) != len(set(bridged_refs)):
            seen_refs: set[str] = set()
            dups = sorted({r for r in bridged_refs if r in seen_refs or seen_refs.add(r)})  # type: ignore[func-returns-value]
            errors.append(
                f"Lean4LeanBridge.lean contains duplicate bridged theorem references: {dups}"
            )
        if len(set(bridged_refs)) < MIN_AUDITED_THEOREMS:
            errors.append(
                f"Lean4LeanBridge.lean audits only {len(set(bridged_refs))} unique bridged theorems "
                f"(expected >= {MIN_AUDITED_THEOREMS})"
            )
    proof_files = [
        root_bridge_lean,
        *sorted((bridge_root / "Lean4LeanBridge").rglob("*.lean")),
    ]
    if len(proof_files) < 3:
        errors.append("Expected Lean4LeanBridge.lean, MirroredModel.lean, and Agreement.lean")
    for pf in proof_files:
        if not pf.is_file():
            errors.append(f"Missing proof file: {pf}")
            continue
        stripped = strip_lean_comments_and_strings(pf.read_text(encoding="utf-8"))
        m = FORBIDDEN_PROOF_TOKENS.search(stripped)
        if m:
            errors.append(f"Forbidden token `{m.group(0).strip()}` in {pf.relative_to(root_dir)}")

    return {
        "ok": len(errors) == 0,
        "pinned_lean4lean_rev": PINNED_LEAN4LEAN_REV,
        "bridged_theorems_count": len(bridged_refs),
        "slice_digests": slice_digests,
        "upstream_digests": upstream_digests,
        "proof_files_checked": len(proof_files),
        "errors": errors,
    }


class SelfTests(unittest.TestCase):
    def test_live_repo_passes(self) -> None:
        rep = check_bridge_tree(ROOT_DIR, offline_pins_only=True)
        self.assertTrue(rep["ok"], rep)
        self.assertGreaterEqual(rep["bridged_theorems_count"], MIN_AUDITED_THEOREMS)  # type: ignore[arg-type]

    def test_missing_checkout_requires_explicit_offline_mode(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dst = root / EXPRDENOTE_REL
            dst.parent.mkdir(parents=True)
            shutil.copy2(ROOT_DIR / EXPRDENOTE_REL, dst)
            shutil.copytree(BRIDGE_DIR, root / BRIDGE_DIR.relative_to(ROOT_DIR),
                            ignore=shutil.ignore_patterns('.lake'))
            rep = check_bridge_tree(root)
            self.assertFalse(rep['ok'])
            self.assertIn('Missing upstream lean4lean checkout', str(rep['errors']))
            self.assertTrue(check_bridge_tree(root, offline_pins_only=True)['ok'])

    def test_detects_slice_drift_and_bv_decide(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lean4lean-sync-test-") as tmp:
            root = Path(tmp)
            src = ROOT_DIR / EXPRDENOTE_REL
            dst = root / EXPRDENOTE_REL
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            b_root = root / "verification" / "lean4lean-bridge"
            (b_root / "Lean4LeanBridge").mkdir(parents=True, exist_ok=True)
            for fn in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "NOTICE", "Lean4LeanBridge.lean"):
                shutil.copy2(BRIDGE_DIR / fn, b_root / fn)
            drifted = (BRIDGE_DIR / "Lean4LeanBridge" / "MirroredModel.lean").read_text(encoding="utf-8")
            drifted = drifted.replace("| bool (b : Bool)", "| bool (b : Bool) -- drift".replace(" -- drift", ""))
            drifted = drifted.replace("unfoldApps : Lean.Expr → List Lean.Expr → Lean.Expr × List Lean.Expr",
                                      "unfoldApps : Lean.Expr → List Lean.Expr → List Lean.Expr × Lean.Expr")
            (b_root / "Lean4LeanBridge" / "MirroredModel.lean").write_text(drifted, encoding="utf-8")
            (b_root / "Lean4LeanBridge" / "Agreement.lean").write_text(
                'def ok := "-- bv_decide in string"\ntheorem bad (x : BitVec 8) : x = x := by bv_decide\n',
                encoding="utf-8",
            )
            rep = check_bridge_tree(root)
            self.assertFalse(rep["ok"])
            errs = "\n".join(str(e) for e in rep["errors"])  # type: ignore[union-attr]
            self.assertIn("Drift detected", errs)
            self.assertIn("Forbidden token `bv_decide`", errs)

    def test_rejects_duplicate_and_undercounted_bridged_theorems(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lean4lean-thm-ratchet-") as tmp:
            root = Path(tmp)
            src = ROOT_DIR / EXPRDENOTE_REL
            dst = root / EXPRDENOTE_REL
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            b_root = root / "verification" / "lean4lean-bridge"
            (b_root / "Lean4LeanBridge").mkdir(parents=True, exist_ok=True)
            for fn in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "NOTICE"):
                shutil.copy2(BRIDGE_DIR / fn, b_root / fn)
            for fn in ("MirroredModel.lean", "Agreement.lean"):
                shutil.copy2(BRIDGE_DIR / "Lean4LeanBridge" / fn, b_root / "Lean4LeanBridge" / fn)

            orig_root_lean = (BRIDGE_DIR / "Lean4LeanBridge.lean").read_text(encoding="utf-8")
            m = re.search(r"``Lean4LeanBridge\.[A-Za-z0-9_?']+", orig_root_lean)
            self.assertIsNotNone(m)
            dup_root_lean = orig_root_lean.replace(
                "``Lean4LeanBridge.exprVal_isSupportedType_some",
                m.group(0),  # type: ignore[union-attr]
                1,
            )
            (b_root / "Lean4LeanBridge.lean").write_text(dup_root_lean, encoding="utf-8")
            rep_dup = check_bridge_tree(root)
            self.assertFalse(rep_dup["ok"])
            errs_dup = "\n".join(str(e) for e in rep_dup["errors"])  # type: ignore[union-attr]
            self.assertIn("duplicate bridged theorem references", errs_dup)

            short_root_lean = (
                "import Lean4LeanBridge.Agreement\nimport Lean\n"
                "def bridgedTheorems := [``Lean4LeanBridge.exprVal_isSupportedType_some]\n"
                "theorem bridgedTheorems_nodup : bridgedTheorems.Nodup := by decide\n"
                "def chk := Lean.collectAxioms\n"
                "#verify_lean4lean_bridge_axioms\n"
            )
            (b_root / "Lean4LeanBridge.lean").write_text(short_root_lean, encoding="utf-8")
            rep_short = check_bridge_tree(root)
            self.assertFalse(rep_short["ok"])
            errs_short = "\n".join(str(e) for e in rep_short["errors"])  # type: ignore[union-attr]
            self.assertIn(f"expected >= {MIN_AUDITED_THEOREMS}", errs_short)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sync", action="store_true", help="Re-render MirroredModel.lean from canonical slices")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--offline-pins-only", action="store_true",
                    help="Allow a missing upstream checkout for offline conformance checks")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()

    if args.self_test:
        res = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(SelfTests)
        )
        return 0 if res.wasSuccessful() else 1

    rep = check_bridge_tree(ROOT_DIR, sync_mirrors=args.sync, offline_pins_only=args.offline_pins_only)
    if args.json:
        print(json.dumps(rep, indent=2, sort_keys=True))
    else:
        print(
            f"[lean4lean-bridge-sync] ok={rep['ok']} "
            f"rev={str(rep['pinned_lean4lean_rev'])[:12]} "
            f"theorems={rep.get('bridged_theorems_count', 0)} "
            f"slices={len(rep.get('slice_digests', {}))} "
            f"upstream={len(rep.get('upstream_digests', {}))} "
            f"proof_files={rep.get('proof_files_checked', 0)}"
        )
    if not rep["ok"]:
        for err in rep["errors"]:  # type: ignore[union-attr]
            print(f"  [ERROR] {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
