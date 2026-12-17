#!/usr/bin/env python3
"""Wave 1: Exact Model Synchronization & Upstream Pin Gate for `verification/lachesis-bridge/`.

Verifies:
1. `verification/lachesis-bridge/LachesisBridge/MirroredModel.lean` contains byte-identical slices of:
   - `LeanNative/CUDA/Syntax.lean` (genuine NVIDIA CUDA PTX 8.0 typed AST)
   - `LeanNative/CUDA/Eval.lean` (independent SIMT operational semantics)
   - `LeanNative/CUDA/LachesisBridge.lean` (Wave 1 kernel witnesses, minus its import line)
   preventing any drift or shadow divergence between the main `LeanNative` compiler and the
   standalone upstream `builtin-pb/lachesis` weak-memory certification package.
2. `verification/lachesis-bridge/lean-toolchain` pins `leanprover/lean4:v4.35.0`, and both
   `lakefile.toml` and `lake-manifest.json` pin `https://github.com/builtin-pb/lachesis.git`
   at commit `52a52d7825e892590faa7e020fa6247598e65591` (`subDir = "Lachesis"`).
3. When `.lake/packages/Lachesis` exists, the upstream `Lachesis.Exist.serial_of_safe` and
   `Lachesis.Exist.realizable_of_safe` theorem snippets match their pinned SHA-256 digests.
4. `LachesisBridge.lean` contains `#verify_lachesis_bridge_axioms` (>= 8 unique audited theorems
   via `Lean.collectAxioms` and `bridgedTheorems.Nodup`, allowing only
   `propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`, `sorryAx`, `admit`,
   `axiom`, `native_decide`, `bv_decide`, `trustCompiler`, or `ofReduceBool` tokens outside Lean
   comments/strings.
5. `verification/lachesis-bridge/NOTICE` carries the Apache-2.0 attribution, and the bridge's
   `.lake/` build directory is gitignored.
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
BRIDGE_DIR = ROOT_DIR / "verification" / "lachesis-bridge"

PINNED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
PINNED_LACHESIS_URL = "https://github.com/builtin-pb/lachesis.git"
PINNED_LACHESIS_REV = "52a52d7825e892590faa7e020fa6247598e65591"
PINNED_LACHESIS_SUBDIR = "Lachesis"

CANONICAL_SLICES = [
    "LeanNative/CUDA/Syntax.lean",
    "LeanNative/CUDA/Eval.lean",
    "LeanNative/CUDA/LachesisBridge.lean",
]

MIRRORED_MODEL_REL = "LachesisBridge/MirroredModel.lean"

NS_OPEN = "namespace LeanNative.CUDA\n"
NS_CLOSE = "end LeanNative.CUDA"

PINNED_SLICE_DIGESTS: dict[str, str] = {
    "LeanNative/CUDA/Syntax.lean": "450bc3f8f7947fad3611b58db322cf0c19aff152288eaeb170d6d5a17ac8a6c8",
    "LeanNative/CUDA/Eval.lean": "729186562dd64163d207d265d40576ae1a0bc098aff2d6aabdcb3d498d2bedfd",
    "LeanNative/CUDA/LachesisBridge.lean": "c50961fae792716b39223ed76da8af8a46ac4dcce0b6541d0f05b1500afef152",
}

UPSTREAM_PKG_REL = Path(".lake/packages/Lachesis")
UPSTREAM_THEOREM_REL = Path("Lachesis/Proofs/Exist/Theorem.lean")
PINNED_UPSTREAM_SNIPPET_DIGESTS: dict[str, str] = {
    "serial_of_safe": "2ab7272f529fc21e2817579806d606753fd67736cb5060593fa538392c3b320a",
    "realizable_of_safe": "6121479c6dee2cf25f36dd7678d36333c51ea72f5644a0e154fd8fa4eb3a56cf",
}

MIN_AUDITED_THEOREMS = 8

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


def extract_canonical_slice(text: str, rel: str) -> str:
    s_idx = text.find(NS_OPEN)
    e_idx = text.rfind(NS_CLOSE)
    if s_idx < 0 or e_idx < 0 or e_idx < s_idx:
        raise ValueError(f"Could not locate `namespace LeanNative.CUDA ... end LeanNative.CUDA` slice in {rel}")
    return text[s_idx : e_idx + len(NS_CLOSE)]


def extract_mirrored_slice(text: str, rel: str) -> str:
    b_tag = f"-- BEGIN MIRRORED SLICE: {rel}\n"
    e_tag = f"\n-- END MIRRORED SLICE: {rel}"
    s_idx = text.find(b_tag)
    e_idx = text.find(e_tag, s_idx if s_idx >= 0 else 0)
    if s_idx < 0 or e_idx < 0:
        raise ValueError(f"Missing mirrored slice markers for {rel}")
    return text[s_idx + len(b_tag) : e_idx]


def render_mirrored_model(slices: dict[str, str]) -> str:
    body = "\n\n".join(
        f"-- BEGIN MIRRORED SLICE: {rel}\n{slices[rel]}\n-- END MIRRORED SLICE: {rel}"
        for rel in CANONICAL_SLICES
    )
    return (
        "/-!\n"
        "# Wave 1 Mirrored Genuine-NVIDIA-CUDA-PTX Model for the Lachesis Bridge\n\n"
        "This module contains exact, byte-synchronized slices of:\n"
        "1. `LeanNative/CUDA/Syntax.lean` — the genuine PTX 8.0 typed AST\n"
        "2. `LeanNative/CUDA/Eval.lean` — the independent SIMT operational semantics\n"
        "3. `LeanNative/CUDA/LachesisBridge.lean` — the Wave 1 kernel witnesses\n\n"
        "Enforced byte-for-byte against the root `LeanNative` compiler by "
        "`scripts/check_lachesis_bridge_sync.py`.\n"
        "-/\n\n"
        f"{body}\n"
    )


def extract_upstream_snippet(text: str, theorem_name: str) -> str:
    marker = f"theorem {theorem_name} "
    s_idx = text.find(marker)
    if s_idx < 0:
        raise ValueError(f"Could not locate `theorem {theorem_name}` in upstream Lachesis Theorem.lean")
    e_idx = text.find("\n\n", s_idx)
    if e_idx < 0:
        raise ValueError(f"No snippet end after `theorem {theorem_name}`")
    return text[s_idx:e_idx]


def check_bridge_tree(root_dir: Path, sync_mirrors: bool = False) -> dict[str, object]:
    bridge_root = root_dir / "verification" / "lachesis-bridge"
    errors: list[str] = []

    if not bridge_root.is_dir():
        return {"ok": False, "errors": [f"Missing bridge directory: {bridge_root}"]}

    canonical: dict[str, str] = {}
    slice_digests: dict[str, str] = {}
    mirrored_path = bridge_root / MIRRORED_MODEL_REL

    for rel in CANONICAL_SLICES:
        src = root_dir / rel
        if not src.is_file():
            errors.append(f"Missing canonical file: {src}")
            continue
        try:
            canonical[rel] = extract_canonical_slice(src.read_text(encoding="utf-8"), rel)
            slice_digests[rel] = sha256_bytes(canonical[rel].encode("utf-8"))
        except Exception as exc:
            errors.append(f"Slice extraction failed for {rel}: {exc}")

    if len(canonical) == len(CANONICAL_SLICES):
        for rel_key, expected_sha in PINNED_SLICE_DIGESTS.items():
            actual_sha = slice_digests.get(rel_key)
            if actual_sha != expected_sha:
                errors.append(
                    f"Canonical slice SHA-256 mismatch for {rel_key}: "
                    f"{actual_sha} != {expected_sha}"
                )
        if sync_mirrors:
            mirrored_path.parent.mkdir(parents=True, exist_ok=True)
            mirrored_path.write_text(render_mirrored_model(canonical), encoding="utf-8")

    if not mirrored_path.is_file():
        errors.append(f"Missing mirrored model file: {mirrored_path}")
    else:
        m_txt = mirrored_path.read_text(encoding="utf-8")
        for rel in CANONICAL_SLICES:
            if rel not in canonical:
                continue
            try:
                m_slice = extract_mirrored_slice(m_txt, rel)
            except ValueError as exc:
                errors.append(str(exc))
                continue
            if m_slice != canonical[rel]:
                errors.append(
                    f"Drift detected in {rel} slice "
                    "(run `python3 scripts/check_lachesis_bridge_sync.py --sync`)"
                )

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
        if PINNED_LACHESIS_URL not in lf_txt:
            errors.append(f"lakefile.toml missing {PINNED_LACHESIS_URL}")
        if PINNED_LACHESIS_REV not in lf_txt:
            errors.append(f"lakefile.toml missing pinned rev {PINNED_LACHESIS_REV}")
        if f'subDir = "{PINNED_LACHESIS_SUBDIR}"' not in lf_txt:
            errors.append(f"lakefile.toml missing subDir = \"{PINNED_LACHESIS_SUBDIR}\"")

    manifest = bridge_root / "lake-manifest.json"
    if not manifest.is_file():
        errors.append(f"Missing committed {manifest}")
    else:
        try:
            mf = json.loads(manifest.read_text(encoding="utf-8"))
            if mf.get("name") != "«lachesis-bridge»":
                errors.append(
                    f"lake-manifest.json root `name` must be '«lachesis-bridge»', got {mf.get('name')!r}"
                )
            pkgs = {p.get("name"): p for p in mf.get("packages", [])}
            lach = pkgs.get("Lachesis")
            if not lach or lach.get("rev") != PINNED_LACHESIS_REV:
                errors.append(
                    f"lake-manifest.json Lachesis rev mismatch: "
                    f"{lach.get('rev') if lach else None} != {PINNED_LACHESIS_REV}"
                )
            elif lach.get("inputRev") != PINNED_LACHESIS_REV:
                errors.append("lake-manifest.json Lachesis inputRev mismatch")
            elif lach.get("subDir") != PINNED_LACHESIS_SUBDIR:
                errors.append("lake-manifest.json Lachesis subDir mismatch")
            elif lach.get("url") != PINNED_LACHESIS_URL:
                errors.append("lake-manifest.json Lachesis url mismatch")
        except Exception as exc:
            errors.append(f"Invalid lake-manifest.json: {exc}")

    upstream_checked = False
    upstream_digests: dict[str, str] = {}
    upstream_path = bridge_root / UPSTREAM_PKG_REL / UPSTREAM_THEOREM_REL
    if upstream_path.is_file():
        upstream_checked = True
        try:
            up_txt = upstream_path.read_text(encoding="utf-8")
            for name, expected_sha in PINNED_UPSTREAM_SNIPPET_DIGESTS.items():
                snippet = extract_upstream_snippet(up_txt, name)
                actual_sha = sha256_bytes(snippet.encode("utf-8"))
                upstream_digests[name] = actual_sha
                if actual_sha != expected_sha:
                    errors.append(
                        f"Upstream Lachesis `{name}` snippet SHA-256 mismatch: "
                        f"{actual_sha} != {expected_sha}"
                    )
        except Exception as exc:
            errors.append(f"Upstream Lachesis snippet check failed: {exc}")

    notice = bridge_root / "NOTICE"
    if not notice.is_file():
        errors.append(f"Missing {notice}")
    elif "Apache License, Version 2.0" not in notice.read_text(encoding="utf-8"):
        errors.append("NOTICE missing the Apache-2.0 attribution")

    gitignore = root_dir / ".gitignore"
    if not gitignore.is_file() or not any(
        line.strip() == ".lake/" for line in gitignore.read_text(encoding="utf-8").splitlines()
    ):
        errors.append("Root .gitignore missing the `.lake/` pattern (bridge build dir must stay untracked)")

    root_bridge_lean = bridge_root / "LachesisBridge.lean"
    bridged_refs: list[str] = []
    if not root_bridge_lean.is_file():
        errors.append(f"Missing {root_bridge_lean}")
    else:
        rb_stripped = strip_lean_comments_and_strings(root_bridge_lean.read_text(encoding="utf-8"))
        if "#verify_lachesis_bridge_axioms" not in rb_stripped:
            errors.append("LachesisBridge.lean missing `#verify_lachesis_bridge_axioms` gate")
        if "Lean.collectAxioms" not in rb_stripped:
            errors.append("LachesisBridge.lean missing `Lean.collectAxioms` audit")
        if "bridgedTheorems.Nodup" not in rb_stripped:
            errors.append("LachesisBridge.lean missing `bridgedTheorems.Nodup` uniqueness theorem")
        for allowed in ("propext", "Classical.choice", "Quot.sound"):
            if allowed not in rb_stripped:
                errors.append(f"LachesisBridge.lean missing allowed axiom `{allowed}`")
        bridged_refs = re.findall(r"``LachesisBridge\.[A-Za-z0-9_?'.]+", rb_stripped)
        if len(bridged_refs) != len(set(bridged_refs)):
            seen_refs: set[str] = set()
            dups = sorted({r for r in bridged_refs if r in seen_refs or seen_refs.add(r)})  # type: ignore[func-returns-value]
            errors.append(
                f"LachesisBridge.lean contains duplicate bridged theorem references: {dups}"
            )
        if len(set(bridged_refs)) < MIN_AUDITED_THEOREMS:
            errors.append(
                f"LachesisBridge.lean audits only {len(set(bridged_refs))} unique bridged theorems "
                f"(expected >= {MIN_AUDITED_THEOREMS})"
            )
    proof_files = [
        root_bridge_lean,
        *sorted((bridge_root / "LachesisBridge").rglob("*.lean")),
    ]
    if len(proof_files) < 3:
        errors.append("Expected LachesisBridge.lean, MirroredModel.lean, and Bridge.lean")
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
        "pinned_lachesis_rev": PINNED_LACHESIS_REV,
        "bridged_theorems_count": len(set(bridged_refs)),
        "slice_digests": slice_digests,
        "upstream_snippet_checked": upstream_checked,
        "upstream_snippet_digests": upstream_digests,
        "proof_files_checked": len(proof_files),
        "errors": errors,
    }


def _build_temp_root(tmp: Path, *, drift_mirror: bool = False) -> Path:
    root = tmp
    for rel in CANONICAL_SLICES:
        src = ROOT_DIR / rel
        dst = root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
    b_root = root / "verification" / "lachesis-bridge"
    (b_root / "LachesisBridge").mkdir(parents=True, exist_ok=True)
    for fn in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "NOTICE", "LachesisBridge.lean"):
        shutil.copy2(BRIDGE_DIR / fn, b_root / fn)
    for fn in ("MirroredModel.lean", "Bridge.lean"):
        shutil.copy2(BRIDGE_DIR / "LachesisBridge" / fn, b_root / "LachesisBridge" / fn)
    (root / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    if drift_mirror:
        mirrored = b_root / MIRRORED_MODEL_REL
        txt = mirrored.read_text(encoding="utf-8")
        txt = txt.replace("inductive PTXType where", "inductive DriftedPTXType where", 1)
        mirrored.write_text(txt, encoding="utf-8")
    return root


class SelfTests(unittest.TestCase):
    def test_live_repo_passes(self) -> None:
        rep = check_bridge_tree(ROOT_DIR)
        self.assertTrue(rep["ok"], rep)
        self.assertGreaterEqual(rep["bridged_theorems_count"], MIN_AUDITED_THEOREMS)  # type: ignore[arg-type]

    def test_detects_slice_drift_and_forbidden_token(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lachesis-sync-test-") as tmp:
            root = _build_temp_root(Path(tmp), drift_mirror=True)
            (root / "verification" / "lachesis-bridge" / "LachesisBridge" / "Bridge.lean").write_text(
                'def ok := "-- bv_decide in string"\ntheorem bad (x : Nat) : x = x := by bv_decide\n',
                encoding="utf-8",
            )
            rep = check_bridge_tree(root)
            self.assertFalse(rep["ok"])
            errs = "\n".join(str(e) for e in rep["errors"])  # type: ignore[union-attr]
            self.assertIn("Drift detected", errs)
            self.assertIn("Forbidden token `bv_decide`", errs)

    def test_detects_upstream_snippet_drift(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lachesis-upstream-test-") as tmp:
            root = _build_temp_root(Path(tmp))
            pkg = root / "verification" / "lachesis-bridge" / UPSTREAM_PKG_REL / UPSTREAM_THEOREM_REL
            pkg.parent.mkdir(parents=True, exist_ok=True)
            pkg.write_text(
                "theorem serial_of_safe (fit : Fit P) (safe : P.Safe) : SerialRealizable P :=\n"
                "  sorry\n\n"
                "theorem realizable_of_safe (fit : Fit P) (safe : P.Safe) : Realizable P :=\n"
                "  (serial_of_safe fit safe).admitted\n",
                encoding="utf-8",
            )
            rep = check_bridge_tree(root)
            self.assertFalse(rep["ok"])
            self.assertTrue(rep["upstream_snippet_checked"])  # type: ignore[arg-type]
            errs = "\n".join(str(e) for e in rep["errors"])  # type: ignore[union-attr]
            self.assertIn("serial_of_safe` snippet SHA-256 mismatch", errs)

    def test_rejects_duplicate_and_undercounted_bridged_theorems(self) -> None:
        with tempfile.TemporaryDirectory(prefix="lachesis-thm-ratchet-") as tmp:
            root = _build_temp_root(Path(tmp))
            b_root = root / "verification" / "lachesis-bridge"
            orig = (BRIDGE_DIR / "LachesisBridge.lean").read_text(encoding="utf-8")
            first = re.search(r"``LachesisBridge\.[A-Za-z0-9_?'.]+", orig).group(0)  # type: ignore[union-attr]
            second = re.findall(r"``LachesisBridge\.[A-Za-z0-9_?'.]+", orig)[1]
            dup = orig.replace(second, first, 1)
            self.assertNotEqual(dup, orig)
            (b_root / "LachesisBridge.lean").write_text(dup, encoding="utf-8")
            rep_dup = check_bridge_tree(root)
            self.assertFalse(rep_dup["ok"])
            errs_dup = "\n".join(str(e) for e in rep_dup["errors"])  # type: ignore[union-attr]
            self.assertIn("duplicate bridged theorem references", errs_dup)

            short = (
                "import LachesisBridge.Bridge\nimport Lean\n"
                f"def bridgedTheorems := [{first}]\n"
                "theorem bridgedTheorems_nodup : bridgedTheorems.Nodup := by decide\n"
                "def chk := Lean.collectAxioms\n"
                "#verify_lachesis_bridge_axioms\n"
            )
            (b_root / "LachesisBridge.lean").write_text(short, encoding="utf-8")
            rep_short = check_bridge_tree(root)
            self.assertFalse(rep_short["ok"])
            errs_short = "\n".join(str(e) for e in rep_short["errors"])  # type: ignore[union-attr]
            self.assertIn(f"expected >= {MIN_AUDITED_THEOREMS}", errs_short)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sync", action="store_true", help="Re-render MirroredModel.lean from canonical slices")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()

    if args.self_test:
        res = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(SelfTests)
        )
        return 0 if res.wasSuccessful() else 1

    rep = check_bridge_tree(ROOT_DIR, sync_mirrors=args.sync)
    if args.json:
        print(json.dumps(rep, indent=2, sort_keys=True))
    else:
        print(
            f"[lachesis-bridge-sync] ok={rep['ok']} "
            f"rev={str(rep['pinned_lachesis_rev'])[:12]} "
            f"theorems={rep.get('bridged_theorems_count', 0)} "
            f"slices={len(rep.get('slice_digests', {}))} "
            f"upstream_checked={rep.get('upstream_snippet_checked', False)} "
            f"proof_files={rep.get('proof_files_checked', 0)}"
        )
    if not rep["ok"]:
        for err in rep["errors"]:  # type: ignore[union-attr]
            print(f"  [ERROR] {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())