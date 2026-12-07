#!/usr/bin/env python3
"""Verify 1-to-1 C-ABI signature agreement between `LeanNative/Backend/RuntimeAbi.lean`
and `runtime/lean_native_rt.c`.

Checks:
1. Every `RuntimeShimAbi` registered in `LeanNative/Backend/RuntimeAbi.lean` has a corresponding
   `LEAN_EXPORT` declaration in `runtime/lean_native_rt.c`.
2. Parameter count and ABI slot types (`ptr`, `i64`, `i32`, `i8`, `i1`, `void`) match identically.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent

LEAN_ABI_RE = re.compile(
    r'\{\s*symbol\s*:=\s*"([^"]+)"\s*,\s*paramTys\s*:=\s*\[([^\]]*)\]\s*,\s*retTy\s*:=\s*([^\}]+?)\s*\}'
)
C_EXPORT_RE = re.compile(
    r"^LEAN_EXPORT\s+([A-Za-z0-9_*\s]+?)\s+(lean_native_rt_[A-Za-z0-9_]+)\s*\(([^)]*)\)\s*;",
    re.M,
)

C_TO_LLVM = {
    "void": "void",
    "lean_obj_res": "ptr",
    "b_lean_obj_res": "ptr",
    "lean_obj_arg": "ptr",
    "b_lean_obj_arg": "ptr",
    "u_lean_obj_arg": "ptr",
    "void *": "ptr",
    "void*": "ptr",
    "size_t": "i64",
    "uint64_t": "i64",
    "uint32_t": "i32",
    "unsigned": "i32",
    "uint16_t": "i16",
    "uint8_t": "i8",
    "bool": "i1",
}


def normalize_lean_ty(raw: str) -> str:
    s = raw.strip()
    if s == ".ptr" or re.match(r"^\(?\.ptr\s+0\)?$", s):
        return "ptr"
    if s == ".void":
        return "void"
    m = re.match(r"^\(?\.int\s+\.(i1|i8|i16|i32|i64)\)?$", s)
    if m:
        return m.group(1)
    raise ValueError(f"Unrecognized Lean LLVMType token: {raw!r}")


def normalize_c_ty(raw: str) -> str:
    t = " ".join(raw.strip().split())
    if t in C_TO_LLVM:
        return C_TO_LLVM[t]
    parts = t.split()
    if len(parts) >= 2 and " ".join(parts[:-1]) in C_TO_LLVM:
        return C_TO_LLVM[" ".join(parts[:-1])]
    if parts and parts[0] in C_TO_LLVM:
        return C_TO_LLVM[parts[0]]
    raise ValueError(f"Unrecognized C ABI type: {raw!r}")


def check_runtime_abi(root_dir: Path) -> dict[str, object]:
    lean_path = root_dir / "LeanNative" / "Backend" / "RuntimeAbi.lean"
    c_path = root_dir / "runtime" / "lean_native_rt.c"
    errors: list[str] = []

    if not lean_path.is_file():
        return {"ok": False, "errors": [f"Missing {lean_path}"]}
    if not c_path.is_file():
        return {"ok": False, "errors": [f"Missing {c_path}"]}

    c_exports: dict[str, tuple[list[str], str]] = {}
    for m in C_EXPORT_RE.finditer(c_path.read_text(encoding="utf-8")):
        ret_raw, sym, params_raw = m.group(1), m.group(2), m.group(3).strip()
        try:
            ret_ty = normalize_c_ty(ret_raw)
            if params_raw in ("", "void"):
                p_tys: list[str] = []
            else:
                p_tys = [normalize_c_ty(p) for p in params_raw.split(",")]
            c_exports[sym] = (p_tys, ret_ty)
        except ValueError as exc:
            errors.append(f"{sym}: {exc}")

    lean_entries = list(LEAN_ABI_RE.finditer(lean_path.read_text(encoding="utf-8")))
    if not lean_entries:
        errors.append("No RuntimeShimAbi entries parsed from RuntimeAbi.lean")

    seen: set[str] = set()
    for m in lean_entries:
        sym, params_raw, ret_raw = m.group(1), m.group(2).strip(), m.group(3).strip()
        if sym in seen:
            errors.append(f"Duplicate RuntimeShimAbi symbol: {sym}")
        seen.add(sym)
        p_tys = [] if not params_raw else [normalize_lean_ty(x) for x in params_raw.split(",")]
        ret_ty = normalize_lean_ty(ret_raw)
        if sym not in c_exports:
            errors.append(f"Symbol {sym} missing from runtime/lean_native_rt.c")
            continue
        c_params, c_ret = c_exports[sym]
        if p_tys != c_params or ret_ty != c_ret:
            errors.append(
                f"ABI mismatch for {sym}: Lean=({p_tys} -> {ret_ty}) vs C=({c_params} -> {c_ret})"
            )

    extra_c = sorted(set(c_exports.keys()) - seen)
    if extra_c:
        errors.append(
            f"Unregistered C export(s) in runtime/lean_native_rt.c missing from RuntimeAbi.lean: {extra_c}"
        )

    return {
        "ok": len(errors) == 0,
        "checked_shims": len(lean_entries),
        "c_exports_found": len(c_exports),
        "errors": errors,
    }


class SelfTests(unittest.TestCase):
    def test_live_repo_passes(self) -> None:
        rep = check_runtime_abi(ROOT_DIR)
        self.assertTrue(rep["ok"], rep)
        self.assertGreaterEqual(int(rep["checked_shims"]), 30)  # type: ignore[arg-type]

    def test_detects_arity_and_return_mismatch(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rt-abi-test-") as tmp:
            root = Path(tmp)
            (root / "LeanNative" / "Backend").mkdir(parents=True)
            (root / "runtime").mkdir(parents=True)
            (root / "runtime" / "lean_native_rt.c").write_text(
                "LEAN_EXPORT lean_obj_res lean_native_rt_nat_add(b_lean_obj_arg a0, b_lean_obj_arg a1);\n",
                encoding="utf-8",
            )
            (root / "LeanNative" / "Backend" / "RuntimeAbi.lean").write_text(
                'def allRuntimeShimAbis := [{ symbol := "lean_native_rt_nat_add", paramTys := [.ptr], retTy := .int .i64 }]\n',
                encoding="utf-8",
            )
            rep = check_runtime_abi(root)
            self.assertFalse(rep["ok"])
            self.assertIn("ABI mismatch", "\n".join(rep["errors"]))  # type: ignore[arg-type]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        res = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(SelfTests)
        )
        return 0 if res.wasSuccessful() else 1
    rep = check_runtime_abi(ROOT_DIR)
    if args.json:
        print(json.dumps(rep, indent=2, sort_keys=True))
    else:
        print(
            f"[runtime-abi-sync] ok={rep['ok']} shims={rep.get('checked_shims', 0)} c_exports={rep.get('c_exports_found', 0)}"
        )
    if not rep["ok"]:
        for err in rep["errors"]:  # type: ignore[union-attr]
            print(f"  [ERROR] {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
