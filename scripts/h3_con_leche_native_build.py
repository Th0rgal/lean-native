#!/usr/bin/env python3
"""H3.4 (Slice 42, C6–C8, C10): Multi-module hybrid native `-O3` builder for `con-leche`.

Orchestrates:
1. 8-way parallel Lean hybrid lowering & LLVM IR emission across all 124 `con-leche` closure modules
   using `scripts/h3_con_leche_native_build.lean` (exact `RealLCNFBridge` context, `v4.35.0`
   `lp_con_x2dleche_*` / `_lean_main` symbol mangling, disjoint `native_proved` / `native_lowered`
   / `stock_linked` classification).
2. Parallel `clang -c -O3` compilation of all emitted LNIR `.ll` units + `runtime/lean_native_rt.c`.
3. Clean ELF linking WITHOUT `-Wl,--allow-multiple-definition`: extracts strong `T` symbols
   defined by LNIR `.o`s, weakens those symbols in copies of the 124 stock `.o`s via
   `objcopy --weaken-symbols`, and links `con-leche-native` cleanly against pinned `libleanshared.so`.
4. `nm` symbol-resolution receipt verification (every claimed native symbol is `T` in LNIR `.o`,
   0 `initialize_*` / `_init_*` / `*_closed_*` native symbols, 0 `--allow-multiple-definition`).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT_DIR
DRIVER = ROOT_DIR / "scripts" / "h3_con_leche_native_build.lean"
RUNTIME_C = ROOT_DIR / "runtime" / "lean_native_rt.c"
def _resolve_sysroot() -> Path:
    try:
        out = subprocess.run(
            ["lean", "--print-prefix"], cwd=LEAN_DIR, capture_output=True, text=True, check=True
        ).stdout.strip()
        if out:
            return Path(out)
    except Exception:
        pass
    return Path("/var/lib/sandboxed-node/caches/elan/toolchains/leanprover--lean4---v4.36.0")


SYSROOT = _resolve_sysroot()


def is_init_or_closed(sym: str) -> bool:
    return (
        sym.startswith("initialize_")
        or sym.startswith("runtime_initialize_")
        or sym.startswith("meta_initialize_")
        or sym.startswith("_init_l_")
        or sym.startswith("_init_lp_")
        or "_closed_" in sym
        or "___init_" in sym
    )


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def get_lean_path() -> str:
    env = {**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    out = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=LEAN_DIR, env=env, check=True, capture_output=True, text=True,
    ).stdout.strip()
    return out


def run_worker(worker_id: int, target_mods: list[str], all_mods: list[str],
               olean_dir: Path, stock_syms: Path, work_dir: Path, lean_path: str) -> tuple[int, Path, Path, str]:
    ll_path = work_dir / f"lnir_w{worker_id}.ll"
    tsv_path = work_dir / f"manifest_w{worker_id}.tsv"
    log_path = work_dir / f"worker_w{worker_id}.log"
    lean_bin = SYSROOT / "bin" / "lean"
    cmd = [
        str(lean_bin), "--run", str(DRIVER),
        str(olean_dir), str(stock_syms), str(worker_id),
        ",".join(target_mods), str(ll_path), str(tsv_path),
        *all_mods,
    ]
    env = {**os.environ, "LEAN_PATH": lean_path, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    with log_path.open("w", encoding="utf-8") as logf:
        proc = subprocess.run(cmd, cwd=LEAN_DIR, env=env, stdout=subprocess.PIPE, stderr=logf, text=True)
    if proc.returncode != 0:
        err_tail = log_path.read_text(encoding="utf-8", errors="replace")[-2000:]
        raise RuntimeError(
            f"worker {worker_id} failed rc={proc.returncode}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{err_tail}"
        )
    return worker_id, ll_path, tsv_path, proc.stdout.strip()


def is_llvm_bitcode(p: Path) -> bool:
    with p.open("rb") as f:
        hdr = f.read(4)
    return hdr in (b"BC\xc0\xde", b"\xde\xc0\x17\x0b")


def nm_defined_text_syms(obj_paths: list[Path], use_llvm_nm: bool = False) -> set[str]:
    syms: set[str] = set()
    llvm_nm_bin = shutil.which("llvm-nm")
    clang = SYSROOT / "bin" / "clang"
    for p in obj_paths:
        is_bc = is_llvm_bitcode(p)
        out = ""
        if is_bc or use_llvm_nm:
            if llvm_nm_bin:
                proc = subprocess.run([llvm_nm_bin, "--defined-only", str(p)], capture_output=True, text=True)
                if proc.returncode == 0:
                    out = proc.stdout
            if not out and is_bc:
                # Handle LLVM version skew (e.g. sysroot LLVM 23 bitcode vs system llvm-nm 18)
                # by lowering the bitcode object to a scratch -O0 ELF object with sysroot clang.
                with tempfile.TemporaryDirectory(prefix="nm-bc-") as td:
                    tmp_elf = Path(td) / "bc_inspect.o"
                    subprocess.run(
                        [str(clang), "-x", "ir", "-c", "-O0", "-Wno-override-module", str(p), "-o", str(tmp_elf)],
                        check=True,
                        capture_output=True,
                        text=True,
                    )
                    out = subprocess.run(
                        ["nm", "--defined-only", str(tmp_elf)], check=True, capture_output=True, text=True
                    ).stdout
        else:
            out = subprocess.run(["nm", "--defined-only", str(p)], check=True, capture_output=True, text=True).stdout
        for line in out.splitlines():
            parts = line.split()
            if len(parts) >= 3 and parts[1] == "T":
                syms.add(parts[2])
    return syms


_LL_DEFINE_RE = re.compile(r"^\s*define\b.*@([A-Za-z0-9_.$]+)\s*\(")
_LL_CALL_RE = re.compile(r"\b(?:tail\s+|musttail\s+|notail\s+)?call\b[^@\n]*@([A-Za-z0-9_.$]+)\s*\(")
_OBJDUMP_FN_RE = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:$")
_OBJDUMP_BRANCH_TARGET_RE = re.compile(r"\b(?:callq?|jmpq?)\b.*<([A-Za-z0-9_.$]+)(?:@plt)?>")


def count_inlined_cross_module_calls(
    ll_paths: list[Path],
    rt_syms: set[str],
    final_bin: Path,
) -> tuple[int, int, int]:
    """Measure exact cross-module call sites inlined between LNIR `.ll` units and `lean_native_rt.c`.

    Returns `(pre_lto_cross_calls, remaining_cross_calls, inlined_cross_calls)` by comparing
    cross-unit `@callee` calls in the emitted `.ll` units against remaining direct `call`/`jmp`
    targets inside each caller function in `objdump -d final_bin`.
    """
    defined_unit: dict[str, int] = {}
    calls_by_fn: dict[str, Counter[str]] = {}
    for uidx, llp in enumerate(ll_paths):
        cur_fn: str | None = None
        for line in llp.read_text(encoding="utf-8", errors="replace").splitlines():
            m_def = _LL_DEFINE_RE.match(line)
            if m_def:
                cur_fn = m_def.group(1)
                defined_unit[cur_fn] = uidx
                calls_by_fn.setdefault(cur_fn, Counter())
                continue
            if cur_fn is not None:
                if line.startswith("}"):
                    cur_fn = None
                    continue
                for m_call in _LL_CALL_RE.finditer(line):
                    calls_by_fn[cur_fn][m_call.group(1)] += 1

    cross_pre: dict[tuple[str, str], int] = {}
    for caller, callee_counts in calls_by_fn.items():
        caller_u = defined_unit[caller]
        for callee, cnt in callee_counts.items():
            if callee == caller:
                continue
            if (callee in defined_unit and defined_unit[callee] != caller_u) or (callee in rt_syms):
                cross_pre[(caller, callee)] = cross_pre.get((caller, callee), 0) + cnt

    if not cross_pre or not shutil.which("objdump"):
        total_pre = sum(cross_pre.values())
        return total_pre, total_pre, 0

    callers_of_interest = {caller for caller, _ in cross_pre}
    dis = subprocess.run(
        ["objdump", "-d", str(final_bin)], check=True, capture_output=True, text=True
    ).stdout
    rem_counts: Counter[tuple[str, str]] = Counter()
    cur_dis_fn: str | None = None
    for line in dis.splitlines():
        m_fn = _OBJDUMP_FN_RE.match(line)
        if m_fn:
            name = m_fn.group(1)
            cur_dis_fn = name if name in callers_of_interest else None
            continue
        if cur_dis_fn is not None:
            m_br = _OBJDUMP_BRANCH_TARGET_RE.search(line)
            if m_br:
                callee = m_br.group(1)
                if (cur_dis_fn, callee) in cross_pre:
                    rem_counts[(cur_dis_fn, callee)] += 1

    total_pre = sum(cross_pre.values())
    total_rem = 0
    total_inlined = 0
    for key, pre_n in cross_pre.items():
        rem_n = min(pre_n, rem_counts.get(key, 0))
        total_rem += rem_n
        total_inlined += max(0, pre_n - rem_n)
    return total_pre, total_rem, total_inlined


def resolve_lld() -> Path | None:
    bundled = SYSROOT / "bin" / "ld.lld"
    if bundled.is_file():
        return bundled
    found = shutil.which("ld.lld")
    return Path(found) if found else None


def run_self_test() -> int:
    """Self-test both `--lto=off` and `--lto=thin` on multi-unit LNIR `.ll` + `lean_native_rt.c`
    + weakened mock stock ELF `.o` (0 `--allow-multiple-definition`, 0 parity mismatches,
    measurable cross-module inlining under `--lto=thin`)."""
    clang = SYSROOT / "bin" / "clang"
    lld = resolve_lld()
    if lld is None:
        raise SystemExit("self-test failed: ld.lld not found")
    inc_dir = SYSROOT / "include"
    clang_inc = SYSROOT / "include" / "clang"
    lib_dir = SYSROOT / "lib" / "lean"

    with tempfile.TemporaryDirectory(prefix="lane4-lto-test-") as td_s:
        td = Path(td_s)
        ll_a = td / "unit_a.ll"
        ll_b = td / "unit_b.ll"
        stock_c = td / "stock_mock.c"
        harness_c = td / "harness.c"

        ll_a.write_text(
            "define dso_local i64 @lnir_step_helper(i64 %x, i64 %y) {\n"
            "entry:\n"
            "  %mul = mul i64 %x, 3\n"
            "  %add = add i64 %mul, %y\n"
            "  %xor = xor i64 %add, 7\n"
            "  ret i64 %xor\n"
            "}\n",
            encoding="utf-8",
        )
        ll_b.write_text(
            "declare dso_local i64 @lnir_step_helper(i64, i64)\n"
            "define dso_local i64 @lnir_fold_kernel(i64 %n, i64 %seed) {\n"
            "entry:\n"
            "  br label %loop\n"
            "loop:\n"
            "  %i = phi i64 [ 0, %entry ], [ %i_next, %loop ]\n"
            "  %acc = phi i64 [ %seed, %entry ], [ %acc_next, %loop ]\n"
            "  %acc_next = call i64 @lnir_step_helper(i64 %acc, i64 %i)\n"
            "  %i_next = add i64 %i, 1\n"
            "  %cond = icmp ult i64 %i_next, %n\n"
            "  br i1 %cond, label %loop, label %done\n"
            "done:\n"
            "  ret i64 %acc_next\n"
            "}\n",
            encoding="utf-8",
        )
        # Stock ELF object defines the overridden symbol (weakened via objcopy) + a non-overridden helper
        stock_c.write_text(
            "#include <stdint.h>\n"
            "int64_t lnir_step_helper(int64_t x, int64_t y) { return x - y - 999999; }\n"
            "int64_t stock_unoverridden(int64_t x) { return x + 11; }\n",
            encoding="utf-8",
        )
        harness_c.write_text(
            "#include <stdio.h>\n"
            "#include <stdint.h>\n"
            "extern int64_t lnir_fold_kernel(int64_t n, int64_t seed);\n"
            "extern int64_t stock_unoverridden(int64_t x);\n"
            "int main(void) {\n"
            "  int64_t a = lnir_fold_kernel(1000, 5);\n"
            "  int64_t b = stock_unoverridden(a);\n"
            "  printf(\"%lld %lld\\n\", (long long)a, (long long)b);\n"
            "  return 0;\n"
            "}\n",
            encoding="utf-8",
        )

        stock_o = td / "stock_mock.o"
        harness_o = td / "harness.o"
        subprocess.run([str(clang), "-c", "-O3", f"-isystem{clang_inc}", str(stock_c), "-o", str(stock_o)], check=True)
        subprocess.run([str(clang), "-c", "-O3", f"-isystem{clang_inc}", str(harness_c), "-o", str(harness_o)], check=True)
        weaken = td / "weaken.txt"
        weaken.write_text("lnir_step_helper\nlnir_fold_kernel\n", encoding="utf-8")
        subprocess.run(["objcopy", f"--weaken-symbols={weaken}", str(stock_o)], check=True)

        outputs: dict[str, str] = {}
        inlined_by_mode: dict[str, int] = {}
        for mode in ("off", "thin"):
            lto_c = ["-flto=thin"] if mode == "thin" else []
            obj_a = td / f"a_{mode}.o"
            obj_b = td / f"b_{mode}.o"
            rt_o = td / f"rt_{mode}.o"
            subprocess.run([str(clang), "-c", "-O3", *lto_c, "-Wno-override-module", str(ll_a), "-o", str(obj_a)], check=True)
            subprocess.run([str(clang), "-c", "-O3", *lto_c, "-Wno-override-module", str(ll_b), "-o", str(obj_b)], check=True)
            subprocess.run([
                str(clang), "-c", "-O3", *lto_c, "-DNDEBUG",
                f"-I{inc_dir}", f"-isystem{clang_inc}", str(RUNTIME_C), "-o", str(rt_o),
            ], check=True)
            syms = nm_defined_text_syms([obj_a, obj_b], use_llvm_nm=(mode == "thin"))
            assert {"lnir_step_helper", "lnir_fold_kernel"} <= syms, f"missing LNIR syms in {mode}: {syms}"
            rt_syms = nm_defined_text_syms([rt_o], use_llvm_nm=(mode == "thin"))
            assert "lean_native_rt_nat_dec_eq" in rt_syms, f"missing runtime shim in {mode}"
            if mode == "thin":
                assert is_llvm_bitcode(obj_a) and is_llvm_bitcode(obj_b) and is_llvm_bitcode(rt_o)
            bin_p = td / f"bin_{mode}"
            link_cmd = [str(clang), "-O3"]
            if mode == "thin":
                link_cmd += [f"-fuse-ld={lld}", "-flto=thin"]
            link_cmd += [
                str(obj_a), str(obj_b), str(rt_o), str(stock_o), str(harness_o),
                f"-L{lib_dir}", "-lleanshared", f"-Wl,-rpath,{lib_dir}",
                "-lm", "-lpthread", "-ldl", "-o", str(bin_p),
            ]
            assert not any("allow-multiple-definition" in f for f in link_cmd)
            subprocess.run(link_cmd, check=True)
            out = subprocess.run([str(bin_p)], check=True, capture_output=True, text=True).stdout.strip()
            outputs[mode] = out
            _, _, inlined = count_inlined_cross_module_calls([ll_a, ll_b], rt_syms, bin_p)
            inlined_by_mode[mode] = inlined

        assert outputs["off"] == outputs["thin"], f"LTO parity mismatch: {outputs}"
        assert inlined_by_mode["thin"] >= 1, f"expected >=1 cross-module inline under thin LTO, got {inlined_by_mode}"
        print(
            f"[h3-native-build] self-test OK: off==thin ({outputs['thin']}), "
            f"inlined_cross_module_calls off={inlined_by_mode['off']} thin={inlined_by_mode['thin']}, "
            f"0 --allow-multiple-definition"
        )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--con-leche-dir", type=Path, default=None)
    ap.add_argument("--build-dir", type=Path, default=Path("/tmp/s42-build"))
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--lto", choices=("off", "thin"), default="off",
                    help="Cross-module bitcode LTO mode for LNIR .ll + lean_native_rt.c (default: off)")
    ap.add_argument("--out-bin", type=Path, default=None)
    ap.add_argument("--out-receipt", type=Path, default=None)
    ap.add_argument("--lowering-json", type=Path, default=ROOT_DIR / "benchmarks" / "h3_con_leche_lowering.json")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test()
    if args.con_leche_dir is None:
        ap.error("--con-leche-dir is required unless --self-test is passed")

    t_start = time.monotonic()
    build_dir = args.build_dir
    work_dir = build_dir / "hybrid_work"
    work_dir.mkdir(parents=True, exist_ok=True)
    out_bin = args.out_bin or (build_dir / "con-leche-native")
    out_receipt = args.out_receipt or (build_dir / "con_leche_native_build_receipt.json")

    clang = SYSROOT / "bin" / "clang"
    inc_dir = SYSROOT / "include"
    clang_inc = SYSROOT / "include" / "clang"
    lib_dir = SYSROOT / "lib" / "lean"

    sys.path.insert(0, str(ROOT_DIR / "scripts"))
    import h3_con_leche_census as census  # noqa: E402
    all_mods = sorted(m.replace("/", ".") for m in census.closure_files(args.con_leche_dir, "Main"))
    olean_dir = args.con_leche_dir / ".lake" / "build" / "lib" / "lean"
    stock_objs_dir = build_dir / "stock_objs"
    stock_syms_file = build_dir / "stock_T_syms.txt"
    if not stock_syms_file.is_file():
        raise SystemExit(f"missing {stock_syms_file}; compile stock objects first")

    # Round-robin shard modules across workers for load balance
    n_workers = max(1, min(args.workers, len(all_mods)))
    shards: list[list[str]] = [[] for _ in range(n_workers)]
    for i, m in enumerate(all_mods):
        shards[i % n_workers].append(m)

    lean_path = get_lean_path()
    print(f"[s42-build] launching {n_workers} parallel hybrid LLVM workers over {len(all_mods)} modules...", flush=True)
    ll_paths: list[Path] = []
    tsv_paths: list[Path] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as pool:
        futs = [
            pool.submit(run_worker, wid, shards[wid], all_mods, olean_dir, stock_syms_file, work_dir, lean_path)
            for wid in range(n_workers)
        ]
        for f in concurrent.futures.as_completed(futs):
            wid, llp, tsvp, summary = f.result()
            ll_paths.append(llp)
            tsv_paths.append(tsvp)
            print(f"  {summary}", flush=True)
    ll_paths.sort()
    tsv_paths.sort()

    # Merge manifest rows
    rows = []
    for tsvp in tsv_paths:
        for line in tsvp.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            parts = (line.split("\t") + [""])[:5]
            rows.append({
                "module": parts[0],
                "name": parts[1],
                "c_sym": parts[2],
                "classification": parts[3],
                "reason": parts[4],
            })
    rows.sort(key=lambda r: (r["module"], r["name"]))
    counts = Counter(r["classification"] for r in rows)
    stock_reasons = Counter(r["reason"] for r in rows if r["classification"] == "stock_linked")
    native_rows = [r for r in rows if r["classification"] in ("native_proved", "native_lowered")]
    native_decls = sorted(
        (
            {
                "name": r["name"],
                "module": r["module"],
                "c_sym": r["c_sym"],
                "classification": r["classification"],
            }
            for r in native_rows
        ),
        key=lambda r: r["name"],
    )
    native_syms = sorted({r["c_sym"] for r in native_decls})

    print(
        f"[s42-build] manifest merged: total={len(rows)} native_proved={counts['native_proved']} "
        f"native_lowered={counts['native_lowered']} stock_linked={counts['stock_linked']}",
        flush=True,
    )

    # Compile emitted LNIR .ll files at -O3 (optionally -flto=thin bitcode) in parallel
    lto_mode = args.lto
    lto_compile_flags = ["-flto=thin"] if lto_mode == "thin" else []
    lld_path = resolve_lld() if lto_mode == "thin" else None
    if lto_mode == "thin" and lld_path is None:
        raise SystemExit("--lto=thin requested but ld.lld was not found")

    lnir_objs: list[Path] = []
    def compile_ll(llp: Path) -> Path:
        objp = llp.with_suffix(".o")
        subprocess.run(
            [str(clang), "-c", "-O3", *lto_compile_flags, "-Wno-override-module", str(llp), "-o", str(objp)],
            check=True,
        )
        return objp

    with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as pool:
        lnir_objs = sorted(pool.map(compile_ll, ll_paths))

    # Compile runtime C shim at -O3 (optionally -flto=thin bitcode for cross-module inlining)
    rt_obj = work_dir / "lean_native_rt.o"
    subprocess.run(
        [
            str(clang), "-c", "-O3", *lto_compile_flags, "-DNDEBUG",
            f"-I{inc_dir}", f"-isystem{clang_inc}",
            str(RUNTIME_C), "-o", str(rt_obj),
        ],
        check=True,
    )

    # Verify nm / llvm-nm defined `T` symbols on LNIR objects (C8)
    lnir_text_syms = nm_defined_text_syms(lnir_objs, use_llvm_nm=(lto_mode == "thin"))
    rt_text_syms = nm_defined_text_syms([rt_obj], use_llvm_nm=(lto_mode == "thin"))
    bitcode_inputs = [p.name for p in [*lnir_objs, rt_obj] if is_llvm_bitcode(p)]
    bad_init_syms = sorted(s for s in lnir_text_syms if is_init_or_closed(s))
    missing_native_syms = sorted(s for s in native_syms if s not in lnir_text_syms)
    if bad_init_syms:
        raise SystemExit(f"C8 violation: LNIR objects define forbidden init/closed symbols: {bad_init_syms[:10]}")
    if missing_native_syms:
        raise SystemExit(f"C8 violation: claimed native symbols missing from LNIR .o: {missing_native_syms[:10]}")
    if not native_syms:
        raise SystemExit("C8 violation: 0 native symbols emitted")

    # Copy stock .o files and weaken overridden native symbols via objcopy (ZERO --allow-multiple-definition!)
    weak_dir = build_dir / "stock_objs_weak"
    if weak_dir.exists():
        shutil.rmtree(weak_dir)
    shutil.copytree(stock_objs_dir, weak_dir)
    weaken_list = work_dir / "weaken_syms.txt"
    weaken_list.write_text("\n".join(native_syms) + "\n", encoding="utf-8")
    weak_objs = sorted(weak_dir.rglob("*.o"))

    def weaken_obj(op: Path) -> None:
        subprocess.run(["objcopy", f"--weaken-symbols={weaken_list}", str(op)], check=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=n_workers) as pool:
        list(pool.map(weaken_obj, weak_objs))

    # Clean link WITHOUT -Wl,--allow-multiple-definition!
    link_inputs_file = work_dir / "link_inputs.rsp"
    all_link_objs = [str(p) for p in lnir_objs] + [str(rt_obj)] + [str(p) for p in weak_objs]
    link_inputs_file.write_text("\n".join(all_link_objs) + "\n", encoding="utf-8")
    link_flags = ["-O3"]
    if lto_mode == "thin":
        link_flags += [f"-fuse-ld={lld_path}", "-flto=thin"]
    link_flags += [
        f"@{link_inputs_file}",
        f"-L{lib_dir}", "-lleanshared", f"-Wl,-rpath,{lib_dir}",
        "-lm", "-lpthread", "-ldl",
        "-o", str(out_bin),
    ]
    assert not any("allow-multiple-definition" in f for f in link_flags)
    subprocess.run([str(clang), *link_flags], check=True)
    pre_cross_calls, rem_cross_calls, inlined_cross_calls = count_inlined_cross_module_calls(
        ll_paths, rt_text_syms, out_bin
    )

    # Verify nm on final linked binary
    final_nm = subprocess.run(["nm", "--defined-only", str(out_bin)], check=True, capture_output=True, text=True).stdout
    final_t_syms = {
        parts[2]
        for line in final_nm.splitlines()
        for parts in [line.split()]
        if len(parts) >= 3 and parts[1] == "T"
    }
    missing_final = [s for s in native_syms if s not in final_t_syms]
    if missing_final:
        raise SystemExit(f"C8 violation: native symbols missing from final linked binary: {missing_final[:10]}")

    clang_ver = subprocess.run([str(clang), "--version"], check=True, capture_output=True, text=True).stdout.splitlines()[0]
    wall_s = round(time.monotonic() - t_start, 2)
    native_total = counts["native_proved"] + counts["native_lowered"]
    non_pin_rows = [r for r in rows if r["module"] != "ConLeche.Kernel.NatOpPins"]
    non_pin_native = sum(1 for r in non_pin_rows if r["classification"] in ("native_proved", "native_lowered"))

    import h3_con_leche_lowering as h3_low  # noqa: E402

    native_decls_sha = h3_low.native_declarations_sha256(native_decls)
    proof_accounting = None
    lowering_rows_sha = None
    if args.lowering_json.is_file():
        lowering_doc = json.loads(args.lowering_json.read_text(encoding="utf-8"))
        low_rows = lowering_doc.get("lowered_declarations", [])
        non_low_rows = lowering_doc.get("non_lowered_declarations", [])
        lowering_rows_sha = h3_low.compute_rows_sha256(low_rows + non_low_rows)
        low_by_name = {r["name"]: r for r in low_rows}
        non_low_by_name = {r["name"]: r for r in non_low_rows}
        all_match = all(
            (nd["name"] in low_by_name)
            or (
                nd["classification"] == "native_lowered"
                and nd["name"] in non_low_by_name
                and non_low_by_name[nd["name"]].get("status") == "rejected"
            )
            for nd in native_decls
        )
        if all_match:
            rp, rs = h3_low.compute_closure_readiness(low_rows)
            wmp, wmrn, wmmc = h3_low.compute_whole_module_closure_sets(low_rows)
            proof_accounting = h3_low.compute_native_receipt_proof_accounting(
                native_decls, low_by_name, rp, rs, wmp, wmrn, wmmc
            )

    receipt = {
        "binary": str(out_bin),
        "binary_sha256": sha256_file(out_bin),
        "binary_bytes": out_bin.stat().st_size,
        "wall_seconds": wall_s,
        "clang_version": clang_ver,
        "opt_flags": (
            "-O3 -flto=thin (clang + ld.lld LLVM 23 ThinLTO bitcode pipeline; fail-closed, 0 silent fallback)"
            if lto_mode == "thin"
            else "-O3 (clang integrated LLVM 23 pass pipeline; fail-closed, 0 silent fallback)"
        ),
        "lto_mode": lto_mode,
        "bitcode_inputs": bitcode_inputs,
        "pre_lto_cross_module_calls": pre_cross_calls,
        "remaining_cross_module_calls": rem_cross_calls,
        "inlined_cross_module_calls": inlined_cross_calls,
        "allow_multiple_definition": False,
        "link_method": (
            "objcopy --weaken-symbols on overridden stock ELF T symbols + ld.lld -flto=thin link (0 --allow-multiple-definition)"
            if lto_mode == "thin"
            else "objcopy --weaken-symbols on overridden stock T symbols + clean ELF link (0 --allow-multiple-definition)"
        ),
        "modules": len(all_mods),
        "total_declarations": len(rows),
        "native_proved": counts["native_proved"],
        "native_lowered": counts["native_lowered"],
        "native_symbols": len(native_syms),
        "stock_linked": counts["stock_linked"],
        "native_fraction": round(native_total / len(rows), 6) if rows else 0.0,
        "native_fraction_excluding_pin_tables": round(non_pin_native / len(non_pin_rows), 6) if non_pin_rows else 0.0,
        "non_pin_total_declarations": len(non_pin_rows),
        "non_pin_native_declarations": non_pin_native,
        "native_declarations_sha256": native_decls_sha,
        "native_declarations": native_decls,
        "nm_receipt": {
            "lnir_obj_count": len(lnir_objs),
            "lnir_defined_text_symbols": len(lnir_text_syms),
            "claimed_native_symbols": len(native_syms),
            "claimed_native_present_in_lnir_obj": len(native_syms) - len(missing_native_syms),
            "claimed_native_present_in_final_bin": len(native_syms) - len(missing_final),
            "native_init_or_closed_symbols": len(bad_init_syms),
            "allow_multiple_definition_flag_used": False,
            "sample_native_symbols": native_syms[:12],
        },
        "stock_linked_top_reasons": [
            {"reason": k, "declarations": v}
            for k, v in sorted(stock_reasons.items(), key=lambda kv: (-kv[1], kv[0]))[:15]
        ],
    }
    if lowering_rows_sha is not None:
        receipt["lowering_rows_sha256"] = lowering_rows_sha
    if proof_accounting is not None:
        receipt["proof_accounting"] = proof_accounting
    out_receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"[s42-build] SUCCESS in {wall_s}s: {out_bin} ({receipt['binary_bytes']}B, sha256={receipt['binary_sha256'][:16]}...), "
        f"native_symbols={len(native_syms)} (proved={counts['native_proved']}, lowered={counts['native_lowered']}), "
        f"stock_linked={counts['stock_linked']}, 0 --allow-multiple-definition",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
