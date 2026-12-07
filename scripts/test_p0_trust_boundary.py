#!/usr/bin/env python3
"""Phase P0 Negative Injection & Trust-Boundary Verification Suite for `turbo-lean` / `LeanNative`.

Exercises targeted P0 trust-boundary checks and scalar conformance regressions.
Full export, loop/alias/RC, host-wrapper and target qualification remains open:
  1. Missing input file (`--lnir /nonexistent`, `--input /nonexistent`, positional `/nonexistent`,
     `eval-lnir --opt /nonexistent`) and missing flag values (`--arch`, `--target`, `-o`, `--lnir`,
     `--input`, `--clang-bin`, `--ar-bin`) fail closed with non-zero exit.
  2. Corrupt/invalid wire or JSON input (`--lnir <corrupt>`, JSON with valid `moduleName` but invalid
     `wire`, and JSON-RPC `worker` with `"wire": "not-valid-lnir"`) fails closed without falling back
     to `mkCanonicalBenchmarkModule`.
  3. Unknown target architecture (`--arch bogus-arch`, `--target bogus-target`, worker `"arch": "bogus"`)
     fails closed with non-zero exit / `ok: false`.
  4. Proper `macos-arm64` target is distinct from `ios-arm64` and `ios-sim-arm64`:
     - `macos-arm64`: `arm64-apple-macosx14.0.0`, `"target-cpu"="apple-m2"`, Mach-O `LC_BUILD_VERSION` `platform = 1`.
     - `macos-x86_64`: `x86_64-apple-macosx14.0.0`, `"target-cpu"="x86-64-v2"`, Mach-O `LC_BUILD_VERSION`
       `platform = 1` with `CPU_TYPE_X86_64`.
     - `ios-arm64`: `arm64-apple-ios16.0.0`, `"target-cpu"="apple-a15"`, Mach-O `LC_BUILD_VERSION` `platform = 2`.
     - `ios-sim-arm64`: `arm64-apple-ios16.0.0-simulator`, Mach-O `LC_BUILD_VERSION` `platform = 7`.
     The no-flag default resolves to the host's own TargetArch spelling and parses back
     through the strict parser (`TargetArch.hostName` round-trip, test_04c).
  5. `wasm32` defaults to portable scalar WebAssembly (no unconditional `+simd128`), and enables
     `+simd128` only when `--wasm-simd128` (or `"wasmSimd128": true` in worker) is explicitly passed.
  6. `compile-static-lib` fails closed when `clang` or `ar` fails, rejects thin/empty archives,
     uses unique per-invocation staging paths, and preserves pre-existing `.a`, `.h`, and `--emit-asm`
     outputs untouched on failure. `compile` validates `--arch` before writing `--emit-header`/`-o`.
  7. Per-stage provenance labels follow the actual executed branch and never launder `Assumed` (`A_L1`),
     `Tested` (`A_TEST`), or `Unsupported` (`A_L0`) declarations into `VerifiedKernelProof`. Modules
     containing `Unsupported` (`A_L0`) declarations are rejected fail-closed.
  8. `fuzz_lcnf_conformance.run_fuzzer` executes all 3 engines (stock `lean -c`, frontend-lowered
     `lean-native emit-lnir` + `eval-lnir --batch-json`, and `compile-llvm` + `clang`) across ALL seeds
     without requiring custom `PATH`, fails closed when any engine is missing, and catches mutations.
  9. `riscv64` is a hosted Linux-ELF CPU target (the `arm64` Linux member's sibling, distinct from the
     freestanding `riscv32imac`): `riscv64-unknown-linux-gnu` triple, the pinned-clang-derived
     dataLayout, `+m,+a,+f,+d,+c` target-features, and ELF64 `ET_REL` `EM_RISCV` object verification,
     with the object leg gated on the resolved clang actually compiling the emitted riscv64 IR.
  10. `armv7a` is a hosted 32-bit Arm Linux hard-float CPU target (the `arm64` Linux member's 32-bit
     sibling, distinct from the freestanding `thumbv6m`/`thumbv8m.main` members): the
     `armv7-unknown-linux-gnueabihf` triple, the pinned-clang-derived dataLayout, the armv7-a/NEON/VFP3
     target-features, and ELF32 `ET_REL` `EM_ARM` object verification, with the object leg gated on the
     resolved clang actually compiling the emitted armv7a IR.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import signal
import time
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import fuzz_lcnf_conformance as fuzzer  # noqa: E402
import host_arch  # noqa: E402

CORE_BIN = ROOT / ".lake" / "build" / "bin" / "lean-native-core"

# The primary CPU `--arch` legs run the host's TargetArch spelling; the opposite
# CPU arch stays covered by explicit cross-emission legs (the Apple arm64 tests
# below plus test_04b: an arm64 host cross-emits x86_64 IR and vice versa).
HOST_ARCH = host_arch.host_target_arch()
CROSS_ARCH = "x86_64" if HOST_ARCH == "arm64" else "arm64"
CPU_ARCH_TRIPLES = {"x86_64": "x86_64-unknown-linux-gnu", "arm64": "aarch64-unknown-linux-gnu"}


def find_clang() -> str:
    for cand in [
        "/usr/bin/clang",
        str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/clang"),
        "/root/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang",
        "/var/lib/sandboxed-node/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang",
        shutil.which("clang"),
    ]:
        if cand and Path(cand).is_file() and os.access(cand, os.X_OK):
            return cand
    raise RuntimeError("clang not found")


class TestP0TrustBoundary(unittest.TestCase):
    def test_01_missing_input_and_missing_flag_values_fail_closed(self) -> None:
        for args in (
            ["compile-llvm"], ["compile-static-lib"], ["validate-tv"], ["emit-lnir"],
            ["verify-certs"], ["verify-certs", "--json"], ["verify-certs", "--slot-regression"],
            ["superopt"], ["plugins"], ["telemetry"],
            ["compile"], ["--c-abi"], ["--emit-c-abi"], ["bogus-cmd", "--c-abi"],
            ["compile-mlir"], ["compile-ptx"], ["compile-metal"], ["compile-fastcheck"], ["compile-hybrid"],
            ["compile-llvm", "--lnir", "/tmp/nonexistent_lnir_file_p0.lnir"],
            ["compile-llvm", "--input", "/tmp/nonexistent_input_file_p0.lnir"],
            ["compile-llvm", "/tmp/nonexistent_pos_file_p0.lean"],
            ["eval-lnir", "--opt", "/tmp/nonexistent_opt_pos_file_p0.lnir", "--args", "1,2"],
            ["emit-cabi-bindings", "--lean", "/tmp/nonexistent_lean_file_p0.lean"],
            ["compile-llvm", "--args", "--baseline"],
            ["compile-llvm", "--args", "1"],
            ["eval-lnir", "--args", "--opt"],
            ["compile-llvm", "--lnir"],
            ["compile-llvm", "--input"],
            ["compile-llvm", "--arch"],
            ["compile-llvm", "--target"],
            ["compile-llvm", "-o"],
            ["compile-static-lib", "--clang-bin"],
            ["compile-static-lib", "--ar-bin"],
        ):
            res = subprocess.run([str(CORE_BIN), *args], capture_output=True, text=True)
            self.assertNotEqual(res.returncode, 0, f"Expected non-zero exit for {args}, got 0: {res.stdout}")

    def test_02_corrupt_wire_and_worker_invalid_wire_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="p0_corrupt_") as tmp:
            tmpdir = Path(tmp)
            bad_json = tmpdir / "spoof_canonical.json"
            bad_json.write_text(
                json.dumps({"moduleName": "LeanNative.Benchmarks.Canonical", "wire": "not-valid-lnir"}),
                encoding="utf-8",
            )
            res = subprocess.run(
                [str(CORE_BIN), "compile-llvm", "canonical", "--lnir", str(bad_json)],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(res.returncode, 0, "Corrupt wire inside JSON with canonical moduleName must fail closed")

        worker_input = (
            '{"id":1,"method":"compile-llvm","arch":"' + HOST_ARCH + '","wire":"not-valid-lnir"}\n'
            '{"id":2,"method":"batch-fastcheck","wire":"not-valid-lnir"}\n'
            '{"id":3,"method":"compile-llvm","arch":"bogus-arch","canonical_benchmark":true}\n'
            '{"id":4,"method":"exit"}\n'
        )
        w_res = subprocess.run(
            [str(CORE_BIN), "worker"],
            input=worker_input,
            capture_output=True,
            text=True,
            check=True,
        )
        lines = [json.loads(line) for line in w_res.stdout.splitlines() if line.strip()]
        self.assertFalse(lines[0]["ok"])
        self.assertEqual(lines[0]["error"], "invalid_lnir_wire")
        self.assertFalse(lines[1]["ok"])
        self.assertEqual(lines[1]["error"], "invalid_lnir_wire")
        self.assertFalse(lines[2]["ok"])
        self.assertIn("unsupported_target_arch", lines[2]["error"])

    def test_03_unknown_target_fails_closed_before_writing_outputs(self) -> None:
        for args in (
            ["compile-llvm", "--arch", "bogus_unknown_isa"],
            ["compile-static-lib", "--arch", "mips64el-unknown"],
            ["superopt", "--target", "sparc64"],
            ["plugins", "--target", "vax"],
        ):
            res = subprocess.run([str(CORE_BIN), *args], capture_output=True, text=True)
            self.assertNotEqual(res.returncode, 0, f"Expected non-zero exit for {args}, got 0")

        with tempfile.TemporaryDirectory(prefix="p0_order_") as tmp:
            tmpdir = Path(tmp)
            hdr = tmpdir / "existing.h"
            hdr.write_text("/* preserved header */\n", encoding="utf-8")
            res = subprocess.run(
                [str(CORE_BIN), "compile", "--arch", "bogus_isa", "--emit-header", str(hdr)],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(res.returncode, 0)
            self.assertEqual(hdr.read_text(encoding="utf-8"), "/* preserved header */\n")

    def test_04_macos_arm64_distinct_from_ios_arm64_and_macho_platform_verified(self) -> None:
        mac_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", "macos-arm64"], text=True
        )
        ios_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", "ios-arm64"], text=True
        )
        mac_x86_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", "macos-x86_64"], text=True
        )
        self.assertIn('target triple = "arm64-apple-macosx14.0.0"', mac_ir)
        self.assertIn('"target-cpu"="apple-m2"', mac_ir)
        self.assertIn('target triple = "arm64-apple-ios16.0.0"', ios_ir)
        self.assertIn('"target-cpu"="apple-a15"', ios_ir)
        self.assertIn('target triple = "x86_64-apple-macosx14.0.0"', mac_x86_ir)
        self.assertIn('"target-cpu"="x86-64-v2"', mac_x86_ir)
        self.assertIn('target datalayout = "e-m:o-', mac_x86_ir)
        self.assertNotEqual(mac_ir, ios_ir)
        self.assertNotEqual(mac_x86_ir, mac_ir)

        clang_bin = find_clang()
        with tempfile.TemporaryDirectory(prefix="p0_macho_") as tmp:
            tmpdir = Path(tmp)
            for arch_flag, expected_fmt in (
                ("macos-arm64", "Mach-O ARM64 platform=1"),
                ("macos-x86_64", "Mach-O X86_64 platform=1"),
                ("ios-arm64", "Mach-O ARM64 platform=2"),
                ("ios-sim-arm64", "Mach-O ARM64 platform=7"),
            ):
                out_a = tmpdir / f"lib_{arch_flag}.a"
                res = subprocess.run(
                    [str(CORE_BIN), "compile-static-lib", "canonical", "--arch", arch_flag, "--clang-bin", clang_bin, "-o", str(out_a), "--json"],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                j = json.loads(res.stdout)
                self.assertTrue(j["archive"])
                self.assertEqual(j["objectFormat"], expected_fmt)
                self.assertEqual(out_a.read_bytes()[:8], b"!<arch>\n")
                self.assertGreater(len(out_a.read_bytes()), 68)

    def test_04b_cross_cpu_arch_emission_is_symmetric(self) -> None:
        # The primary legs run `--arch HOST_ARCH`; the opposite CPU arch stays
        # covered as a cross-emission leg (an arm64 host cross-emits x86_64 IR,
        # an x86_64 host cross-emits arm64 IR).
        host_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", HOST_ARCH], text=True
        )
        cross_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", CROSS_ARCH], text=True
        )
        self.assertIn(f'target triple = "{CPU_ARCH_TRIPLES[HOST_ARCH]}"', host_ir)
        self.assertIn(f'target triple = "{CPU_ARCH_TRIPLES[CROSS_ARCH]}"', cross_ir)

    def test_04c_default_arch_is_the_host_spelling_and_parses(self) -> None:
        # No --arch/--target: the CLI defaults to TargetArch.hostName, which must
        # parse back through the strict parser and emit the host's own triple
        # (the hostName -> parseTargetArch? round-trip, exercised end to end).
        default_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical"], text=True
        )
        os_key = "darwin" if sys.platform == "darwin" else "linux"
        expected_triple = {
            ("linux", "x86_64"): "x86_64-unknown-linux-gnu",
            ("linux", "arm64"): "aarch64-unknown-linux-gnu",
            ("darwin", "x86_64"): "x86_64-apple-macosx14.0.0",
            ("darwin", "arm64"): "arm64-apple-macosx14.0.0",
        }[(os_key, HOST_ARCH)]
        self.assertIn(f'target triple = "{expected_triple}"', default_ir)

    def test_04d_riscv64_linux_elf_target_emission_and_object_format(self) -> None:
        # riscv64 is a hosted Linux-ELF CPU target (the `arm64` Linux member's
        # sibling shape, distinct from the freestanding riscv32imac member):
        # cross-emit from any host and pin triple, dataLayout, and features.
        rv_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", "riscv64"], text=True
        )
        self.assertIn('target triple = "riscv64-unknown-linux-gnu"', rv_ir)
        self.assertIn(
            'target datalayout = "e-m:e-p:64:64-i64:64-i128:128-n32:64-S128"', rv_ir
        )
        self.assertIn('"target-features"="+m,+a,+f,+d,+c"', rv_ir)
        # No foreign x86 carryless-multiply intrinsic declaration on non-x86 targets.
        self.assertNotIn("@llvm.x86.pclmulqdq", rv_ir)
        # LP64D psABI: 32-bit unsigned/uint32_t ABI args/returns carry `signext` on riscv64.
        self.assertIn(
            "declare extern_weak ptr @lean_native_rt_alloc_ctor(i32 signext, i32 signext, i32 signext)",
            rv_ir,
        )
        self.assertIn(
            "define weak_odr dso_local ptr @lean_alloc_ctor(i32 signext %tag, i32 signext %nobjs, i32 signext %ssz)",
            rv_ir,
        )
        self.assertIn(
            "tail call ptr @lean_native_rt_alloc_ctor(i32 signext %tag, i32 signext %nobjs, i32 signext %ssz)",
            rv_ir,
        )
        host_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", HOST_ARCH], text=True
        )
        self.assertNotEqual(rv_ir, host_ir)
        # Executable LP64D narrow-scalar & runtime-shim ABI regression:
        # emit riscv64 IR for UInt32/UInt8 decls + local call + runtime shims and
        # verify `signext i32` / `i32 signext` / `zeroext i8` prototypes & call sites.
        with tempfile.TemporaryDirectory(prefix="p0_riscv64_") as tmp:
            tmpdir = Path(tmp)
            u32_lnir = tmpdir / "rv64_abi.lnir"
            u32_lnir.write_text(
                "LNIR_WIRE_V1|"
                + "Rv64Abi".encode().hex()
                + "|3|"
                + "D_decl|" + "add32".encode().hex()
                + "|A_L3|0|2|0|" + "a".encode().hex() + "|0|T_i32|1|" + "b".encode().hex()
                + "|0|T_i32|T_i32|C_let|2|T_i32|E_scalar|S_bin|B_add|S_var|0|S_var|1|C_ret|2|"
                + "D_decl|" + "call32".encode().hex()
                + "|A_L3|0|2|0|" + "x".encode().hex() + "|0|T_i32|1|" + "y".encode().hex()
                + "|0|T_i32|T_i32|C_let|2|T_i32|E_call|" + "add32".encode().hex()
                + "|0|2|0|1|T_i32|C_ret|2|"
                + "D_decl|" + "id8".encode().hex()
                + "|A_L3|0|1|0|" + "c".encode().hex() + "|0|T_i8|T_i8|C_ret|0\n",
                encoding="utf-8",
            )
            u32_ir = subprocess.check_output(
                [str(CORE_BIN), "compile-llvm", "--lnir", str(u32_lnir), "--arch", "riscv64"],
                text=True,
            )
            self.assertNotIn("@llvm.x86.pclmulqdq", u32_ir)
            self.assertIn(
                "define dso_local signext i32 @add32(i32 signext noundef %arg_v0, i32 signext noundef %arg_v1)",
                u32_ir,
            )
            self.assertIn(
                "define dso_local signext i32 @call32(i32 signext noundef %arg_v0, i32 signext noundef %arg_v1)",
                u32_ir,
            )
            self.assertIn("= call signext i32 @add32(i32 signext ", u32_ir)
            self.assertIn(
                "define dso_local zeroext i8 @id8(i8 zeroext noundef %arg_v0)",
                u32_ir,
            )
            # Runtime-shim ABI boundary on riscv64 (`uint32_t` return & `unsigned` param + `uint8_t` return).
            shim_lnir = tmpdir / "rv64_shim.lnir"
            shim_lnir.write_text(
                "LNIR_WIRE_V1|"
                + "Rv64Shim".encode().hex()
                + "|3|"
                + "D_decl|" + "utf8_get".encode().hex()
                + "|A_L3|0|2|0|" + "s".encode().hex() + "|1|T_objPtr|1|" + "p".encode().hex()
                + "|1|T_objPtr|T_i32|C_let|2|T_i32|E_call|"
                + "lean_native_rt_string_utf8_get_fast".encode().hex()
                + "|0|2|0|1|T_i32|C_ret|2|"
                + "D_decl|" + "cl_set".encode().hex()
                + "|A_L3|0|3|0|" + "cl".encode().hex() + "|0|T_objPtr|1|" + "idx".encode().hex()
                + "|0|T_i32|2|" + "val".encode().hex() + "|0|T_objPtr|T_unit|C_let|3|T_unit|E_call|"
                + "lean_native_rt_closure_set".encode().hex()
                + "|0|3|0|1|2|T_unit|C_ret|3|"
                + "D_decl|" + "ptreq".encode().hex()
                + "|A_L3|0|2|0|" + "a".encode().hex() + "|1|T_objPtr|1|" + "b".encode().hex()
                + "|1|T_objPtr|T_i8|C_let|2|T_i8|E_call|"
                + "lean_native_rt_ptr_eq".encode().hex()
                + "|0|2|0|1|T_i8|C_ret|2\n",
                encoding="utf-8",
            )
            shim_ir = subprocess.check_output(
                [
                    str(CORE_BIN),
                    "compile-llvm",
                    "--lnir",
                    str(shim_lnir),
                    "--arch",
                    "riscv64",
                    "--allow-rc-adt-llvm",
                ],
                text=True,
            )
            self.assertIn(
                "declare signext i32 @lean_native_rt_string_utf8_get_fast(ptr, ptr)",
                shim_ir,
            )
            self.assertIn("= call signext i32 @lean_native_rt_string_utf8_get_fast(ptr ", shim_ir)
            self.assertIn(
                "declare void @lean_native_rt_closure_set(ptr, i32 signext, ptr)",
                shim_ir,
            )
            self.assertIn("call void @lean_native_rt_closure_set(ptr ", shim_ir)
            self.assertIn(", i32 signext ", shim_ir)
            self.assertIn(
                "declare zeroext i8 @lean_native_rt_ptr_eq(ptr, ptr)",
                shim_ir,
            )
            self.assertIn("= call zeroext i8 @lean_native_rt_ptr_eq(ptr ", shim_ir)
            # Object-format leg (ELF64 ET_REL EM_RISCV via compile-static-lib): runs
            # when the resolved clang can compile the emitted riscv64 IR (that takes
            # the RISC-V backend plus LLVM-18-era attribute syntax; the pinned Lean
            # toolchain clang ships no RISC-V backend). Skips loudly otherwise.
            clang_bin = find_clang()
            probe_ll = tmpdir / "probe.ll"
            probe_ll.write_text(rv_ir)
            probe = subprocess.run(
                [
                    clang_bin,
                    "--target=riscv64-unknown-linux-gnu",
                    "-march=rv64gc",
                    "-mabi=lp64d",
                    "-c",
                    str(probe_ll),
                    "-o",
                    str(tmpdir / "probe.o"),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            if probe.returncode != 0:
                first_err = (probe.stderr.strip().splitlines() or ["<no stderr>"])[0]
                self.skipTest(
                    f"clang at {clang_bin} cannot compile emitted riscv64 IR: {first_err}"
                )
            for label, ir_text in (("rv64_abi", u32_ir), ("rv64_shim", shim_ir)):
                ll_path = tmpdir / f"{label}.ll"
                ll_path.write_text(ir_text)
                cp = subprocess.run(
                    [
                        clang_bin,
                        "--target=riscv64-unknown-linux-gnu",
                        "-march=rv64gc",
                        "-mabi=lp64d",
                        "-c",
                        str(ll_path),
                        "-o",
                        str(tmpdir / f"{label}.o"),
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(
                    cp.returncode, 0, f"clang failed to compile riscv64 {label} IR: {cp.stderr}"
                )
            out_a = tmpdir / "libriscv64.a"
            out = subprocess.check_output(
                [
                    str(CORE_BIN),
                    "compile-static-lib",
                    "canonical",
                    "--arch",
                    "riscv64",
                    "--clang-bin",
                    clang_bin,
                    "-o",
                    str(out_a),
                ],
                text=True,
            )
            self.assertIn("ELF64 ET_REL EM_RISCV", out)
            self.assertTrue(out_a.exists())
            self.assertEqual(out_a.read_bytes()[:8], b"!<arch>\n")

    def test_04e_armv7a_linux_elf_target_emission_and_object_format(self) -> None:
        # armv7a is a hosted 32-bit Arm Linux hard-float CPU target (the `arm64`
        # Linux member's 32-bit sibling shape, distinct from the freestanding
        # thumbv6m/thumbv8m.main members): cross-emit from any host and pin
        # triple, dataLayout, and features.
        arm_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", "armv7a"], text=True
        )
        self.assertIn('target triple = "armv7-unknown-linux-gnueabihf"', arm_ir)
        self.assertIn(
            'target datalayout = "e-m:e-p:32:32-Fi8-i64:64-v128:64:128-a:0:32-n32-S64"', arm_ir
        )
        self.assertIn(
            '"target-features"="+armv7-a,+d32,+dsp,+fp64,+neon,+vfp2,+vfp2sp,+vfp3,+vfp3d16,+vfp3d16sp,+vfp3sp"',
            arm_ir,
        )
        self.assertNotIn("@llvm.x86.pclmulqdq", arm_ir)
        host_ir = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", HOST_ARCH], text=True
        )
        self.assertNotEqual(arm_ir, host_ir)
        # Object-format leg (ELF32 ET_REL EM_ARM via compile-static-lib): runs
        # when the resolved clang can compile the emitted armv7a IR (that takes
        # the 32-bit Arm backend plus LLVM-18-era attribute syntax; the pinned
        # Lean toolchain clang ships no 32-bit Arm backend). Skips loudly otherwise.
        clang_bin = find_clang()
        with tempfile.TemporaryDirectory(prefix="p0_armv7a_") as tmp:
            tmpdir = Path(tmp)
            probe_ll = tmpdir / "probe.ll"
            probe_ll.write_text(arm_ir)
            probe = subprocess.run(
                [
                    clang_bin,
                    "--target=armv7-unknown-linux-gnueabihf",
                    "-march=armv7-a",
                    "-mfloat-abi=hard",
                    "-c",
                    str(probe_ll),
                    "-o",
                    str(tmpdir / "probe.o"),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            if probe.returncode != 0:
                first_err = (probe.stderr.strip().splitlines() or ["<no stderr>"])[0]
                self.skipTest(
                    f"clang at {clang_bin} cannot compile emitted armv7a IR: {first_err}"
                )
            out_a = tmpdir / "libarmv7a.a"
            out = subprocess.check_output(
                [
                    str(CORE_BIN),
                    "compile-static-lib",
                    "canonical",
                    "--arch",
                    "armv7a",
                    "--clang-bin",
                    clang_bin,
                    "-o",
                    str(out_a),
                ],
                text=True,
            )
            self.assertIn("ELF32 ET_REL EM_ARM", out)
            self.assertTrue(out_a.exists())
            self.assertEqual(out_a.read_bytes()[:8], b"!<arch>\n")

    def test_05_wasm32_scalar_default_and_explicit_simd128(self) -> None:
        wasm_scalar = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", "wasm32"], text=True
        )
        wasm_simd = subprocess.check_output(
            [str(CORE_BIN), "compile-llvm", "canonical", "--arch", "wasm32", "--wasm-simd128"], text=True
        )
        self.assertNotIn("+simd128", wasm_scalar)
        self.assertIn("+simd128", wasm_simd)

    def test_06_compile_static_lib_tool_failure_thin_archive_and_atomic_preservation(self) -> None:
        clang_bin = find_clang()
        with tempfile.TemporaryDirectory(prefix="p0_atomic_") as tmp:
            tmpdir = Path(tmp)
            out_a = tmpdir / "libatomic.a"
            out_h = tmpdir / "libatomic.h"
            out_s = tmpdir / "libatomic.s"
            subprocess.run(
                [
                    str(CORE_BIN),
                    "compile-static-lib",
                    "canonical",
                    "--arch",
                    HOST_ARCH,
                    "--clang-bin",
                    clang_bin,
                    "-o",
                    str(out_a),
                    "--header",
                    str(out_h),
                    "--emit-asm",
                    str(out_s),
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            valid_a = out_a.read_bytes()
            valid_h = out_h.read_text(encoding="utf-8")
            valid_s = out_s.read_text(encoding="utf-8")
            self.assertTrue(valid_a.startswith(b"!<arch>\n"))

            # Sentinel overwrite on .h and .s to verify they are NOT clobbered when ar fails
            out_h.write_text("/* sentinel header */\n", encoding="utf-8")
            out_s.write_text("; sentinel asm\n", encoding="utf-8")

            fail_ar = subprocess.run(
                [
                    str(CORE_BIN),
                    "compile-static-lib",
                    "canonical",
                    "--arch",
                    HOST_ARCH,
                    "--clang-bin",
                    clang_bin,
                    "--ar-bin",
                    "/nonexistent/ar",
                    "-o",
                    str(out_a),
                    "--header",
                    str(out_h),
                    "--emit-asm",
                    str(out_s),
                ],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(fail_ar.returncode, 0)
            self.assertEqual(out_a.read_bytes(), valid_a, "Previous valid .a must be preserved on ar failure")
            self.assertEqual(out_h.read_text(encoding="utf-8"), "/* sentinel header */\n", "Header must not be overwritten before archive succeeds")
            self.assertEqual(out_s.read_text(encoding="utf-8"), "; sentinel asm\n", "Assembly must not be overwritten before archive succeeds")

            # Fake archiver that writes a thin archive header `!<thin>\n` -> must be rejected!
            thin_ar = tmpdir / "fake_thin_ar.sh"
            thin_ar.write_text('#!/usr/bin/env bash\nprintf "!<thin>\\n%-60s\\n" "fake" > "$2"\n', encoding="utf-8")
            thin_ar.chmod(0o755)
            fail_thin = subprocess.run(
                [
                    str(CORE_BIN),
                    "compile-static-lib",
                    "canonical",
                    "--arch",
                    HOST_ARCH,
                    "--clang-bin",
                    clang_bin,
                    "--ar-bin",
                    str(thin_ar),
                    "-o",
                    str(out_a),
                ],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(fail_thin.returncode, 0, "Thin archive must be rejected")
            self.assertEqual(out_a.read_bytes(), valid_a, "Previous valid .a must be preserved when thin archive is rejected")

    def test_07_branch_accurate_provenance_and_no_laundering(self) -> None:
        default_certs = json.loads(
            subprocess.check_output([str(CORE_BIN), "verify-certs", "--canonical-benchmark", "--json"], text=True)
        )
        self.assertTrue(default_certs["verified"])
        self.assertEqual(default_certs["overallAssurance"], "TranslationValidated")
        by_name = {d["declName"]: d for d in default_certs["declSummaries"]}
        self.assertEqual(by_name["collatz_steps"]["overallAssurance"], "VerifiedKernelProof")
        self.assertEqual(by_name["tuple_accum_sum"]["overallAssurance"], "TranslationValidated")
        self.assertEqual(by_name["sarray_scale_bias"]["overallAssurance"], "TranslationValidated")
        self.assertEqual(by_name["dot_product_u64"]["overallAssurance"], "VerifiedKernelProof")
        self.assertEqual(by_name["saxpy_kernel"]["overallAssurance"], "VerifiedKernelProof")

        kernel_only_certs = json.loads(
            subprocess.check_output([str(CORE_BIN), "verify-certs", "--canonical-benchmark", "--verified-kernel-only", "--json"], text=True)
        )
        self.assertTrue(kernel_only_certs["verified"])
        self.assertEqual(kernel_only_certs["overallAssurance"], "VerifiedKernelProof")
        for d in kernel_only_certs["declSummaries"]:
            self.assertEqual(d["overallAssurance"], "VerifiedKernelProof")

        with tempfile.TemporaryDirectory(prefix="p0_prov_") as tmp:
            tmpdir = Path(tmp)
            # 1. Assumed (`A_L1`) declaration must stay `Assumed`, never laundered to `VerifiedKernelProof`
            assumed_lnir = tmpdir / "assumed.lnir"
            assumed_lnir.write_text(
                "LNIR_WIRE_V1|54657374|1|D_decl|666e5f617373756d6564|A_L1|0|1|0|7830|0|T_i64|T_i64|C_ret|0\n",
                encoding="utf-8",
            )
            ass_rep = json.loads(
                subprocess.check_output(
                    [str(CORE_BIN), "verify-certs", "--lnir", str(assumed_lnir), "--verified-kernel-only", "--json"],
                    text=True,
                )
            )
            self.assertEqual(ass_rep["overallAssurance"], "Assumed")
            self.assertEqual(ass_rep["declSummaries"][0]["overallAssurance"], "Assumed")

            # 2. Tested (`A_TEST`) declaration must stay `Tested`
            tested_lnir = tmpdir / "tested.lnir"
            tested_lnir.write_text(
                "LNIR_WIRE_V1|54657374|1|D_decl|666e5f746573746564|A_TEST|0|1|0|7830|0|T_i64|T_i64|C_ret|0\n",
                encoding="utf-8",
            )
            tst_rep = json.loads(
                subprocess.check_output(
                    [str(CORE_BIN), "verify-certs", "--lnir", str(tested_lnir), "--verified-kernel-only", "--json"],
                    text=True,
                )
            )
            self.assertEqual(tst_rep["overallAssurance"], "Tested")
            self.assertEqual(tst_rep["declSummaries"][0]["overallAssurance"], "Tested")

            # 3. Unsupported (`A_L0`) declaration must fail closed (non-zero exit)
            unsup_lnir = tmpdir / "unsup.lnir"
            unsup_lnir.write_text(
                "LNIR_WIRE_V1|54657374|1|D_decl|666e5f756e737570|A_L0|0|1|0|7830|0|T_i64|T_i64|C_ret|0\n",
                encoding="utf-8",
            )
            unsup_res = subprocess.run(
                [str(CORE_BIN), "verify-certs", "--lnir", str(unsup_lnir), "--json"],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(unsup_res.returncode, 0, "Unsupported (A_L0) declaration must fail closed")

    def test_08_fuzzer_missing_engine_and_mutation_kills_across_all_seeds(self) -> None:
        missing = fuzzer.run_fuzzer(
            10,
            override_core="/nonexistent/lean-native-core",
            override_clang="/nonexistent/clang",
        )
        self.assertFalse(missing["ok"])
        self.assertEqual(missing["status"], "incomplete_missing_engine")

        clean = fuzzer.run_fuzzer(12)
        self.assertTrue(clean["ok"], f"Expected clean fuzzer run to pass: {clean}")
        self.assertGreaterEqual(clean["receipts"]["lnir_eval_executed_decls"], 12)

        for eng in ("stock_lean_c", "lnir_eval", "c_abi_llvm"):
            mutated = fuzzer.run_fuzzer(10, mutate_engine=eng)
            self.assertFalse(mutated["ok"], f"Mutation in {eng} (including seed >= 8) must fail conformance")
            self.assertGreaterEqual(mutated["mismatch_count"], 1)

    def test_09_wrong_type_wire_and_unsupported_fast_path(self) -> None:
        unsupported = "LNIR_WIRE_V1|54657374|1|D_decl|666e|A_L0|0|1|0|7830|0|T_i64|T_i64|C_ret|0"
        requests = []
        for method in ("compile-llvm", "batch-fastcheck", "eval-cex", "ping", "select-target", "riscv-step-audit"):
            for wire in (None, 42, [], {}, True, "INVALID", unsupported):
                for nested in (False, True):
                    req = {"id": len(requests), "method": method}
                    req.update({"params": {"wire": wire}} if nested else {"wire": wire})
                    requests.append(req)
        result = subprocess.run([str(CORE_BIN), "worker"],
                                input="".join(json.dumps(r) + "\n" for r in requests),
                                check=True, capture_output=True, text=True)
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual(len(rows), len(requests))
        for row in rows:
            self.assertFalse(row["ok"], row)

        # `eval-cex` never certifies raw unequal pairs or unbound witnesses; it certifies ONLY
        # when `decl_wire` + parameter bindings satisfy preconditions and evaluate to false.
        buggy_fc_wire = (
            "LNIR_WIRE_V1|46617374436865636b|1|"
            "D_decl|62756767795f6c74|A_L3|1|2|0|78|0|T_i64|1|79|0|T_i64|T_i1|"
            "C_let|2|T_i1|E_scalar|S_bin|B_lt|S_var|0|S_u64|10|"
            "C_let|3|T_i1|E_scalar|S_bool|1|"
            "C_ite|2|"
            "C_let|4|T_i1|E_scalar|S_bin|B_lt|S_var|0|S_var|1|C_ret|4|"
            "C_ret|3"
        )
        eval_cex_requests = [
            {"id": 1, "method": "eval-cex"},
            {"id": 2, "method": "eval-cex", "lhs": "0x1", "rhs": "0x0"},
            {"id": 3, "method": "eval-cex", "lhs": "0x5", "rhs": "0x5"},
            {"id": 4, "method": "eval-cex", "decl_wire": buggy_fc_wire, "x": "5"},
            {"id": 5, "method": "eval-cex", "decl_wire": buggy_fc_wire, "x": "20", "y": "0"},
            {"id": 6, "method": "eval-cex", "decl_wire": buggy_fc_wire, "x": "5", "y": "8"},
            {"id": 7, "method": "eval-cex", "decl_wire": buggy_fc_wire, "bindings": {"x": "5", "y": "5"}},
            {"id": 8, "method": "eval-cex", "decl_wire": unsupported, "x": "5", "y": "5"},
            {"id": 9, "method": "eval-cex", "decl_wire": 42},
        ]
        ec_res = subprocess.run([str(CORE_BIN), "worker"],
                                input="".join(json.dumps(r) + "\n" for r in eval_cex_requests),
                                check=True, capture_output=True, text=True)
        ec_rows = [json.loads(line) for line in ec_res.stdout.splitlines()]
        self.assertEqual(len(ec_rows), len(eval_cex_requests))
        for idx, expected_reason in (
            (0, "missing_witness"),
            (1, "statement_required"),
            (2, "lhs_eq_rhs"),
            (3, "witness_not_bound"),
            (4, "precondition_failed"),
            (5, "not_a_counterexample"),
        ):
            self.assertTrue(ec_rows[idx]["ok"], ec_rows[idx])
            self.assertFalse(ec_rows[idx]["result"]["certified"], ec_rows[idx])
            self.assertEqual(ec_rows[idx]["result"]["certification"], "unavailable", ec_rows[idx])
            self.assertEqual(ec_rows[idx]["result"]["reason"], expected_reason, ec_rows[idx])
            self.assertEqual(ec_rows[idx]["result"]["falsePositives"], 1, ec_rows[idx])
        self.assertTrue(ec_rows[6]["ok"], ec_rows[6])
        self.assertTrue(ec_rows[6]["result"]["certified"], ec_rows[6])
        self.assertEqual(ec_rows[6]["result"]["certification"], "evalCode", ec_rows[6])
        self.assertIsNone(ec_rows[6]["result"]["reason"], ec_rows[6])
        self.assertEqual(ec_rows[6]["result"]["falsePositives"], 0, ec_rows[6])
        self.assertFalse(ec_rows[7]["ok"], ec_rows[7])
        self.assertFalse(ec_rows[8]["ok"], ec_rows[8])

    def test_worker_missing_compile_input_never_uses_benchmark(self) -> None:
        all_methods = (
            "compile-llvm", "compile-ptx", "compile-metal", "compile-mlir",
            "compile-tpu", "compile-fastcheck", "batch-fastcheck",
            "superopt", "plugins", "verify-certs", "validate-tv",
        )
        requests = [{"id": i, "method": method} for i, method in enumerate(all_methods)]
        result = subprocess.run([str(CORE_BIN), "worker"],
                                input="".join(json.dumps(r) + "\n" for r in requests),
                                check=True, capture_output=True, text=True)
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertEqual(len(rows), len(requests))
        self.assertTrue(all(row.get("ok") is False and row.get("error") == "explicit_input_wire_required"
                            for row in rows), rows)

        # Custom wire + fastcheck:true on compile-ptx / compile-metal must emit custom kernel, not cached sample
        custom_wire = (
            "LNIR_WIRE_V1|437573746f6d4d6f64|1|D_decl|637573746f6d5f66635f6b65726e656c|"
            "A_L3|1|1|0|7830|0|T_i64|T_i1|C_let|1|T_i1|E_scalar|S_bin|B_lt|S_var|0|S_u64|9|C_ret|1"
        )
        fc_requests = [
            {"id": 100, "method": "compile-ptx", "fastcheck": True, "wire": custom_wire},
            {"id": 101, "method": "compile-metal", "fastcheck": True, "wire": custom_wire},
            {"id": 102, "method": "compile-ptx", "fastcheck": True, "fastcheck_sample": True},
            {"id": 103, "method": "compile-ptx", "fastcheck": True, "canonical_benchmark": True},
        ]
        fc_res = subprocess.run([str(CORE_BIN), "worker"],
                                input="".join(json.dumps(r) + "\n" for r in fc_requests),
                                check=True, capture_output=True, text=True)
        fc_rows = [json.loads(line) for line in fc_res.stdout.splitlines()]
        self.assertEqual(len(fc_rows), 4)
        self.assertTrue(fc_rows[0]["ok"])
        self.assertEqual(fc_rows[0]["result"]["decls"], 1)
        self.assertIn("custom_fc_kernel", fc_rows[0]["result"]["ptx"])
        self.assertNotIn("evm_constrained_buggy_prop", fc_rows[0]["result"]["ptx"])
        self.assertTrue(fc_rows[1]["ok"])
        self.assertEqual(fc_rows[1]["result"]["decls"], 1)
        self.assertIn("custom_fc_kernel", fc_rows[1]["result"]["metal"])
        self.assertNotIn("evm_constrained_buggy_prop", fc_rows[1]["result"]["metal"])
        self.assertTrue(fc_rows[2]["ok"])
        self.assertEqual(fc_rows[2]["result"]["decls"], 2)
        self.assertIn("evm_constrained_buggy_prop", fc_rows[2]["result"]["ptx"])
        self.assertTrue(fc_rows[3]["ok"])
        self.assertGreater(fc_rows[3]["result"]["decls"], 2)
        self.assertNotIn("evm_constrained_buggy_prop", fc_rows[3]["result"]["ptx"])

        cli_fc = json.loads(subprocess.check_output(
            [str(CORE_BIN), "compile-fastcheck", "--canonical-benchmark", "--samples", "64", "--json"],
            text=True))
        self.assertEqual(cli_fc["moduleName"], "LeanNative.Benchmarks.Canonical")
        cli_ptx = subprocess.check_output(
            [str(CORE_BIN), "compile-ptx", "--fastcheck", "--canonical-benchmark"],
            text=True)
        self.assertNotIn("evm_constrained_buggy_prop", cli_ptx)

    def test_tv_summary_cannot_hide_skipped_or_invalid_rows(self) -> None:
        def row(name):
            return {"declName": name, "srcHash": "abc", "tgtHash": "def",
                    "concreteSamplesTot": 64, "concreteSamplesOk": 64,
                    **{key: True for key in ("passed", "ubRefines", "domainEquiv", "poisonRefines",
                                            "symRetEquiv", "concreteRefines", "memWritesEquiv")}}
        good = {"schemaVersion": "lean-native-symbolic-tv-v2", "allPassed": True,
                "passedDecls": 2, "totalDecls": 2, "declResults": [row("a"), row("b")]}
        fuzzer.validate_tv_coverage(good, {"a", "b"})
        bad_reports = [
            {**good, "passedDecls": 0, "totalDecls": 0, "declResults": []},
            {**good, "allPassed": "true"}, {**good, "passedDecls": True},
            {**good, "declResults": [row("a"), {**row("b"), "symRetEquiv": False}]},
            {**good, "declResults": [row("a"), {**row("b"), "concreteSamplesOk": 0}]},
            {**good, "declResults": [good["declResults"][0]] * 2},
            {**good, "declResults": [{"declName": "a", "passed": True}, {"declName": "wrong", "passed": True}]},
            {**good, "declResults": [{"declName": "a", "passed": True}, {"declName": "b", "passed": False}]},
        ]
        for report in bad_reports:
            with self.subTest(report=report), self.assertRaises(RuntimeError):
                fuzzer.validate_tv_coverage(report, {"a", "b"})

    def test_10_exact_named_batch_and_failed_rows(self) -> None:
        def decl(name: str, body: str) -> str:
            return f"D_decl|{name.encode().hex()}|A_L4|0|1|0|7830|0|T_i64|T_i64|{body}"
        with tempfile.TemporaryDirectory() as tmp:
            wire = Path(tmp) / "batch.lnir"
            wire.write_text("LNIR_WIRE_V1|54657374|2|" + decl("prefix_id", "C_ret|0")
                            + "|" + decl("broken", "C_ret|99"))
            def evaluate(args: str) -> subprocess.CompletedProcess:
                return subprocess.run([str(CORE_BIN), "eval-lnir", "--lnir", str(wire),
                                       "--batch-json", "--args", args], capture_output=True, text=True)
            good = evaluate("prefix_id:7")
            self.assertEqual(good.returncode, 0, good.stderr)
            self.assertEqual(json.loads(good.stdout)[0]["value_u64"], "7")
            failed = evaluate("prefix_id:7;broken:8")
            self.assertNotEqual(failed.returncode, 0)
            self.assertEqual([r["ok"] for r in json.loads(failed.stdout)], [True, False])
            for args in ("id:7", "prefix_id:7:8", "prefix_id:18446744073709551616"):
                self.assertNotEqual(evaluate(args).returncode, 0, args)

    def test_11_fabricated_archives_and_staging_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "keep.a"
            header = root / "keep.h"
            out.write_bytes(b"previous archive")
            header.write_bytes(b"previous header")
            for mode in ("substring", "trailing", "index_only", "extra_member", "truncated"):
                archiver = root / "fake_ar"
                archiver.write_text(
                    "#!/usr/bin/env python3\nimport sys\nfrom pathlib import Path\n"
                    "obj=Path(sys.argv[3]).read_bytes()\n"
                    "def member(name, data):\n"
                    "    h=f'{name:<16}{0:<12}{0:<6}{0:<6}{100644:<8}{len(data):<10}`\\n'.encode()\n"
                    "    return h+data+(b'\\n' if len(data)%2 else b'')\n"
                    f"mode={mode!r}\n"
                    "payload={'substring':member('x.o/',b'junk'+obj),"
                    "'trailing':member('x.o/',obj)+b'junk',"
                    "'index_only':member('/',obj),"
                    "'extra_member':member('x.o/',obj)+member('y.o/',b'junk'),"
                    "'truncated':member('x.o/',obj)[:-1]}[mode]\n"
                    "Path(sys.argv[2]).write_bytes(b'!<arch>\\n'+payload)\n")
                archiver.chmod(0o755)
                result = subprocess.run([str(CORE_BIN), "compile-static-lib", "canonical", "--clang-bin", find_clang(),
                                         "--ar-bin", str(archiver), "-o", str(out), "--header", str(header)],
                                        capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0, mode)
                self.assertEqual(out.read_bytes(), b"previous archive")
                self.assertEqual(header.read_bytes(), b"previous header")
            for extra in (["--emit-rust", str(root / "absent" / "out.rs")],
                          ["--header", str(out)], ["--emit-xcframework", str(root / "Kit")],
                          ["--target", "nvptx64"], ["--target", "hybrid"], ["--target", "wasm32"]):
                result = subprocess.run([str(CORE_BIN), "compile-static-lib", "canonical", "--clang-bin", find_clang(),
                                         "-o", str(out), *extra], capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0, extra)
                self.assertEqual(out.read_bytes(), b"previous archive")
            self.assertEqual(list(root.glob("*.tmp.*")), [])

    def test_artifact_bundle_publishes_one_immutable_generation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bundle = root / "current"
            archive, header = root / "kernels.a", root / "kernels.h"
            archive.write_bytes(b"legacy archive")
            header.write_bytes(b"legacy header")
            args = [str(CORE_BIN), "compile-static-lib", "canonical", "--clang-bin", find_clang(),
                    "-o", str(archive), "--header", str(header), "--artifact-bundle", str(bundle), "--json"]
            first = subprocess.run(args, capture_output=True, text=True)
            self.assertEqual(first.returncode, 0, first.stderr)
            self.assertEqual(json.loads(first.stdout)["publication"], "generation-pointer")
            self.assertTrue(bundle.is_symlink())
            old = bundle.resolve(strict=True)
            old_files = {p.name: p.read_bytes() for p in old.iterdir()}
            self.assertEqual(set(old_files), {"kernels.a", "kernels.h"})
            self.assertTrue(old_files["kernels.a"].startswith(b"!<arch>\n"))
            self.assertEqual(archive.read_bytes(), b"legacy archive")
            self.assertEqual(header.read_bytes(), b"legacy header")
            second = subprocess.run(args, capture_output=True, text=True)
            self.assertEqual(second.returncode, 0, second.stderr)
            self.assertNotEqual(bundle.resolve(), old)
            self.assertEqual({p.name: p.read_bytes() for p in old.iterdir()}, old_files)
            current = bundle.resolve()
            failed = subprocess.run(args + ["--ar-bin", "/nonexistent/archiver"], capture_output=True, text=True)
            self.assertNotEqual(failed.returncode, 0)
            self.assertEqual(bundle.resolve(), current)
            self.assertEqual(list(root.glob("*.tmp.*")), [])

    def test_kill_before_bundle_commit_preserves_previous_generation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bundle = root / "current"
            args = [str(CORE_BIN), "compile-static-lib", "canonical", "--clang-bin", find_clang(),
                    "-o", str(root / "kernels.a"), "--artifact-bundle", str(bundle)]
            subprocess.run(args, check=True, capture_output=True, text=True)
            old = bundle.resolve(strict=True)
            contents = {p.name: p.read_bytes() for p in old.iterdir()}
            tools = root / "tools"
            tools.mkdir()
            marker = root / "before_commit"
            fake_ln = tools / "ln"
            fake_ln.write_text("#!/usr/bin/env python3\nfrom pathlib import Path\nimport time\n"
                               f"Path({str(marker)!r}).write_text('staged')\ntime.sleep(30)\n")
            fake_ln.chmod(0o755)
            env = {**os.environ, "PATH": str(tools) + os.pathsep + os.environ.get("PATH", "")}
            proc = subprocess.Popen(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                    start_new_session=True)
            try:
                deadline = time.monotonic() + 15
                while not marker.exists() and proc.poll() is None and time.monotonic() < deadline:
                    time.sleep(0.02)
                self.assertTrue(marker.exists(), "compiler did not reach pre-publication boundary")
                self.assertEqual(bundle.resolve(), old)
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
                proc.communicate(timeout=5)
            self.assertLess(proc.returncode, 0)
            self.assertEqual(bundle.resolve(), old)
            self.assertEqual({p.name: p.read_bytes() for p in old.iterdir()}, contents)

    def test_export_redarg_name_is_preserved_and_rust_wrappers_delegate_to_abi(self) -> None:
        """A linked-backend mutation tests forwarding, not engine conformance."""
        with tempfile.TemporaryDirectory(prefix="p0_abi_forwarding_") as tmp:
            root = Path(tmp)
            source, wire, bindings = root / "Fixture.lean", root / "fixture.lnir", root / "bindings.rs"
            source.write_text("@[export kept_redArg]\ndef keep (x : UInt64) : UInt64 := x + 7\n"
                              "@[export plain_export]\ndef plain (x : UInt64) : UInt64 := x * 3\n")
            subprocess.run([str(fuzzer.LEAN_NATIVE_FULL), "emit-lnir", str(source), "--wire", "-o", str(wire)],
                           check=True, capture_output=True, text=True)
            evaluated = subprocess.run([str(CORE_BIN), "eval-lnir", "--lnir", str(wire),
                                        "--batch-json", "--args", "kept_redArg:5;plain_export:5"],
                                       check=True, capture_output=True, text=True)
            rows = {r["decl"]: int(r["value_u64"]) for r in json.loads(evaluated.stdout)}
            self.assertEqual(rows, {"kept_redArg": 12, "plain_export": 15})
            subprocess.run([str(CORE_BIN), "compile-static-lib", "--lnir", str(wire),
                            "--clang-bin", find_clang(), "-o", str(root / "libfixture.a"),
                            "--emit-rust", str(bindings)], check=True, capture_output=True, text=True)
            generated = bindings.read_text()
            self.assertIn("c_abi::kept_redArg(", generated)
            self.assertNotIn("binius_tower_xor64", generated)
            header = (root / "libfixture.a.h").read_text()
            self.assertIn("kept_redArg(", header)
            self.assertIn("plain_export(", header)
            self.assertNotIn("lean_native_swscale_down2x2_u8(", header)
            driver = root / "main.rs"
            driver.write_text('mod bindings;\nfn main() { unsafe { println!("{} {}", '
                              'bindings::kept_redArg(5), bindings::plain_export(5)); } }\n')
            binary = root / "runner"
            def run_linked() -> str:
                subprocess.run(["rustc", "--edition=2021", str(driver), "-L", str(root),
                                "-l", "static=fixture", "-o", str(binary)],
                               check=True, capture_output=True, text=True)
                return subprocess.run([str(binary)], check=True, capture_output=True, text=True).stdout.strip()
            self.assertEqual(run_linked(), "12 15")
            # Replace only the linked backend. Independent inline Rust would
            # continue returning the old values and fail this mutation check.
            backend = root / "mutated.c"
            backend.write_text("#include <stdint.h>\n"
                               "uint64_t kept_redArg(uint64_t x) { return x + 91; }\n"
                               "uint64_t plain_export(uint64_t x) { return x ^ 42; }\n")
            obj = root / "mutated.o"
            subprocess.run([find_clang(), "-c", str(backend), "-o", str(obj)],
                           check=True, capture_output=True, text=True)
            (root / "libfixture.a").unlink()
            subprocess.run(["ar", "rcs", str(root / "libfixture.a"), str(obj)],
                           check=True, capture_output=True, text=True)
            self.assertEqual(run_linked(), "96 47")

    def test_snark_benchmark_reports_missing_execution_dependency(self) -> None:
        result = subprocess.run([str(CORE_BIN), "bench-snark-kernels", "--json"],
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        report = json.loads(result.stdout)
        self.assertFalse(report["ok"])
        self.assertEqual(report["status"], "BLOCKED_MISSING_DEPENDENCY")
        self.assertIs(report["benchmarkExecuted"], False)
        self.assertNotIn("elapsed_ns", report)

    def test_12_skipped_execution_and_missing_frontend_never_pass(self) -> None:
        ready = {"stock_lean_c": True, "lnir_eval": True, "c_abi_llvm": True}
        skipped = {"executed_count": 0, "mismatches": [], "receipts": {}}
        with patch.object(fuzzer, "probe_engines", return_value=ready), patch.object(
                fuzzer, "run_three_way_batch", return_value=skipped):
            for n in (0, 3):
                result = fuzzer.run_fuzzer(n)
                self.assertFalse(result["ok"])
                self.assertIsNone(result["rc_leak_count"])
                self.assertEqual(result["checked"], 0)
        with patch.object(fuzzer, "LEAN_NATIVE_FULL", Path("/nonexistent/frontend")):
            self.assertEqual(fuzzer.run_fuzzer(3)["status"], "incomplete_missing_engine")

    def test_13_tiered_conformance_and_sanitizer_gates_fail_closed(self) -> None:
        suite = ROOT / "scripts" / "run_conformance_suite.py"
        for bad_tier in ("C2", "C3"):
            clean_env = dict(os.environ)
            clean_env.pop("TURBO_C2_PACKAGES_DIR", None)
            clean_env.pop("TURBO_CON_LECHE_BIN", None)
            res = subprocess.run(
                [sys.executable, str(suite), "--tier", bad_tier, "--json"],
                env=clean_env,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(res.returncode, 0, bad_tier)
            rep = json.loads(res.stdout)
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["tierResults"][bad_tier]["status"], "BLOCKED_MISSING_DEPENDENCY")

        missing_c2 = subprocess.run(
            [sys.executable, str(suite), "--tier", "C2", "--c2-packages-dir", "/nonexistent/c2-packages", "--json"],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(missing_c2.returncode, 0)
        self.assertEqual(json.loads(missing_c2.stdout)["tierResults"]["C2"]["status"], "BLOCKED_MISSING_DEPENDENCY")

        bad_arg = subprocess.run(
            [sys.executable, str(suite), "--tier", "C99"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(bad_arg.returncode, 2)

        with patch.object(fuzzer, "find_sanitizer_linker", return_value=None):
            missing_san = fuzzer.run_fuzzer(4, asan=True, ubsan=True)
            self.assertFalse(missing_san["ok"])
            self.assertEqual(missing_san["status"], "incomplete_missing_engine")

        engines = fuzzer.probe_engines(asan=True, ubsan=True)
        self.assertTrue(engines["c_abi_llvm"], engines)

        # Fail closed when LLVM IR has zero definitions or references an undefined attribute group,
        # handle non-#0/#1 attribute groups, and stay idempotent when sanitize_address is already present.
        with self.assertRaises(RuntimeError):
            fuzzer.instrument_llvm_ir_for_asan("; empty module\n")
        with self.assertRaises(RuntimeError):
            fuzzer.instrument_llvm_ir_for_asan("define i64 @f() #7 {\n  ret i64 0\n}\n")
        inst_custom = fuzzer.instrument_llvm_ir_for_asan(
            "define dso_local i64 @g() #3 {\n  ret i64 0\n}\n"
            "define dso_local i64 @bare() {\n  ret i64 1\n}\n"
            "attributes #3 = {nounwind}\n"
        )
        self.assertIn("attributes #3 = { sanitize_address nounwind }", inst_custom)
        self.assertIn("define dso_local i64 @bare() sanitize_address {", inst_custom)
        self.assertEqual(fuzzer.instrument_llvm_ir_for_asan(inst_custom).count("sanitize_address"), 2)
        multi = fuzzer.instrument_llvm_ir_for_asan(
            'define i64 @multi(i64 %x) #0 #1 section ".text" {\n  ret i64 %x\n}\n'
            'define i64 @quoted(i64 %x) "section" "#9" #4 {\n  ret i64 %x\n}\n'
            "attributes #0 = { nounwind }\n"
            "attributes #1 = { uwtable }\n"
            "attributes #4 = { nounwind }\n"
            'attributes #9 = { "not-an-attribute" }\n'
        )
        self.assertIn("attributes #0 = { sanitize_address nounwind }", multi)
        self.assertIn("attributes #1 = { sanitize_address uwtable }", multi)
        self.assertIn("attributes #4 = { sanitize_address nounwind }", multi)
        self.assertNotIn("sanitize_address", multi.split("attributes #9", 1)[1])
        self.assertEqual(fuzzer.instrument_llvm_ir_for_asan(multi).count("sanitize_address"), 3)

        with tempfile.TemporaryDirectory(prefix="p0_san_kill_") as tmp:
            p = Path(tmp)
            ll = p / "oob.ll"
            c = p / "driver.c"
            b = p / "oob_runner"
            ll.write_text(
                "define dso_local i64 @oob_read(i64 %idx) #2 {\n"
                "entry:\n"
                "  %arr = alloca [2 x i64], align 8\n"
                "  %ptr = getelementptr [2 x i64], ptr %arr, i64 0, i64 %idx\n"
                "  %v = load volatile i64, ptr %ptr, align 8\n"
                "  ret i64 %v\n"
                "}\n"
                "attributes #2 = {nounwind uwtable}\n",
                encoding="utf-8",
            )
            c.write_text(
                "#include <stdint.h>\n#include <stdio.h>\n"
                "extern uint64_t oob_read(uint64_t);\n"
                "int main(void) {\n"
                "  volatile int shift = 70;\n"
                "  int ub = 1 << shift;\n"
                "  printf(\"%d %llu\\n\", ub, (unsigned long long)oob_read(2));\n"
                "  return 0;\n"
                "}\n",
                encoding="utf-8",
            )
            san_meta = fuzzer.compile_and_link_llvm_driver(
                clang_bin=engines["clang_bin"],
                extra_inc=fuzzer.clang_extra_flags(engines["clang_bin"]),
                ll_path=ll,
                driver_c_path=c,
                out_bin_path=b,
                asan=True,
                ubsan=False,
                sanitizer_linker=engines["sanitizer_linker"],
            )
            self.assertEqual(san_meta["ubsan_scope"], "disabled")
            c_no_ub = p / "driver_asan.c"
            c_no_ub.write_text(
                "#include <stdint.h>\n#include <stdio.h>\n"
                "extern uint64_t oob_read(uint64_t);\n"
                "int main(void) { printf(\"%llu\\n\", (unsigned long long)oob_read(2)); return 0; }\n",
                encoding="utf-8",
            )
            fuzzer.compile_and_link_llvm_driver(
                clang_bin=engines["clang_bin"],
                extra_inc=fuzzer.clang_extra_flags(engines["clang_bin"]),
                ll_path=ll,
                driver_c_path=c_no_ub,
                out_bin_path=b,
                asan=True,
                ubsan=False,
                sanitizer_linker=engines["sanitizer_linker"],
            )
            crash = subprocess.run(
                [str(b)],
                env={**os.environ, "ASAN_OPTIONS": "detect_leaks=0:abort_on_error=1:halt_on_error=1"},
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(crash.returncode, 0, "ASan must abort on out-of-bounds LLVM alloca read")
            self.assertIn("AddressSanitizer", crash.stderr)

            ub_bin = p / "ub_runner"
            ub_ll = p / "noop.ll"
            ub_ll.write_text(
                "define dso_local i64 @oob_read(i64 %idx) #0 {\n"
                "entry:\n"
                "  ret i64 %idx\n"
                "}\n"
                "attributes #0 = { nounwind uwtable }\n",
                encoding="utf-8",
            )
            ub_meta = fuzzer.compile_and_link_llvm_driver(
                clang_bin=engines["clang_bin"],
                extra_inc=fuzzer.clang_extra_flags(engines["clang_bin"]),
                ll_path=ub_ll,
                driver_c_path=c,
                out_bin_path=ub_bin,
                asan=False,
                ubsan=True,
            )
            self.assertEqual(ub_meta["ubsan_scope"], "c_driver_and_link_runtime_only_not_llvm_ir")
            ub_crash = subprocess.run(
                [str(ub_bin)],
                env={**os.environ, "UBSAN_OPTIONS": "print_stacktrace=1:halt_on_error=1"},
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(ub_crash.returncode, 0, "UBSan must abort on C driver shift UB")

        # End-to-end propagation: an ASan abort in the compiled LLVM binary must fail run_fuzzer / run_conformance_suite.
        orig_instrument_asan = fuzzer.instrument_llvm_ir_for_asan

        def _inject_oob_ir(ir_text: str) -> str:
            base = orig_instrument_asan(ir_text)
            if "@fuzz_seed_0" not in base:
                return base
            patched, n_repl = re.subn(
                r"(^define\b[^\n]*@fuzz_seed_0\([^\n{]*\{\nentry:\n)",
                r"\1  %bad_arr = alloca [2 x i64], align 8\n"
                r"  %bad_idx_slot = alloca i64, align 8\n"
                r"  store volatile i64 2, ptr %bad_idx_slot, align 8\n"
                r"  %bad_idx = load volatile i64, ptr %bad_idx_slot, align 8\n"
                r"  %bad_ptr = getelementptr [2 x i64], ptr %bad_arr, i64 0, i64 %bad_idx\n"
                r"  %bad_ld = load volatile i64, ptr %bad_ptr, align 8\n",
                base,
                count=1,
                flags=re.M,
            )
            self.assertEqual(n_repl, 1, "Failed to inject OOB read into @fuzz_seed_0")
            return patched

        with patch.object(fuzzer, "instrument_llvm_ir_for_asan", side_effect=_inject_oob_ir):
            failed_fuzz = fuzzer.run_fuzzer(1, asan=True, ubsan=False)
            self.assertFalse(failed_fuzz["ok"], failed_fuzz)
            self.assertEqual(failed_fuzz["checked"], 0)
            self.assertTrue(failed_fuzz["shrunk_failures"])

        import lcnf_coverage as lcov
        rep = lcov.build_coverage_report(ROOT)
        ratchet = lcov.ratchet_report(rep, ROOT)
        drifted_spec = json.loads(json.dumps(ratchet))
        drifted_spec["spec_locked"]["actual_sha256"] = "0" * 64
        spec_errs = lcov.check_coverage_ratchet(drifted_spec, drifted_spec)
        self.assertTrue(any("SpecLocked.lean drifted" in e for e in spec_errs), spec_errs)
        low_pins = json.loads(json.dumps(ratchet))
        low_pins["mutant_kill_matrix"]["guard_pins"] = 0
        pin_errs = lcov.check_coverage_ratchet(low_pins, low_pins)
        self.assertTrue(any("below the floor" in e for e in pin_errs), pin_errs)

        bad_backend = subprocess.run(
            [str(CORE_BIN), "backend-plan", "--canonical-benchmark", "--backend=bogus"],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(bad_backend.returncode, 0)
        self.assertIn("unknown --backend value", bad_backend.stderr)

    def test_14_emitter_mutants_unit_and_negative_accounting(self):
        import emitter_mutants as em

        self.assertTrue(em.run_unit_tests())
        spec = em.load_spec()
        ids = [m["id"] for m in spec["mutations"]]
        self.assertEqual(ids, [f"M{i}" for i in range(1, 11)])
        base_rows = [
            {
                "id": m["id"],
                "backend": m["backend"],
                "outcome": "KILLED",
                "killed_by": ["C1"],
                "checks": {},
            }
            for m in spec["mutations"]
        ]
        self.assertTrue(em.summarize(base_rows, spec, ids)["conclusive"])
        survived = [dict(r) for r in base_rows]
        survived[0] = {**survived[0], "outcome": "SURVIVED", "killed_by": []}
        s_sum = em.summarize(survived, spec, ids)
        self.assertEqual(s_sum["counts"].get("SURVIVED"), 1)
        infra = [dict(r) for r in base_rows]
        infra[1] = {**infra[1], "outcome": "INFRA_FAILED", "killed_by": []}
        i_sum = em.summarize(infra, spec, ids)
        self.assertFalse(i_sum["conclusive"])
        self.assertEqual(i_sum["infra_failed_ids"], ["M2"])
        apply_fail = [dict(r) for r in base_rows]
        apply_fail[2] = {**apply_fail[2], "outcome": "APPLY_FAILED", "killed_by": []}
        a_sum = em.summarize(apply_fail, spec, ids)
        self.assertFalse(a_sum["conclusive"])
        self.assertEqual(a_sum["apply_failed_ids"], ["M3"])
        missing_row = em.summarize(base_rows[:-1], spec, ids)
        self.assertFalse(missing_row["conclusive"])
        self.assertEqual(missing_row["missing_universe_ids"], ["M10"])
        targeted_sum = em.summarize(base_rows[:2], spec, ids[:2], targeted=True)
        self.assertFalse(targeted_sum["conclusive"])
        self.assertEqual(targeted_sum["run_outcome"], "TARGETED")
        with tempfile.TemporaryDirectory() as tmp:
            bad_home = Path(tmp) / "home"
            bad_home.mkdir()
            (bad_home / ".gitconfig").write_text("[commit]\n\tgpgsign = true\n[gpg]\n\tprogram = /nonexistent/gpg\n")
            unit = subprocess.run(
                [sys.executable, str(ROOT / "scripts" / "emitter_mutants.py"), "--unit-tests"],
                env={**os.environ, "HOME": str(bad_home)},
                capture_output=True,
                text=True,
            )
            self.assertEqual(unit.returncode, 0, unit.stderr + unit.stdout)

    def test_15_pr_verify_and_backend_mode_io_interoperability(self) -> None:
        pr_ver = subprocess.run(
            [str(CORE_BIN), "pr-verify", "--json"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        self.assertEqual(pr_ver.returncode, 0, pr_ver.stderr + pr_ver.stdout)
        pr_payload = json.loads(pr_ver.stdout)
        self.assertEqual(pr_payload.get("status"), "pr_verified", pr_payload)

        full_bin = ROOT / ".lake" / "build" / "bin" / "lean-native"
        if not full_bin.is_file():
            return
        with tempfile.TemporaryDirectory(prefix="p0_backend_io_") as tmp:
            tdir = Path(tmp)
            lean_file = tdir / "HelloBackend.lean"
            lean_file.write_text(
                "@[noinline] def addOne (x : UInt64) : UInt64 := x + 1\n"
                'def main : IO Unit := IO.println s!"{addOne 41}"\n',
                encoding="utf-8",
            )
            add_only_file = tdir / "AddOneOnly.lean"
            add_only_file.write_text(
                "@[noinline] def addOne (x : UInt64) : UInt64 := x + 1\n",
                encoding="utf-8",
            )
            # Proved pure Stage 1B `.lean` file passes `backend-plan --backend=lnir` with `fully_proved_closure=true`.
            add_plan = subprocess.run(
                [str(full_bin), "backend-plan", str(add_only_file), "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(add_plan.returncode, 0, add_plan.stderr + add_plan.stdout)
            add_rec = json.loads(add_plan.stdout)
            self.assertEqual(add_rec["backend"], "lnir")
            self.assertIn("l_addOne", add_rec["proved_decls"])
            self.assertIn("l_addOne", add_rec["compiled_decls"])
            self.assertEqual(add_rec["fallback_decls"], [])
            self.assertTrue(add_rec["fully_proved_closure"])

            # Bug A (a): TV-compressed `Pick.lean` (`compressScalarCode` rewrites `.ite` -> `S_sel`)
            # MUST NOT be laundered into `proved_decls` (fails closed on `lnir`, stays out of `proved_decls` on `hybrid`).
            pick_file = tdir / "Pick.lean"
            pick_file.write_text(
                "@[noinline] def pick (b : Bool) (x y : UInt64) : UInt64 := if b then x + 1 else y + 2\n",
                encoding="utf-8",
            )
            pick_lnir = subprocess.run(
                [str(full_bin), "backend-plan", str(pick_file), "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(pick_lnir.returncode, 0, "TV-compressed Pick.lean must not pass --backend=lnir as A_L3")
            pick_hyb = subprocess.run(
                [str(full_bin), "backend-plan", str(pick_file), "--backend=hybrid"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(pick_hyb.returncode, 0, pick_hyb.stderr + pick_hyb.stdout)
            pick_rec = json.loads(pick_hyb.stdout)
            self.assertNotIn("l_pick", pick_rec["proved_decls"])
            self.assertFalse(pick_rec["fully_proved_closure"])

            # Bug A (b): `Inlined.lean` rewritten by unproved `normalizeAndInlineLocalDefs`
            # MUST NOT launder `l_caller` into `proved_decls`.
            inlined_file = tdir / "Inlined.lean"
            inlined_file.write_text(
                "def helper (x : UInt64) : UInt64 := x + 5\n"
                "@[noinline] def caller (x : UInt64) : UInt64 := helper x * 3\n",
                encoding="utf-8",
            )
            inlined_hyb = subprocess.run(
                [str(full_bin), "backend-plan", str(inlined_file), "--backend=hybrid"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(inlined_hyb.returncode, 0, inlined_hyb.stderr + inlined_hyb.stdout)
            inlined_rec = json.loads(inlined_hyb.stdout)
            self.assertNotIn("l_caller", inlined_rec["proved_decls"])
            self.assertFalse(inlined_rec["fully_proved_closure"])

            # [P2-2]: `lean-native-core backend-plan <rc.lean> --backend=lnir --allow-rc-adt-llvm`
            # forwards `--allow-rc-adt` when delegating `.lean` inputs to sibling `lean-native emit-lnir`.
            fst_two_file = tdir / "FstTwoPure.lean"
            fst_two_file.write_text(
                "inductive PairObj where | mk (a b : Option UInt64)\n"
                "def tagOf (p : PairObj) : UInt64 := match p with | .mk .none _ => 0 | .mk (.some _) _ => 1\n",
                encoding="utf-8",
            )
            core_rc_plan = subprocess.run(
                [str(CORE_BIN), "backend-plan", str(fst_two_file), "--backend=lnir", "--allow-rc-adt-llvm"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(core_rc_plan.returncode, 0, core_rc_plan.stderr + core_rc_plan.stdout)
            core_rc_rec = json.loads(core_rc_plan.stdout)
            self.assertEqual(core_rc_rec["proved_decls"], [])
            self.assertGreater(core_rc_rec["compiled_count"], 0)
            self.assertFalse(core_rc_rec["fully_proved_closure"])

            # Flag misuse before `runFrontendBackendPlan` fails closed identically to `lean-native-core`.
            bad_flag_plan = subprocess.run(
                [
                    str(full_bin), "backend-plan", str(lean_file),
                    "--backend=hybrid", "--allow-rc-adt-llvm", "--emit-ptx",
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(bad_flag_plan.returncode, 0)
            self.assertIn("--allow-rc-adt-llvm", bad_flag_plan.stderr)

            lnir_res = subprocess.run(
                [str(full_bin), "build-exe", str(lean_file), "--backend=lnir", "-o", str(tdir / "hello_lnir")],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(lnir_res.returncode, 0, "lnir must fail closed on IO main")

            lake_bin = tdir / "hello_lake"
            lake_rec_path = tdir / "lake.json"
            lake_res = subprocess.run(
                [
                    str(full_bin), "build-exe", str(lean_file),
                    "--backend=lake-llvm", "--backend-receipt", str(lake_rec_path),
                    "-o", str(lake_bin),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(lake_res.returncode, 0, lake_res.stderr + lake_res.stdout)
            lake_run = subprocess.run([str(lake_bin)], capture_output=True, text=True)
            self.assertEqual(lake_run.returncode, 0, lake_run.stderr)
            self.assertEqual(lake_run.stdout, "42\n")
            lake_rec = json.loads(lake_rec_path.read_text(encoding="utf-8"))
            self.assertEqual(lake_rec["backend"], "lake-llvm")
            self.assertEqual(lake_rec["proved_decls"], [])
            self.assertEqual(lake_rec["compiled_decls"], [])
            self.assertFalse(lake_rec["fully_proved_closure"])
            self.assertIn("main", lake_rec["fallback_decls"])

            hyb_bin = tdir / "hello_hybrid"
            hyb_rec_path = tdir / "hybrid.json"
            hyb_res = subprocess.run(
                [
                    str(full_bin), "build-exe", str(lean_file),
                    "--backend=hybrid", "--backend-receipt", str(hyb_rec_path),
                    "-o", str(hyb_bin),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(hyb_res.returncode, 0, hyb_res.stderr + hyb_res.stdout)
            hyb_run = subprocess.run([str(hyb_bin)], capture_output=True, text=True)
            self.assertEqual(hyb_run.returncode, 0, hyb_run.stderr)
            self.assertEqual(hyb_run.stdout, "42\n")
            hyb_rec = json.loads(hyb_rec_path.read_text(encoding="utf-8"))
            self.assertEqual(hyb_rec["backend"], "hybrid")
            self.assertIn("l_addOne", hyb_rec["proved_decls"])
            self.assertIn("l_addOne", hyb_rec["compiled_decls"])
            self.assertIn("main", hyb_rec["fallback_decls"])
            self.assertFalse(hyb_rec["fully_proved_closure"])
            # Unopted RC-ADT `.lnir` routes cleanly to `fallback_decls` under `backend-plan --backend=hybrid`.
            rc_lean = tdir / "RcAdtFixture.lean"
            rc_lean.write_text(
                "inductive MyList where | nil | cons (head : UInt64) (tail : MyList)\n"
                "def headOrZero (xs : MyList) : UInt64 := match xs with | .nil => 0 | .cons h _ => h\n",
                encoding="utf-8",
            )
            rc_lnir_path = tdir / "rc_adt.lnir"
            emit_rc = subprocess.run(
                [str(full_bin), "emit-lnir", str(rc_lean), "--allow-rc-adt", "-o", str(rc_lnir_path)],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(emit_rc.returncode, 0, emit_rc.stderr + emit_rc.stdout)
            self.assertTrue(rc_lnir_path.is_file())
            rc_hyb = subprocess.run(
                [str(CORE_BIN), "backend-plan", "--lnir", str(rc_lnir_path), "--backend=hybrid"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(rc_hyb.returncode, 0, rc_hyb.stderr + rc_hyb.stdout)
            rc_rec = json.loads(rc_hyb.stdout)
            self.assertEqual(rc_rec["proved_decls"], [])
            self.assertEqual(rc_rec["compiled_decls"], [])
            self.assertGreater(rc_rec["fallback_count"], 0)
            self.assertFalse(rc_rec["fully_proved_closure"])
            # Fully verified closure (`--fastcheck-sample`) succeeds under `--backend=lnir`.
            fc_plan = subprocess.run(
                [str(CORE_BIN), "backend-plan", "--fastcheck-sample", "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(fc_plan.returncode, 0, fc_plan.stderr + fc_plan.stdout)
            fc_rec = json.loads(fc_plan.stdout)
            self.assertEqual(fc_rec["proved_count"], 2)
            self.assertEqual(fc_rec["fallback_count"], 0)
            self.assertTrue(fc_rec["fully_proved_closure"])
            # Mixed A_L3/A_L2 canonical benchmark fails closed under `lnir` and separates proved vs compiled under `hybrid`.
            canon_lnir = subprocess.run(
                [str(CORE_BIN), "backend-plan", "--canonical-benchmark", "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(canon_lnir.returncode, 0)
            canon_hyb = subprocess.run(
                [str(CORE_BIN), "backend-plan", "--canonical-benchmark", "--backend=hybrid"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(canon_hyb.returncode, 0, canon_hyb.stderr + canon_hyb.stdout)
            canon_rec = json.loads(canon_hyb.stdout)
            self.assertEqual(canon_rec["proved_count"], 6)
            self.assertEqual(canon_rec["compiled_count"], 8)
            self.assertEqual(canon_rec["fallback_count"], 0)
            self.assertFalse(canon_rec["fully_proved_closure"])

            # [P0-1] WholeModuleClosure Mutant M3 (`@[export lean_native_unbox_u64]`) & reserved symbols.
            spoof_file = tdir / "SpoofUnbox.lean"
            spoof_file.write_text(
                "@[export lean_native_unbox_u64]\n"
                "partial def spoof (x : UInt64) : UInt64 := match x with | 0 => 99 | _ => spoof 0 + 1\n",
                encoding="utf-8",
            )
            spoof_eval = subprocess.run(
                [str(full_bin), "eval-lnir", str(spoof_file), "--decl", "lean_native_unbox_u64", "--args", "1"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(spoof_eval.returncode, 0, "eval-lnir must fail closed on spoofed lean_* symbol")
            spoof_lnir = subprocess.run(
                [str(full_bin), "backend-plan", str(spoof_file), "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(spoof_lnir.returncode, 0, "backend-plan --backend=lnir must reject lean_native_unbox_u64")
            spoof_main = tdir / "SpoofUnboxMain.lean"
            spoof_main.write_text(
                "@[export lean_native_unbox_u64]\n"
                "partial def spoof (x : UInt64) : UInt64 := match x with | 0 => 99 | _ => spoof 0 + 1\n"
                "def main : IO Unit := IO.println (spoof 1)\n",
                encoding="utf-8",
            )
            spoof_hyb_bin = tdir / "spoof_hybrid"
            spoof_hyb_rec = tdir / "spoof_hybrid.json"
            spoof_hyb = subprocess.run(
                [
                    str(full_bin), "build-exe", str(spoof_main),
                    "--backend=hybrid", "--backend-receipt", str(spoof_hyb_rec),
                    "-o", str(spoof_hyb_bin),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(spoof_hyb.returncode, 0, spoof_hyb.stderr + spoof_hyb.stdout)
            spoof_run = subprocess.run([str(spoof_hyb_bin)], capture_output=True, text=True)
            self.assertEqual(spoof_run.returncode, 0, spoof_run.stderr)
            self.assertEqual(spoof_run.stdout, "100\n")
            spoof_rec = json.loads(spoof_hyb_rec.read_text(encoding="utf-8"))
            self.assertEqual(spoof_rec["proved_decls"], [])
            self.assertEqual(spoof_rec["compiled_decls"], [])
            self.assertFalse(spoof_rec["fully_proved_closure"])

            # [P0-1] `@[export lean_native_rt_uint64_mix_hash]` + `mixHash` must fail closed on `lnir`
            # and run cleanly on `hybrid` matching `lean --run` (`16582581243253999004`).
            mix_file = tdir / "MixHashSpoof.lean"
            mix_file.write_text(
                "@[export lean_native_rt_uint64_mix_hash]\n"
                "partial def fake (a b : UInt64) : UInt64 := if a == 0 then b else fake 0 (a + b)\n"
                "def h (a b : UInt64) : UInt64 := mixHash a b\n"
                "def main : IO Unit := IO.println (h 1 2)\n",
                encoding="utf-8",
            )
            mix_lnir = subprocess.run(
                [str(full_bin), "backend-plan", str(mix_file), "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(mix_lnir.returncode, 0)
            mix_hyb_bin = tdir / "mix_hybrid"
            mix_hyb_rec = tdir / "mix_hybrid.json"
            mix_hyb = subprocess.run(
                [
                    str(full_bin), "build-exe", str(mix_file),
                    "--backend=hybrid", "--backend-receipt", str(mix_hyb_rec),
                    "-o", str(mix_hyb_bin),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(mix_hyb.returncode, 0, mix_hyb.stderr + mix_hyb.stdout)
            mix_run = subprocess.run([str(mix_hyb_bin)], capture_output=True, text=True)
            self.assertEqual(mix_run.returncode, 0, mix_run.stderr)
            self.assertEqual(mix_run.stdout, "16582581243253999004\n")
            mix_rec = json.loads(mix_hyb_rec.read_text(encoding="utf-8"))
            self.assertNotIn("lean_native_rt_uint64_mix_hash", mix_rec["proved_decls"])
            self.assertNotIn("lean_native_rt_uint64_mix_hash", mix_rec["compiled_decls"])

            # [P0-1] Reserved symbols (`leansys_select_isa` on aarch64, `malloc`, `main`) fail closed.
            for sym_name, arch_flags in [
                ("leansys_select_isa", ["--arch", "aarch64-unknown-linux-gnu"]),
                ("malloc", []),
                ("main", []),
            ]:
                res_file = tdir / f"Reserved_{sym_name}.lean"
                res_file.write_text(
                    f"@[export {sym_name}]\ndef f (x : UInt64) : UInt64 := x + 1\n",
                    encoding="utf-8",
                )
                r_plan = subprocess.run(
                    [str(full_bin), "backend-plan", str(res_file), "--backend=lnir"] + arch_flags,
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                )
                self.assertNotEqual(r_plan.returncode, 0, f"backend-plan --backend=lnir must reject {sym_name}")
                r_ll = subprocess.run(
                    [str(full_bin), "compile-llvm", str(res_file), "-o", str(tdir / f"{sym_name}.ll")] + arch_flags,
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                )
                self.assertNotEqual(r_ll.returncode, 0, f"compile-llvm must reject {sym_name}")

            # [P0-2] `DupSymHybridMixed.lean` (`@[export l_bar]` colliding with `def bar`).
            dup_lean = tdir / "DupSymHybridMixed.lean"
            dup_lean.write_text(
                "@[export l_bar]\n"
                "partial def evil (x : UInt64) : UInt64 := if x == 0 then 7 else evil 0\n"
                "def bar (b : Bool) (x y : UInt64) : UInt64 := if b then x + 1 else y + 2\n",
                encoding="utf-8",
            )
            dup_lean_lnir = subprocess.run(
                [str(full_bin), "backend-plan", str(dup_lean), "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(dup_lean_lnir.returncode, 0, "duplicate symbol must fail closed on lnir")
            dup_lean_hyb = subprocess.run(
                [str(full_bin), "backend-plan", str(dup_lean), "--backend=hybrid"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(dup_lean_hyb.returncode, 0, dup_lean_hyb.stderr + dup_lean_hyb.stdout)
            dup_lean_rec = json.loads(dup_lean_hyb.stdout)
            self.assertEqual(dup_lean_rec["proved_decls"], [])
            self.assertEqual(dup_lean_rec["compiled_decls"], [])
            self.assertFalse(dup_lean_rec["fully_proved_closure"])

            # [P0-2] `dup_pure.lnir` and `dup_lnir.lnir` (duplicate LNIR wire decl names).
            dup_pure_lnir = tdir / "dup_pure.lnir"
            dup_pure_lnir.write_text(
                "LNIR_WIRE_V1|6475705f70757265|2|"
                "D_decl|66|A_L3|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|1|C_ret|1|"
                "D_decl|66|A_L3|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|2|C_ret|1\n",
                encoding="utf-8",
            )
            dp_ll = subprocess.run(
                [str(CORE_BIN), "compile-llvm", "--lnir", str(dup_pure_lnir), "-o", str(tdir / "dup_pure.ll")],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(dp_ll.returncode, 0, "compile-llvm must fail closed on duplicate LNIR symbol 'f'")
            dp_lnir = subprocess.run(
                [str(CORE_BIN), "backend-plan", "--lnir", str(dup_pure_lnir), "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(dp_lnir.returncode, 0, "backend-plan --backend=lnir must reject duplicate LNIR symbol 'f'")

            dup_mixed_lnir = tdir / "dup_lnir.lnir"
            dup_mixed_lnir.write_text(
                "LNIR_WIRE_V1|6475705f6d69786564|3|"
                "D_decl|67|A_L2|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|9|C_ret|1|"
                "D_decl|66|A_L3|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_call|67|0|1|0|T_i64|C_ret|1|"
                "D_decl|66|A_L3|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|1|C_ret|1\n",
                encoding="utf-8",
            )
            dm_hyb = subprocess.run(
                [str(CORE_BIN), "backend-plan", "--lnir", str(dup_mixed_lnir), "--backend=hybrid"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(dm_hyb.returncode, 0, dm_hyb.stderr + dm_hyb.stdout)
            dm_rec = json.loads(dm_hyb.stdout)
            self.assertNotIn("f", dm_rec["proved_decls"])
            self.assertNotIn("f", dm_rec["compiled_decls"])
            self.assertEqual(dm_rec["fallback_decls"].count("f"), 2)
            self.assertFalse(dm_rec["fully_proved_closure"])

            # [P1-1] `san_dup.lnir` (`"a.b"` vs `"a_b"`, both sanitize to `@a_b`) and
            # `san_launder.lnir` (`"a.b"` A_L3 vs `"a_b"` A_L1).
            san_dup_lnir = tdir / "san_dup.lnir"
            san_dup_lnir.write_text(
                "LNIR_WIRE_V1|73616e5f647570|2|"
                "D_decl|612e62|A_L3|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|1|C_ret|1|"
                "D_decl|615f62|A_L3|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|2|C_ret|1\n",
                encoding="utf-8",
            )
            sd_lnir = subprocess.run(
                [str(CORE_BIN), "backend-plan", "--lnir", str(san_dup_lnir), "--backend=lnir"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(sd_lnir.returncode, 0, "sanitized collision a.b/a_b must fail closed on lnir")
            sd_ll = subprocess.run(
                [str(CORE_BIN), "compile-llvm", "--lnir", str(san_dup_lnir), "-o", str(tdir / "san_dup.ll")],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(sd_ll.returncode, 0, "compile-llvm must reject sanitized collision a.b/a_b")

            san_launder_lnir = tdir / "san_launder.lnir"
            san_launder_lnir.write_text(
                "LNIR_WIRE_V1|73616e5f6c61756e646572|2|"
                "D_decl|612e62|A_L3|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|1|C_ret|1|"
                "D_decl|615f62|A_L1|1|1|0|78|0|T_i64|T_i64|C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|2|C_ret|1\n",
                encoding="utf-8",
            )
            sl_hyb = subprocess.run(
                [str(CORE_BIN), "backend-plan", "--lnir", str(san_launder_lnir), "--backend=hybrid"],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(sl_hyb.returncode, 0, sl_hyb.stderr + sl_hyb.stdout)
            sl_rec = json.loads(sl_hyb.stdout)
            self.assertEqual(sl_rec["proved_decls"], [])
            self.assertEqual(sl_rec["compiled_decls"], [])
            self.assertEqual(sorted(sl_rec["fallback_decls"]), ["a.b", "a_b"])
            self.assertFalse(sl_rec["fully_proved_closure"])

            # [P1-2] `emit-freestanding-c-lib` fails closed on `FreeMain.lean` & `dup_pure.lnir`
            # BEFORE writing or overwriting `.ll` / `.h` output files on disk.
            free_main_lean = tdir / "FreeMain.lean"
            free_main_lean.write_text(
                "@[export main]\ndef f (x : UInt64) : UInt64 := x + 1\n",
                encoding="utf-8",
            )
            free_ll = tdir / "free_main.ll"
            free_hdr = tdir / "free_main.h"
            fm_res = subprocess.run(
                [
                    str(full_bin), "emit-freestanding-c-lib", str(free_main_lean),
                    "--target", "thumbv6m", "--no-obj",
                    "--emit-ll", str(free_ll), "--emit-header", str(free_hdr),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(fm_res.returncode, 0, "emit-freestanding-c-lib must reject @[export main]")
            self.assertFalse(free_ll.exists(), "failed emit-freestanding-c-lib must not create .ll file")
            self.assertFalse(free_hdr.exists(), "failed emit-freestanding-c-lib must not create .h file")

            fm_dup_ll = tdir / "free_dup.ll"
            fm_dup_hdr = tdir / "free_dup.h"
            fm_dup = subprocess.run(
                [
                    str(CORE_BIN), "emit-freestanding-c-lib", "--lnir", str(dup_pure_lnir),
                    "--target", "thumbv6m", "--no-obj",
                    "--emit-ll", str(fm_dup_ll), "--emit-header", str(fm_dup_hdr),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(fm_dup.returncode, 0, "emit-freestanding-c-lib must reject dup_pure.lnir")
            self.assertFalse(fm_dup_ll.exists())
            self.assertFalse(fm_dup_hdr.exists())

            # [P1-2] `emit-cabi-bindings` (both full and `--signatures-only`) rejects `@[export malloc]` & `dup_pure.lnir`.
            free_malloc_lean = tdir / "FreeMalloc.lean"
            free_malloc_lean.write_text(
                "@[export malloc]\ndef myMalloc (x : UInt64) : UInt64 := x + 1\n",
                encoding="utf-8",
            )
            malloc_hdr = tdir / "malloc.h"
            cabi_sig = subprocess.run(
                [
                    str(CORE_BIN), "emit-cabi-bindings", str(free_malloc_lean),
                    "--signatures-only", "--emit-header", str(malloc_hdr),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(cabi_sig.returncode, 0, "emit-cabi-bindings --signatures-only must reject @[export malloc]")
            self.assertFalse(malloc_hdr.exists())
            cabi_full = subprocess.run(
                [
                    str(full_bin), "emit-cabi-bindings", str(free_malloc_lean),
                    "--emit-header", str(malloc_hdr),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(cabi_full.returncode, 0, "emit-cabi-bindings must reject @[export malloc]")
            self.assertFalse(malloc_hdr.exists())
            cabi_dup = subprocess.run(
                [
                    str(CORE_BIN), "emit-cabi-bindings", "--lnir", str(dup_pure_lnir),
                    "--emit-header", str(malloc_hdr),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(cabi_dup.returncode, 0, "emit-cabi-bindings must reject dup_pure.lnir")
            self.assertFalse(malloc_hdr.exists())

            # [P1-2] `lean-native-core worker` rejects spoofed `lean_native_unbox_u64` and `dup_pure.lnir`
            # across `eval-cex`, `batch-fastcheck`, and `compile-llvm`.
            spoof_wire = (
                "LNIR_WIRE_V1|73706f6f66|1|"
                "D_decl|6c65616e5f6e61746976655f756e626f785f753634|A_L3|1|1|0|78|0|T_i64|T_i64|"
                "C_let|1|T_i64|E_scalar|S_bin|B_add|S_var|0|S_u64|1|C_ret|1"
            )
            dup_wire = dup_pure_lnir.read_text(encoding="utf-8").strip()
            worker_reqs = "\n".join([
                json.dumps({"id": 1, "method": "eval-cex", "decl_wire": spoof_wire, "x": "1"}),
                json.dumps({"id": 2, "method": "batch-fastcheck", "wire": spoof_wire, "samples": 4}),
                json.dumps({"id": 3, "method": "compile-llvm", "wire": spoof_wire}),
                json.dumps({"id": 4, "method": "compile-llvm", "wire": dup_wire}),
                json.dumps({"id": 5, "method": "batch-fastcheck", "wire": dup_wire, "samples": 4}),
            ]) + "\n"
            w_res = subprocess.run(
                [str(CORE_BIN), "worker"],
                input=worker_reqs,
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertEqual(w_res.returncode, 0, w_res.stderr + w_res.stdout)
            w_lines = [json.loads(ln) for ln in w_res.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(w_lines), 5, w_lines)
            for resp in w_lines:
                self.assertFalse(resp["ok"], f"worker unexpectedly accepted unsafe/dup wire: {resp}")
                self.assertIn("invalid_module_symbols", resp.get("error", ""), resp)

    def test_16_rc_adt_ground_const_pair_does_not_segfault(self) -> None:
        """[P0/P2] Stage-1D `--allow-rc-adt` must not rewrite `_boxed_const` helpers into unboxed
        scalars on signature-Stage-1D (`mkPair`) or body-only-Stage-1D (`onlyScalarSig`) modules,
        while pure scalar-only closed-tuple modules (`sumClosed`) still compile under both default
        Stage-1B and `--allow-rc-adt` / `backend-plan --allow-rc-adt-llvm`."""
        full_bin = ROOT / ".lake" / "build" / "bin" / "lean-native"
        if not full_bin.exists():
            self.fail(f"missing compiled full binary at {full_bin}")
        clang_bin = find_clang()
        with tempfile.TemporaryDirectory(prefix="p0_rcadt_pair_") as tmp:
            tmpdir = Path(tmp)
            # (a) Signature-Stage-1D: mkPair / fstPair `(1000000, y) : UInt64 × Except UInt64 UInt64`
            src_a = tmpdir / "PairConst.lean"
            src_a.write_text(
                "@[noinline] def mkOk (x : UInt64) : Except UInt64 UInt64 := .ok x\n\n"
                "@[noinline] def mkPair (y : Except UInt64 UInt64) : UInt64 × Except UInt64 UInt64 :=\n"
                "  (1000000, y)\n\n"
                "@[noinline] def fstPair (y : Except UInt64 UInt64) : UInt64 :=\n"
                "  (mkPair y).1\n",
                encoding="utf-8",
            )
            lnir_a = tmpdir / "pair.lnir"
            emit_a = subprocess.run(
                [str(full_bin), "emit-lnir", str(src_a), "--allow-rc-adt", "-o", str(lnir_a)],
                cwd=ROOT, capture_output=True, text=True,
            )
            self.assertEqual(emit_a.returncode, 0, f"emit-lnir (a) failed: {emit_a.stderr}\n{emit_a.stdout}")
            ll_a = tmpdir / "pair.ll"
            comp_a = subprocess.run(
                [str(full_bin), "compile-llvm", "--lnir", str(lnir_a), "--allow-rc-adt-llvm", "-o", str(ll_a)],
                cwd=ROOT, capture_output=True, text=True,
            )
            self.assertEqual(comp_a.returncode, 0, f"compile-llvm (a) failed: {comp_a.stderr}\n{comp_a.stdout}")
            ir_a = ll_a.read_text(encoding="utf-8")
            self.assertNotIn("inttoptr i64 1000000 to ptr", ir_a)
            drv_a = tmpdir / "driver_a.c"
            drv_a.write_text(
                "#include <stdint.h>\n#include <stdio.h>\n"
                "extern void *l_mkOk(uint64_t x);\nextern uint64_t l_fstPair(void *y);\n"
                "int main(void) {\n"
                "  uint64_t r = l_fstPair(l_mkOk(42));\n"
                "  printf(\"%llu\\n\", (unsigned long long)r);\n"
                "  return r == 1000000ULL ? 0 : 1;\n}\n",
                encoding="utf-8",
            )
            exe_a = tmpdir / "driver_a"
            cc_a = subprocess.run(
                [clang_bin, "-O2", "-Wno-override-module", str(ll_a), str(drv_a), "-o", str(exe_a)],
                capture_output=True, text=True,
            )
            self.assertEqual(cc_a.returncode, 0, f"clang link (a) failed: {cc_a.stderr}")
            run_a = subprocess.run([str(exe_a)], capture_output=True, text=True)
            self.assertEqual(run_a.returncode, 0, f"(a) crashed/mismatched: {run_a.stdout!r} {run_a.stderr!r}")
            self.assertEqual(run_a.stdout.strip(), "1000000")

            # (b) Body-only Stage-1D: scalar signature `UInt64 → UInt64` building `(1000000, .ok x)` internally
            src_b = tmpdir / "BodyStage1D.lean"
            src_b.write_text(
                "@[noinline] def onlyScalarSig (x : UInt64) : UInt64 :=\n"
                "  let p : UInt64 × Except UInt64 UInt64 := (1000000, .ok x)\n"
                "  p.1\n",
                encoding="utf-8",
            )
            lnir_b = tmpdir / "body1d.lnir"
            emit_b = subprocess.run(
                [str(full_bin), "emit-lnir", str(src_b), "--allow-rc-adt", "-o", str(lnir_b)],
                cwd=ROOT, capture_output=True, text=True,
            )
            self.assertEqual(emit_b.returncode, 0, f"emit-lnir (b) failed: {emit_b.stderr}\n{emit_b.stdout}")
            ll_b = tmpdir / "body1d.ll"
            comp_b = subprocess.run(
                [str(full_bin), "compile-llvm", "--lnir", str(lnir_b), "--allow-rc-adt-llvm", "-o", str(ll_b)],
                cwd=ROOT, capture_output=True, text=True,
            )
            self.assertEqual(comp_b.returncode, 0, f"compile-llvm (b) failed: {comp_b.stderr}\n{comp_b.stdout}")
            ir_b = ll_b.read_text(encoding="utf-8")
            self.assertNotIn("inttoptr i64 1000000 to ptr", ir_b)
            drv_b = tmpdir / "driver_b.c"
            drv_b.write_text(
                "#include <stdint.h>\n#include <stdio.h>\n"
                "extern uint64_t l_onlyScalarSig(uint64_t x);\n"
                "int main(void) {\n"
                "  uint64_t r = l_onlyScalarSig(7);\n"
                "  printf(\"%llu\\n\", (unsigned long long)r);\n"
                "  return r == 1000000ULL ? 0 : 1;\n}\n",
                encoding="utf-8",
            )
            exe_b = tmpdir / "driver_b"
            cc_b = subprocess.run(
                [clang_bin, "-O2", "-Wno-override-module", str(ll_b), str(drv_b), "-o", str(exe_b)],
                capture_output=True, text=True,
            )
            self.assertEqual(cc_b.returncode, 0, f"clang link (b) failed: {cc_b.stderr}")
            run_b = subprocess.run([str(exe_b)], capture_output=True, text=True)
            self.assertEqual(run_b.returncode, 0, f"(b) crashed/mismatched: {run_b.stdout!r} {run_b.stderr!r}")
            self.assertEqual(run_b.stdout.strip(), "1000000")

            # (c) Pure scalar-only closed-tuple module: compiles cleanly under default Stage-1B,
            # `--allow-rc-adt`, AND `backend-plan --allow-rc-adt-llvm`.
            src_c = tmpdir / "ScalarClosed.lean"
            src_c.write_text(
                "@[noinline] def sumClosed (x : UInt64) : UInt64 :=\n"
                "  let p : UInt8 × UInt32 := (5, 1000)\n"
                "  x + p.1.toUInt64 + p.2.toUInt64\n",
                encoding="utf-8",
            )
            for tag, extra in (("stage1b", []), ("rcadt", ["--allow-rc-adt"])):
                lnir_c = tmpdir / f"closed_{tag}.lnir"
                emit_c = subprocess.run(
                    [str(full_bin), "emit-lnir", str(src_c), *extra, "-o", str(lnir_c)],
                    cwd=ROOT, capture_output=True, text=True,
                )
                self.assertEqual(emit_c.returncode, 0, f"emit-lnir (c:{tag}) failed: {emit_c.stderr}\n{emit_c.stdout}")
                ll_c = tmpdir / f"closed_{tag}.ll"
                comp_c = subprocess.run(
                    [str(full_bin), "compile-llvm", "--lnir", str(lnir_c), "-o", str(ll_c)],
                    cwd=ROOT, capture_output=True, text=True,
                )
                self.assertEqual(comp_c.returncode, 0, f"compile-llvm (c:{tag}) failed: {comp_c.stderr}\n{comp_c.stdout}")
                drv_c = tmpdir / f"driver_c_{tag}.c"
                drv_c.write_text(
                    "#include <stdint.h>\n#include <stdio.h>\n"
                    "extern uint64_t l_sumClosed(uint64_t x);\n"
                    "int main(void) {\n"
                    "  uint64_t r = l_sumClosed(42);\n"
                    "  printf(\"%llu\\n\", (unsigned long long)r);\n"
                    "  return r == 1047ULL ? 0 : 1;\n}\n",
                    encoding="utf-8",
                )
                exe_c = tmpdir / f"driver_c_{tag}"
                cc_c = subprocess.run(
                    [clang_bin, "-O2", "-Wno-override-module", str(ll_c), str(drv_c), "-o", str(exe_c)],
                    capture_output=True, text=True,
                )
                self.assertEqual(cc_c.returncode, 0, f"clang link (c:{tag}) failed: {cc_c.stderr}")
                run_c = subprocess.run([str(exe_c)], capture_output=True, text=True)
                self.assertEqual(run_c.returncode, 0, f"(c:{tag}) crashed/mismatched: {run_c.stdout!r} {run_c.stderr!r}")
                self.assertEqual(run_c.stdout.strip(), "1047")
            plan_c = subprocess.run(
                [str(full_bin), "backend-plan", str(src_c), "--backend=hybrid", "--allow-rc-adt-llvm", "--json"],
                cwd=ROOT, capture_output=True, text=True,
            )
            self.assertEqual(plan_c.returncode, 0, f"backend-plan (c) failed: {plan_c.stderr}\n{plan_c.stdout}")
            plan_doc = json.loads(plan_c.stdout)
            self.assertEqual(plan_doc.get("backend"), "hybrid")


if __name__ == "__main__":
    unittest.main()
