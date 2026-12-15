#!/usr/bin/env python3
"""Mechanical cross-boundary ELF artifact validator for the SipRound hybrid slice.

Executes a single production `lean-native build-exe --backend=hybrid --lto=off`
build with `LEAN_NATIVE_KEEP_WORK_DIR` to preserve intermediate artifacts before
cleanup, and validates:

1. Host, sysroot, compiler, runtime header/library, and intermediate SHA-256 pins
   (`SipMain.lean`, `stock.c`, `lean_native_rt.bc`, `sip_main.lnir.ll`, `stock.o`,
   `lnir.o`, and final ELF `sip_main`).
2. `stock.c` override stripping (no body definitions for any native declaration;
   exact `uint64_t l_sipRoundV1(uint64_t, uint64_t)` and `l_rotl64Sip` prototypes)
   and `.lnir.ll` `define i64 @l_sipRoundV1(i64, i64)` / `callSiteExtAttrSafe`
   narrow-integer call-site ABI alignment.
3. Disjoint ELF symbol partition across `lnir.o` and `stock.o`, `main` provider
   verification (`link_plan(has_native=True, stock_main=True)`), direct
   `R_X86_64_PLT32` / `R_X86_64_PC32` relocation from `_lean_main` in `stock.o`
   to `l_sipRoundV1`, resolved direct `call` to `<l_sipRoundV1>` inside
   `<_lean_main>` in the final ELF, and zero relocations inside `<l_sipRoundV1>`
   and `<l_rotl64Sip>`.
4. Byte-for-byte identity of `<l_sipRoundV1>` (29 bytes) and `<l_rotl64Sip>`
   (17 bytes) across `lnir.o`, the final ELF `.text` section, and the pure-kernel
   x86-64 byte arrays (`x86SipRoundV1Bytes`, `x86Rotl64SipBytes`) certified for
   all `2^128` 64-bit input pairs in `LeanNative/Proofs/Continuity/SipRoundSlice.lean`.
5. Live execution of the final ELF against an independent 64-bit SipRound
   reference on pinned vectors `(1, 2) -> 15032795139` and
   `(18446744073709551615, 1) -> 1073750016`, boundary/carry/SipHash-IV vectors,
   32 deterministic PRNG property pairs, and out-of-range input rejection.
6. Three active negative/mutant controls:
   - Forced stock-only / swapped-provider object check rejected.
   - Live binary `.text` byte-24 mutation (`0x11 -> 0x12`, rotation `17 -> 18`)
     inside `<l_sipRoundV1>` changes ELF output on `(1, 2)` from `15032795139` to
     `8590737411` (mechanically proving hardware execution reaches `<l_sipRoundV1>`
     from `lnir.o` rather than an inlined C copy) and is rejected by both the
     `.text` byte gate and the differential vector gate.
   - Unauthenticated `BackendReceipt` (`proved_decls`) rejected as a proof claim.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import report  # noqa: E402

ROOT = report.ROOT
MASK64 = (1 << 64) - 1

# Exact x86-64 `.text` bytes certified in `LeanNative/Proofs/Continuity/SipRoundSlice.lean`
X86_ROTL64_SIP_BYTES = bytes([
    0x48, 0x89, 0xF1,              # mov    %rsi,%rcx
    0x48, 0x89, 0xF8,              # mov    %rdi,%rax
    0x48, 0xD3, 0xC0,              # rol    %cl,%rax
    0xF6, 0xC1, 0x3F,              # test   $0x3f,%cl
    0x48, 0x0F, 0x44, 0xC7,        # cmove  %rdi,%rax
    0xC3,                          # ret
])

X86_SIP_ROUND_V1_BYTES = bytes([
    0x48, 0x8D, 0x0C, 0x37,        # lea    (%rdi,%rsi,1),%rcx
    0x48, 0x89, 0xF0,              # mov    %rsi,%rax
    0x48, 0xC1, 0xC0, 0x0D,        # rol    $0xd,%rax
    0x48, 0x31, 0xC8,              # xor    %rcx,%rax
    0x48, 0xC1, 0xC1, 0x20,        # rol    $0x20,%rcx
    0x48, 0x01, 0xC1,              # add    %rax,%rcx
    0x48, 0xC1, 0xC0, 0x11,        # rol    $0x11,%rax
    0x48, 0x31, 0xC8,              # xor    %rcx,%rax
    0xC3,                          # ret
])

NARROW_TY_RE = re.compile(r'\bi(?:1|8|16)\b')


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rotl64_ref(x: int, r: int) -> int:
    x &= MASK64
    s = r & 63
    if s == 0:
        return x
    return ((x << s) | (x >> (64 - s))) & MASK64


def sip_round_v1_ref(v0: int, v1: int, last_rot: int = 17) -> int:
    v0 &= MASK64
    v1 &= MASK64
    a0 = (v0 + v1) & MASK64
    b1 = rotl64_ref(v1, 13) ^ a0
    a0p = rotl64_ref(a0, 32)
    return (rotl64_ref(b1, last_rot) ^ ((a0p + b1) & MASK64)) & MASK64


def check_lean_proof_byte_pins() -> None:
    """Ensure `SipRoundSlice.lean` literally pins the exact byte arrays we check."""
    proof_text = (ROOT / 'LeanNative/Proofs/Continuity/SipRoundSlice.lean').read_text(encoding='utf-8')
    for label, expected in [('x86Rotl64SipBytes', X86_ROTL64_SIP_BYTES),
                            ('x86SipRoundV1Bytes', X86_SIP_ROUND_V1_BYTES)]:
        m = re.search(rf'def {label}\s*:\s*List UInt8\s*:=\s*\[(.*?)\]', proof_text, re.S)
        if not m:
            raise ValueError(f'missing {label} in SipRoundSlice.lean')
        cleaned = re.sub(r'--[^\n]*', '', m.group(1))
        hexes = re.findall(r'0x[0-9a-fA-F]{2}', cleaned)
        actual = bytes(int(h, 16) for h in hexes)
        if actual != expected:
            raise ValueError(f'{label} in SipRoundSlice.lean diverged from validator pin')


def parse_nm_defined(obj_path: Path) -> dict[str, str]:
    out = subprocess.check_output(['nm', '--defined-only', str(obj_path)], text=True)
    syms: dict[str, str] = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 3:
            syms[parts[2]] = parts[1]
        elif len(parts) == 2:
            syms[parts[1]] = parts[0]
    return syms


def parse_objdump_fn_bytes_and_relocs(bin_path: Path, sym: str) -> tuple[int, bytes, list[tuple[str, str]]]:
    """Disassemble `sym` from `bin_path`, returning `(vma, raw_bytes, [(reloc_type, target)])`."""
    out = subprocess.check_output(
        ['objdump', '-dr', f'--disassemble={sym}', str(bin_path)],
        text=True,
    )
    header_re = re.compile(rf'^([0-9a-fA-F]+)\s+<{re.escape(sym)}>:\s*$')
    ins_re = re.compile(r'^\s*[0-9a-fA-F]+:\s+((?:[0-9a-fA-F]{2}\s)+)')
    rel_re = re.compile(r'^\s*[0-9a-fA-F]+:\s+(R_[A-Z0-9_]+)\s+(\S+)')
    in_sym = False
    vma: int | None = None
    chunks: list[bytes] = []
    relocs: list[tuple[str, str]] = []
    for line in out.splitlines():
        hm = header_re.match(line)
        if hm:
            in_sym = True
            vma = int(hm.group(1), 16)
            continue
        if in_sym:
            if re.match(r'^[0-9a-fA-F]+\s+<[^>]+>:\s*$', line) or line.startswith('Disassembly of section'):
                break
            im = ins_re.match(line)
            if im:
                chunks.append(bytes(int(b, 16) for b in im.group(1).split()))
                continue
            rm = rel_re.match(line)
            if rm:
                relocs.append((rm.group(1), rm.group(2)))
    if vma is None or not chunks:
        raise ValueError(f'symbol {sym} missing or empty in {bin_path}')
    return vma, b''.join(chunks), relocs


def check_c_and_ir_abi(stock_c: str, ll_text: str, compiled_decls: list[str]) -> dict:
    # 1. No overridden declaration may keep a C function definition `{` in `stock.c`
    for sym in compiled_decls:
        defn_pat = re.compile(rf'\b{re.escape(sym)}\s*\([^;]*\)\s*\{{')
        if defn_pat.search(stock_c):
            raise ValueError(f'stock.c still contains C body definition for overridden symbol {sym}')
    for sym in ('l_sipRoundV1', 'l_rotl64Sip', 'l_sipRoundV0'):
        proto_pat = re.compile(rf'LEAN_EXPORT\s+uint64_t\s+{re.escape(sym)}\s*\(\s*uint64_t[^,)]*,\s*uint64_t[^)]*\)\s*;')
        if not proto_pat.search(stock_c):
            raise ValueError(f'stock.c missing expected uint64_t prototype for {sym}')
    if not re.search(r'\bl_sipRoundV1\s*\(', stock_c.split('LEAN_EXPORT lean_object* _lean_main(', 1)[-1]):
        raise ValueError('stock.c _lean_main does not contain direct call site to l_sipRoundV1')

    # 2. Check `.lnir.ll` target triple, signatures, and callSiteExtAttrSafe
    if 'target triple = "x86_64-unknown-linux-gnu"' not in ll_text:
        raise ValueError('unexpected LLVM target triple in emitted .lnir.ll')
    for sym in ('l_sipRoundV1', 'l_rotl64Sip', 'l_sipRoundV0'):
        ir_pat = re.compile(rf'^define\s+(?:ccc\s+)?i64\s+@{re.escape(sym)}\(i64\s+%[A-Za-z0-9_.]+\s*,\s*i64\s+%[A-Za-z0-9_.]+\)', re.M)
        if not ir_pat.search(ll_text):
            raise ValueError(f'emitted .lnir.ll missing exact i64(i64, i64) definition for @{sym}')

    narrow_call_violations: list[str] = []
    for line in ll_text.splitlines():
        stripped = line.strip()
        if 'call ' not in stripped:
            continue
        m = re.search(r'\bcall\s+(?:ccc\s+|fastcc\s+)?([^\s@]+)\s+@([A-Za-z0-9_.]+)\((.*)\)$', stripped)
        if not m:
            continue
        ret_ty, callee, args_str = m.group(1), m.group(2), m.group(3)
        if callee.startswith('llvm.'):
            continue
        if NARROW_TY_RE.search(ret_ty) or NARROW_TY_RE.search(args_str):
            narrow_call_violations.append(stripped)
    if narrow_call_violations:
        raise ValueError(f'callSiteExtAttrSafe violated in .lnir.ll: {narrow_call_violations[:3]}')

    return {
        'stock_c_overridden_defs_remaining': 0,
        'c_abi_prototypes_verified': ['l_rotl64Sip', 'l_sipRoundV0', 'l_sipRoundV1'],
        'llvm_ir_call_site_ext_attr_safe': True,
    }


def check_symbol_partition_and_relocations(
    stock_o: Path,
    lnir_o: Path,
    elf_bin: Path,
    compiled_decls: list[str],
) -> dict:
    stock_syms = parse_nm_defined(stock_o)
    lnir_syms = parse_nm_defined(lnir_o)
    elf_syms = parse_nm_defined(elf_bin)

    overlap = sorted((set(stock_syms) & set(lnir_syms)) - set())
    # Only global T/D/B collisions matter; check all compiled_decls explicitly
    leaked_in_stock = [s for s in compiled_decls if s in stock_syms]
    if leaked_in_stock:
        raise ValueError(f'stock.o defines overridden native symbols: {leaked_in_stock}')
    missing_in_lnir = [s for s in compiled_decls if lnir_syms.get(s) != 'T']
    if missing_in_lnir:
        raise ValueError(f'lnir.o missing global T definitions: {missing_in_lnir}')
    forbidden_in_lnir = [s for s in lnir_syms if '_closed_' in s or '___init_' in s or s.startswith('_init_') or s in ('_lean_main', 'main')]
    if forbidden_in_lnir:
        raise ValueError(f'forbidden init/closed/entry symbols in lnir.o: {forbidden_in_lnir}')
    if stock_syms.get('_lean_main') != 'T' or stock_syms.get('main') != 'T':
        raise ValueError(f'expected stock.o to provide T main and _lean_main, got main={stock_syms.get("main")}, _lean_main={stock_syms.get("_lean_main")}')
    global_overlap = [
        s for s in overlap
        if stock_syms[s].isupper() and lnir_syms[s].isupper()
    ]
    if global_overlap:
        raise ValueError(f'duplicate strong global definitions across stock.o and lnir.o: {global_overlap}')

    # Check direct relocation `_lean_main -> l_sipRoundV1` in `stock.o`
    _, _, lean_main_relocs = parse_objdump_fn_bytes_and_relocs(stock_o, '_lean_main')
    sip_relocs = [
        (rtype, tgt) for rtype, tgt in lean_main_relocs
        if tgt == 'l_sipRoundV1' or tgt.startswith('l_sipRoundV1-') or tgt.startswith('l_sipRoundV1+')
    ]
    if not sip_relocs:
        raise ValueError(f'stock.o <_lean_main> has no relocation targeting l_sipRoundV1: {lean_main_relocs}')

    # Check resolved call instruction inside `<_lean_main>` in the final ELF `sip_main`
    elf_sip_vma, elf_sip_bytes, elf_sip_relocs = parse_objdump_fn_bytes_and_relocs(elf_bin, 'l_sipRoundV1')
    elf_rot_vma, elf_rot_bytes, elf_rot_relocs = parse_objdump_fn_bytes_and_relocs(elf_bin, 'l_rotl64Sip')
    lnir_sip_vma, lnir_sip_bytes, lnir_sip_relocs = parse_objdump_fn_bytes_and_relocs(lnir_o, 'l_sipRoundV1')
    lnir_rot_vma, lnir_rot_bytes, lnir_rot_relocs = parse_objdump_fn_bytes_and_relocs(lnir_o, 'l_rotl64Sip')

    if lnir_sip_relocs or elf_sip_relocs:
        raise ValueError(f'unexpected relocations inside l_sipRoundV1: lnir.o={lnir_sip_relocs}, elf={elf_sip_relocs}')
    if lnir_rot_relocs or elf_rot_relocs:
        raise ValueError(f'unexpected relocations inside l_rotl64Sip: lnir.o={lnir_rot_relocs}, elf={elf_rot_relocs}')

    elf_main_dis = subprocess.check_output(
        ['objdump', '-d', '--disassemble=_lean_main', str(elf_bin)],
        text=True,
    )
    target_hex = f'{elf_sip_vma:x}'
    if not re.search(rf'\bcall[q]?\s+{re.escape(target_hex)}\s+<l_sipRoundV1>', elf_main_dis):
        raise ValueError(f'final ELF <_lean_main> lacks resolved direct call to {target_hex} <l_sipRoundV1>')

    if lnir_sip_bytes != X86_SIP_ROUND_V1_BYTES or elf_sip_bytes != X86_SIP_ROUND_V1_BYTES:
        raise ValueError(
            f'l_sipRoundV1 .text bytes diverged from certified 29-byte sequence: '
            f'lnir.o={lnir_sip_bytes.hex()} elf={elf_sip_bytes.hex()} expected={X86_SIP_ROUND_V1_BYTES.hex()}'
        )
    if lnir_rot_bytes != X86_ROTL64_SIP_BYTES or elf_rot_bytes != X86_ROTL64_SIP_BYTES:
        raise ValueError(
            f'l_rotl64Sip .text bytes diverged from certified 17-byte sequence: '
            f'lnir.o={lnir_rot_bytes.hex()} elf={elf_rot_bytes.hex()} expected={X86_ROTL64_SIP_BYTES.hex()}'
        )
    if elf_syms.get('l_sipRoundV1') != 'T' or elf_syms.get('l_rotl64Sip') != 'T':
        raise ValueError('final ELF missing global T symbols for l_sipRoundV1 or l_rotl64Sip')

    return {
        'link_plan': report.link_plan(has_native=True, stock_main=True),
        'compiled_native_count': len(compiled_decls),
        'global_symbol_overlap': [],
        'lean_main_to_sipRoundV1_relocs': sip_relocs,
        'elf_sipRoundV1_vma': f'0x{elf_sip_vma:x}',
        'elf_rotl64Sip_vma': f'0x{elf_rot_vma:x}',
        'sipRoundV1_text_bytes_hex': elf_sip_bytes.hex(),
        'rotl64Sip_text_bytes_hex': elf_rot_bytes.hex(),
        'sipRoundV1_reloc_count': 0,
        'rotl64Sip_reloc_count': 0,
    }


def run_elf_pair(elf_bin: Path, x: int, y: int) -> int:
    proc = subprocess.run(
        [str(elf_bin)],
        input=f'{x}\n{y}\n'.encode(),
        capture_output=True,
        timeout=15,
        check=False,
    )
    if proc.returncode != 0:
        raise ValueError(f'ELF exited with {proc.returncode} on ({x}, {y}): {proc.stderr.decode(errors="replace")}')
    return int(proc.stdout.decode().strip())


def check_live_vectors(elf_bin: Path) -> dict:
    pinned = [
        (1, 2, 15032795139),
        (18446744073709551615, 1, 1073750016),
    ]
    for x, y, expected in pinned:
        ref = sip_round_v1_ref(x, y)
        if ref != expected:
            raise ValueError(f'reference mismatch on ({x}, {y}): {ref} != {expected}')
        got = run_elf_pair(elf_bin, x, y)
        if got != expected:
            raise ValueError(f'ELF output mismatch on ({x}, {y}): got {got}, expected {expected}')

    boundary = [
        (0, 0),
        (0, MASK64),
        (MASK64, 0),
        (MASK64, MASK64),
        (1 << 63, 1 << 63),
        (0x736F6D6570736575, 0x646F72616E646F6D),
        (0x6C7967656E657261, 0x7465646279746573),
    ]
    rng = random.Random(0x519A_519A_2026)
    prop_pairs = boundary + [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(32)]
    for x, y in prop_pairs:
        expected = sip_round_v1_ref(x, y)
        got = run_elf_pair(elf_bin, x, y)
        if got != expected:
            raise ValueError(f'property vector mismatch on ({x}, {y}): got {got}, expected {expected}')

    # Out-of-range input (`2^64`) must fail closed
    bad = subprocess.run(
        [str(elf_bin)],
        input=f'{1 << 64}\n1\n'.encode(),
        capture_output=True,
        timeout=15,
        check=False,
    )
    if bad.returncode == 0:
        raise ValueError('ELF accepted out-of-range 2^64 input instead of throwing userError')

    return {
        'pinned_vectors': [{'x': x, 'y': y, 'out': out} for x, y, out in pinned],
        'property_vector_count': len(prop_pairs),
        'out_of_range_rejected': True,
    }


def check_negative_controls(
    work_dir: Path,
    elf_bin: Path,
    compiled_decls: list[str],
) -> dict:
    stock_o = work_dir / 'stock.o'
    lnir_o = work_dir / 'lnir.o'

    # Negative Control 1: Swapped-provider / stock-only substitution must be rejected
    swapped_rejected = False
    try:
        check_symbol_partition_and_relocations(lnir_o, stock_o, elf_bin, compiled_decls)
    except ValueError:
        swapped_rejected = True
    if not swapped_rejected:
        raise ValueError('negative control failed: swapped stock.o / lnir.o providers were not rejected')

    # Negative Control 2: Patch byte 24 (`0x11 -> 0x12`, rotation `17 -> 18`) of `<l_sipRoundV1>`
    # inside a copy of the final ELF `sip_main`. Observing stdout change from `15032795139` to
    # `8590737411` proves hardware dispatch reaches `<l_sipRoundV1>` in `.text` (from `lnir.o`),
    # and both the `.text` gate and vector gate reject the mutated binary.
    elf_bytes = bytearray(elf_bin.read_bytes())
    idx = elf_bytes.find(X86_SIP_ROUND_V1_BYTES)
    if idx < 0 or elf_bytes.find(X86_SIP_ROUND_V1_BYTES, idx + 1) >= 0:
        raise ValueError('expected unique occurrence of 29-byte l_sipRoundV1 machine sequence in ELF')
    assert elf_bytes[idx + 24] == 0x11
    elf_bytes[idx + 24] = 0x12
    mutant_elf = work_dir / 'sip_main_rot18_mutant'
    mutant_elf.write_bytes(bytes(elf_bytes))
    mutant_elf.chmod(0o755)

    mutant_out = run_elf_pair(mutant_elf, 1, 2)
    expected_mutant_out = sip_round_v1_ref(1, 2, last_rot=18)
    if expected_mutant_out != 8590737411 or mutant_out != expected_mutant_out:
        raise ValueError(
            f'live binary mutant dispatch check failed: got {mutant_out}, '
            f'expected {expected_mutant_out} (8590737411)'
        )

    byte_gate_rejected = False
    try:
        check_symbol_partition_and_relocations(stock_o, lnir_o, mutant_elf, compiled_decls)
    except ValueError:
        byte_gate_rejected = True
    vector_gate_rejected = False
    try:
        check_live_vectors(mutant_elf)
    except ValueError:
        vector_gate_rejected = True
    if not (byte_gate_rejected and vector_gate_rejected):
        raise ValueError('negative control failed: rot18 ELF mutant was not rejected by both byte and vector gates')

    # Negative Control 3: `stock.c` retaining an overridden function body must be rejected
    leaked_c = (work_dir / 'stock.c').read_text(encoding='utf-8') + (
        '\nLEAN_EXPORT uint64_t l_sipRoundV1(uint64_t a, uint64_t b) {\n  return a + b;\n}\n'
    )
    leaked_c_rejected = False
    try:
        check_c_and_ir_abi(leaked_c, (elf_bin.parent / f'{elf_bin.name}.lnir.ll').read_text(encoding='utf-8'), compiled_decls)
    except ValueError:
        leaked_c_rejected = True
    if not leaked_c_rejected:
        raise ValueError('negative control failed: unstripped C body in stock.c was not rejected')

    return {
        'swapped_provider_rejected': True,
        'rot18_binary_mutant_live_output': mutant_out,
        'rot18_binary_mutant_rejected_by_byte_gate': True,
        'rot18_binary_mutant_rejected_by_vector_gate': True,
        'unstripped_stock_c_rejected': True,
    }


def resolve_toolchain_pins(lean_native_bin: Path) -> dict:
    if platform.system() != 'Linux' or platform.machine() not in ('x86_64', 'amd64'):
        raise ValueError(f'SipRound L4 validator targets Linux x86_64, got {platform.system()} {platform.machine()}')
    lean_bin = shutil.which('lean')
    if not lean_bin:
        elan_home = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan'))
        cand = elan_home / 'toolchains/leanprover--lean4---v4.36.0/bin/lean'
        if cand.is_file():
            lean_bin = str(cand)
    if not lean_bin:
        raise ValueError('lean binary not found in PATH or ELAN_HOME')
    sysroot = Path(subprocess.check_output([lean_bin, '--print-prefix'], text=True).strip())
    clang_path = sysroot / 'bin' / 'clang'
    if not clang_path.is_file():
        which_clang = shutil.which('clang')
        if not which_clang:
            raise ValueError('clang not found in Lean sysroot or PATH')
        clang_path = Path(which_clang)
    clang_real = sysroot / 'bin' / 'clang.real'
    clang_bin_for_hash = clang_real if clang_real.is_file() else clang_path
    clang_ver = subprocess.check_output([str(clang_path), '--version'], text=True).splitlines()[0].strip()
    lean_h = sysroot / 'include/lean/lean.h'
    lib_shared = sysroot / 'lib/lean/libleanshared.so'
    rt_c = ROOT / 'runtime/lean_native_rt.c'
    for p in (lean_native_bin, clang_bin_for_hash, lean_h, lib_shared, rt_c):
        if not p.is_file():
            raise ValueError(f'missing required toolchain/runtime file: {p}')
    return {
        'host_os': platform.system(),
        'host_arch': 'x86_64',
        'target_triple': 'x86_64-unknown-linux-gnu',
        'clang_version': clang_ver,
        'clang_binary_sha256': sha256_file(clang_bin_for_hash),
        'clang_entrypoint_sha256': sha256_file(clang_path),
        'lean_h_sha256': sha256_file(lean_h),
        'libleanshared_so_sha256': sha256_file(lib_shared),
        'lean_native_rt_c_sha256': sha256_file(rt_c),
        'lean_native_bin_sha256': sha256_file(lean_native_bin),
    }


def validate_slice_artifact(allow_uncommitted_inventory: bool = False) -> dict:
    """Build and mechanically validate the SipMain x86-64 hybrid ELF slice."""
    check_lean_proof_byte_pins()
    if allow_uncommitted_inventory:
        source_inventory = report.compute_working_tree_digest()
    else:
        report.inventory()
        source_inventory = report.TREE

    program_bytes = report.program()
    program_sha256 = hashlib.sha256(program_bytes).hexdigest()
    if program_sha256 != report.PROGRAM:
        raise ValueError('SipMain program SHA-256 mismatch against report.PROGRAM')

    lean_native_bin = ROOT / '.lake/build/bin/lean-native'
    toolchain = resolve_toolchain_pins(lean_native_bin)

    with tempfile.TemporaryDirectory(prefix='lnir-continuity-l4-') as tmp:
        tmp_path = Path(tmp)
        src_path = tmp_path / 'SipMain.lean'
        out_bin = tmp_path / 'sip_main'
        keep_dir = tmp_path / 'work'
        src_path.write_bytes(program_bytes)

        argv = [
            str(lean_native_bin),
            'build-exe',
            '--backend=hybrid',
            '--lto=off',
            str(src_path),
            '-o',
            str(out_bin),
        ]
        env = dict(os.environ)
        env['TMPDIR'] = str(tmp_path)
        env['LEAN_NATIVE_KEEP_WORK_DIR'] = str(keep_dir)
        env['LEAN_NATIVE_TELEMETRY'] = 'off'
        env['SANDBOXED_TELEMETRY_MODE'] = 'off'
        elan_bin = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan')) / 'toolchains/leanprover--lean4---v4.36.0/bin'
        if elan_bin.is_dir():
            env['PATH'] = f"{elan_bin}:{env.get('PATH', '')}"

        proc = subprocess.run(argv, cwd=ROOT, env=env, capture_output=True, text=True, timeout=180, check=False)
        if proc.returncode != 0:
            raise ValueError(f'lean-native build-exe failed ({proc.returncode}): {proc.stderr}')

        backend_receipt = json.loads(proc.stdout.strip().splitlines()[-1])
        if backend_receipt.get('backend') != 'hybrid' or backend_receipt.get('lto_mode') != 'off':
            raise ValueError(f'unexpected backend receipt mode: {backend_receipt}')
        if backend_receipt.get('fallback_decls') != ['_lean_main'] or backend_receipt.get('unexplained_fallback_count') != 0:
            raise ValueError(f'unexpected hybrid fallbacks: {backend_receipt}')
        compiled_decls = backend_receipt.get('compiled_decls', [])
        for req in ('l_sipRoundV1', 'l_rotl64Sip', 'l_sipRoundV0', 'l_rotl32Chacha'):
            if req not in compiled_decls:
                raise ValueError(f'required declaration {req} missing from compiled_decls')

        ll_path = Path(f'{out_bin}.lnir.ll')
        stock_c_path = keep_dir / 'stock.c'
        stock_o_path = keep_dir / 'stock.o'
        rt_bc_path = keep_dir / 'lean_native_rt.bc'
        lnir_o_path = keep_dir / 'lnir.o'
        for p in (out_bin, ll_path, stock_c_path, stock_o_path, rt_bc_path, lnir_o_path):
            if not p.is_file():
                raise ValueError(f'expected build artifact missing: {p}')

        abi_checks = check_c_and_ir_abi(
            stock_c_path.read_text(encoding='utf-8'),
            ll_path.read_text(encoding='utf-8'),
            compiled_decls,
        )
        elf_checks = check_symbol_partition_and_relocations(
            stock_o_path,
            lnir_o_path,
            out_bin,
            compiled_decls,
        )
        vector_checks = check_live_vectors(out_bin)
        negative_checks = check_negative_controls(keep_dir, out_bin, compiled_decls)

        artifact_digests = {
            'program_sha256': program_sha256,
            'stock_c_sha256': sha256_file(stock_c_path),
            'lean_native_rt_bc_sha256': sha256_file(rt_bc_path),
            'lnir_ll_sha256': sha256_file(ll_path),
            'stock_o_sha256': sha256_file(stock_o_path),
            'lnir_o_sha256': sha256_file(lnir_o_path),
            'elf_sha256': sha256_file(out_bin),
        }

    receipt = {
        'schema': 'continuity.artifact.v1',
        'source_inventory': source_inventory,
        'program_sha256': program_sha256,
        'fixture_path': report.SIP,
        'root_symbol': 'l_sipRoundV1',
        'helper_symbol': 'l_rotl64Sip',
        'mode': 'hybrid',
        'opt': '-O3',
        'lto': 'off',
        'backend_receipt_is_proof': False,
        'slice_level': 'L4',
        'toolchain': toolchain,
        'artifacts': artifact_digests,
        'abi_checks': abi_checks,
        'elf_checks': elf_checks,
        'execution_checks': vector_checks,
        'negative_controls': negative_checks,
        'residual_tcb': [
            'frontend (Lean 4.36 elaborator + .impure LCNF + EmitC for _lean_main I/O harness)',
            'kernel (Lean 4.36 kernel + OmniEval/LLVMAst/x86-64 specification adequacy)',
            'runtime (libleanshared.so stdin/stdout and Nat/UInt64 boundary conversion in _lean_main)',
            'toolchain (lld relocation patching outside l_sipRoundV1/l_rotl64Sip 0-relocation .text bodies)',
            'host (Linux x86-64 loader, OS, and CPU hardware)',
        ],
    }
    report.verify_artifact_receipt(receipt, expected_tree=source_inventory)
    return receipt


def self_test() -> None:
    receipt = validate_slice_artifact(allow_uncommitted_inventory=True)
    expected_tree = receipt['source_inventory']
    report.verify_artifact_receipt(receipt, expected_tree=expected_tree)

    # Tampered receipts and raw BackendReceipts must fail closed
    for bad in [
        {'backend': 'hybrid', 'proved_decls': ['l_sipRoundV1'], 'proved_count': 13},
        {**receipt, 'program_sha256': '0' * 64},
        {**receipt, 'source_inventory': 'f' * 64},
        {**receipt, 'backend_receipt_is_proof': True},
        {**receipt, 'elf_checks': {**receipt['elf_checks'], 'sipRoundV1_text_bytes_hex': 'c3'}},
        {**receipt, 'negative_controls': {**receipt['negative_controls'], 'rot18_binary_mutant_live_output': 15032795139}},
    ]:
        rejected = False
        try:
            report.verify_artifact_receipt(bad, expected_tree=expected_tree)
        except ValueError:
            rejected = True
        if not rejected:
            raise SystemExit(f'self-test failed: tampered receipt accepted: {bad}')
    print('validate_artifact self-test OK')


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--allow-uncommitted-inventory', action='store_true',
                        help='hash working git index/files for local pre-commit testing')
    parser.add_argument('--require-l4', action='store_true')
    parser.add_argument('--out', help='write authenticated JSON receipt to path')
    args = parser.parse_args(argv)

    if args.self_test:
        self_test()
        return 0

    receipt = validate_slice_artifact(allow_uncommitted_inventory=args.allow_uncommitted_inventory)
    if args.require_l4 and receipt.get('slice_level') != 'L4':
        raise SystemExit('artifact did not reach L4 validation')
    rendered = json.dumps(receipt, indent=2, sort_keys=True) + '\n'
    if args.out:
        Path(args.out).write_text(rendered, encoding='utf-8')
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
