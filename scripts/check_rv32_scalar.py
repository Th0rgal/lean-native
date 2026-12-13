"""Rebuild the linked scalar fixtures. Pass --write to update the Lean image."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SOURCE = "LeanNative/Tests/RV32Kernels.lean"
OUTPUT = ROOT / "LeanNative/Proofs/RV32Images.lean"
NAMES = ("mix", "mix2", "product")
NAMESPACE = "LeanNative.RV32Kernels"


def extract(elf, names, module, namespace):
    report, = json.loads(subprocess.check_output([
        "llvm-readobj-18", "--elf-output-style=JSON", "--file-headers",
        "--sections", "--symbols", elf,
    ]))
    header = report["ElfHeader"]
    if (report["FileSummary"]["Format"] != "elf32-littleriscv"
            or header["Type"] != "Executable (0x2)" or header["Flags"]["Value"]):
        raise ValueError("expected a linked little-endian RV32 soft-float ELF without RVC")
    sections = [row["Section"] for row in report["Sections"]]
    section, = [s for s in sections if s["Name"]["Name"] == ".text"]
    if section["Type"]["Name"] != "SHT_PROGBITS" or section["Flags"]["Value"] != 6:
        raise ValueError("expected allocated executable .text")
    data = elf.read_bytes()
    phoff, = struct.unpack_from('<I', data, 28)
    stride, count = struct.unpack_from('<HH', data, 42)
    if stride != 32 or phoff + stride * count > len(data):
        raise ValueError('invalid program header table')
    segments = [struct.unpack_from('<8I', data, phoff + index * stride) for index in range(count)]
    symbols = [row["Symbol"] for row in report["Symbols"]]
    lines = [f"import {module}", "", f"namespace {namespace}", ""]
    for name in names:
        symbol, = [s for s in symbols if s["Name"]["Name"] == symbol_name(namespace, name)]
        pc, size = symbol["Value"], symbol["Size"]
        offset = pc - section["Address"]
        if (symbol["Type"]["Name"] != "Function" or symbol["Section"]["Value"] != section["Index"]
                or offset < 0 or offset + size > section["Size"] or not size or pc % 4 or size % 4):
            raise ValueError(f"invalid .text function {name}")
        start = section["Offset"] + offset
        segment, = [entry for entry in segments if entry[0] == 1 and
                    entry[2] < pc + size and pc < entry[2] + entry[5]]
        _, file_offset, address, physical, file_size, mem_size, flags, _ = segment
        if (flags != 5 or physical != address or pc < address or file_size > mem_size or
                pc + size > address + file_size or file_offset + pc - address != start or
                file_offset + file_size > len(data) or address + mem_size > 2**32):
            raise ValueError(f'not uniquely file-backed in an RX load segment: {name}')
        code = data[start:start + size]
        if len(code) != size or any(byte & 3 != 3 for byte in code[::4]):
            raise ValueError(f"invalid RV32 instruction bytes for {name}")
        values = ", ".join(f"0x{byte:02x}" for byte in code)
        lines.extend([f"def {name}Bytes : List UInt8 := [{values}]",
                      f"def {name}PC : UInt32 := 0x{pc:08x}", ""])
    return "\n".join([*lines, f"end {namespace}", ""])


def symbol_name(namespace, name):
    return 'l_' + (namespace + '.' + name).replace('.', '_')


def generate(directory, names, source, namespace):
    ir, elf = directory / "kernels.ll", directory / "kernels.elf"
    subprocess.run([ROOT / ".lake/build/bin/lean-native", "emit-llvm",
                    source, "--arch", "riscv64", "-o", ir], cwd=ROOT, check=True)
    subprocess.run([
        "clang-18", "--target=riscv32-unknown-elf", "-march=rv32im", "-mabi=ilp32",
        "-mno-relax", "-O2", "-ffunction-sections", "-nostdlib", "-fuse-ld=lld-18",
        "-Wl,--no-relax,--gc-sections,-Ttext=0x20000", "-Wl,-e," + symbol_name(namespace, names[0]),
        *["-Wl,-u," + symbol_name(namespace, name) for name in names], ir, "-o", elf,
    ], check=True)
    subprocess.run(["llvm-objdump-18", "-d", elf], check=True)
    print('ELF SHA256', sha256(elf.read_bytes()).hexdigest(), flush=True)
    module = source[:-5].replace('/', '.')
    return extract(elf, names, module, namespace)


def verify(directory, source, namespace, names, images):
    output = directory / Path(source).with_suffix('.olean')
    output.parent.mkdir(exist_ok=True, parents=True)
    library = ROOT / '.lake/build/lib/lean'
    for parent in Path(source).parents:
        if parent == Path('.') or not (library / parent).is_dir():
            continue
        for sibling in (library / parent).iterdir():
            target = directory / parent / sibling.name
            if not target.exists() and sibling.stem != output.stem:
                target.symlink_to(sibling)
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(directory), str(library),
                                       str(ROOT / '.lake/packages/lean-sys/.lake/build/lib/lean')])
    lean = ['lean', '-j2', '-DwarningAsError=true']
    subprocess.run([*lean, '-o', output, source], cwd=ROOT, env=env, check=True)
    proof = 'import LeanNative.Proofs.RV32ScalarTactic\n' + images + f'\nnamespace {namespace}\n'
    for name in names:
        proof += (f'theorem {name}_validated : LeanNative.RV32Scalar.Implements {name}PC {name}Bytes '
                  f'{name} := by rv32_scalar\n#print axioms {namespace}.{name}_validated\n')
    proof += f'end {namespace}\n'
    report = subprocess.run([*lean, '--stdin'], input=proof, text=True, cwd=ROOT,
                            env=env, stdout=subprocess.PIPE)
    print(report.stdout, end='')
    report.check_returncode()
    for name in names:
        if f"'{namespace}.{name}_validated' depends on axioms: [propext, Quot.sound]" not in report.stdout.splitlines():
            raise ValueError(f'unexpected axiom report for {name}')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument('--elf-out', type=Path, help='save a new ELF only after successful validation')
    parser.add_argument('--source', default=SOURCE)
    parser.add_argument('--namespace', default=NAMESPACE)
    parser.add_argument('names', nargs='*')
    args = parser.parse_args()
    fixture = args.source == SOURCE and args.namespace == NAMESPACE and not args.names
    if not fixture and (args.write or not args.names):
        parser.error('custom sources require declaration names and cannot replace the fixture')
    identifier = r'[A-Za-z][A-Za-z0-9]*'
    if (not re.fullmatch(rf'{identifier}(?:/{identifier})*\.lean', args.source) or
            not re.fullmatch(rf'{identifier}(?:\.{identifier})*', args.namespace) or
            any(not re.fullmatch(identifier, name) for name in args.names)):
        parser.error('expected simple module, namespace and declaration names')
    names = args.names or NAMES
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        result = generate(Path(temp), names, args.source, args.namespace)
        verify(Path(temp), args.source, args.namespace, names, result)
        if args.write:
            OUTPUT.write_text(result)
        elif fixture and (not OUTPUT.exists() or OUTPUT.read_text() != result):
            raise SystemExit("RV32Images.lean differs. Regenerate with --write.")
        if args.elf_out:
            with args.elf_out.open('xb') as destination:
                destination.write((Path(temp) / 'kernels.elf').read_bytes())
