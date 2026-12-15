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
TOOLCHAIN = (ROOT / 'lean-toolchain').read_text().strip()
SOURCE = "LeanNative/Tests/RV32Kernels.lean"
OUTPUT = ROOT / "LeanNative/Proofs/RV32Images.lean"
NAMES = ("mix", "mix2", "product", "minimum", "maximum", "difference", "cappedSum", "mixedMax",
         "rotate", "maskedRotate", "reorder", "foldDown", "hashDown", "seededFold", "boundedHash")
NAMESPACE = "LeanNative.RV32Kernels"


def load_table(data, byte_loader):
    phoff, = struct.unpack_from('<I', data, 28)
    stride, count = struct.unpack_from('<HH', data, 42)
    if phoff < 52 or stride != 32 or not 0 < count < 0xffff or phoff + stride * count > len(data):
        raise ValueError('invalid program header table')
    loads = []
    granule = 1 if byte_loader else 4096
    previous_end = 0
    for index in range(count):
        kind, offset, address, physical, size, memory, flags, align = struct.unpack_from(
            '<8I', data, phoff + index * stride)
        if kind == 0x6474e551 and flags & 1:
            raise ValueError('executable stack in static image')
        if kind in (0, 6, 0x6474e551, 0x70000003):
            continue
        if kind != 1:
            raise ValueError('unsupported program header in static image')
        if (not memory or physical != address or size > memory or offset + size > len(data)
                or address + memory > 2**32 or flags not in (4, 5, 6)):
            raise ValueError('invalid static load range or permissions')
        if align & (align - 1) or (address - offset) % max(align, granule):
            raise ValueError('invalid load alignment')
        step = 1 if byte_loader else max(align, granule)
        if address // step * step < previous_end:
            raise ValueError('overlapping or unordered load mappings')
        previous_end = (address + memory + step - 1) // step * step
        loads.append((offset, address, size, flags))
    return loads


def extract_definitions(elf, names, namespace, *, byte_loader=False):
    report, = json.loads(subprocess.check_output([
        "llvm-readobj-18", "--elf-output-style=JSON", "--file-headers",
        "--sections", "--symbols", elf,
    ]))
    header = report["ElfHeader"]
    if (report["FileSummary"]["Format"] != "elf32-littleriscv"
            or header["Type"] != "Executable (0x2)" or header["Flags"]["Value"] not in (0, 1)):
        raise ValueError("expected a linked little-endian RV32 soft-float ELF")
    alignment = 2 if header["Flags"]["Value"] else 4
    sections = [row["Section"] for row in report["Sections"]]
    if any(s['Type']['Name'] in ('SHT_DYNAMIC', 'SHT_DYNSYM', 'SHT_REL', 'SHT_RELA', 'SHT_RELR')
           for s in sections):
        raise ValueError('dynamic or relocatable sections in static image')
    section, = [s for s in sections if s["Name"]["Name"] == ".text"]
    if section["Type"]["Name"] != "SHT_PROGBITS" or section["Flags"]["Value"] != 6:
        raise ValueError("expected allocated executable .text")
    data = elf.read_bytes()
    segments = load_table(data, byte_loader)
    symbols = [row["Symbol"] for row in report["Symbols"]]
    lines = [f"def imageUsesRVC : Bool := {str(alignment == 2).lower()}", ""]
    for name in names:
        expected = name if namespace is None else symbol_name(namespace, name)
        symbol, = [s for s in symbols if s["Name"]["Name"] == expected]
        pc, size = symbol["Value"], symbol["Size"]
        offset = pc - section["Address"]
        if (symbol["Type"]["Name"] != "Function" or symbol["Section"]["Value"] != section["Index"]
                or symbol['Binding']['Name'] != 'Global' or symbol['Other']['Value'] != 0
                or offset < 0 or offset + size > section["Size"] or not size or pc % alignment or size % alignment):
            raise ValueError(f"invalid .text function {name}")
        start = section["Offset"] + offset
        if not any(flags == 5 and address <= pc and pc + size <= address + file_size
                   and file_offset + pc - address == start
                   for file_offset, address, file_size, flags in segments):
            raise ValueError(f'not uniquely file-backed in an RX load segment: {name}')
        code = data[start:start + size]
        if len(code) != size or (alignment == 4 and any(byte & 3 != 3 for byte in code[::4])):
            raise ValueError(f"invalid RV32 instruction bytes for {name}")
        values = ", ".join(f"0x{byte:02x}" for byte in code)
        lines.extend([f"def {name}Bytes : List UInt8 := [{values}]",
                      f"def {name}PC : UInt32 := 0x{pc:08x}", ""])
    return "\n".join(lines)


def extract(elf, names, module, namespace, *, byte_loader=False):
    body = extract_definitions(elf, names, namespace, byte_loader=byte_loader)
    return f'import {module}\n\nnamespace {namespace}\n\n{body}\nend {namespace}\n'


def code_digest(snapshot, elf, names, namespace):
    """Hash executable RV32 PT_LOAD segments and extracted Lean definitions."""
    extracted = extract_definitions(elf, names, namespace)
    segments = [seg for seg in load_table(snapshot, False) if seg[3] == 5]
    if not segments:
        raise ValueError('expected at least one RX PT_LOAD segment in RV32 ELF')
    digest = sha256()
    for offset, address, size, flags in segments:
        digest.update(f'{address:#x}:{flags}:{size}:'.encode())
        digest.update(snapshot[offset:offset + size])
    digest.update(b'\n--extracted--\n')
    digest.update(extracted.encode('utf-8'))
    return digest.hexdigest(), extracted


def symbol_name(namespace, name):
    return 'l_' + (namespace + '.' + name).replace('.', '_')


def generate(directory, names, source, namespace, march='rv32im'):
    ir, elf = directory / "kernels.ll", directory / "kernels.elf"
    subprocess.run([ROOT / ".lake/build/bin/lean-native", "emit-llvm",
                    source, "--arch", "riscv64", "-o", ir], cwd=ROOT, check=True)
    subprocess.run([
        "clang-18", "--target=riscv32-unknown-elf", f"-march={march}", "-mabi=ilp32",
        "-mno-relax", "-O2", "-ffunction-sections", "-nostdlib", "-fuse-ld=lld-18",
        "-Wl,--no-relax,--gc-sections,-Ttext=0x20000", "-Wl,-e," + symbol_name(namespace, names[0]),
        *["-Wl,-u," + symbol_name(namespace, name) for name in names], ir, "-o", elf,
    ], check=True)
    subprocess.run(["llvm-objdump-18", "-d", elf], check=True)


def fresh_source(directory, source, project):
    project = project.resolve()
    scratch = directory.resolve() / 'fresh'
    scratch.mkdir()
    env = dict(os.environ, LEAN_SRC_PATH=str(project), LEAN_PATH=str(scratch), ELAN_TOOLCHAIN=TOOLCHAIN)
    lean = ['lean', '-j2', '-DwarningAsError=true']
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT, env=env, text=True).strip()
    toolchain = (Path(prefix) / 'src/lean').resolve()
    built, visiting = set(), set()

    def elaborate(path):
        if path in built:
            return
        if path in visiting:
            raise ValueError(f'cyclic import of {path}')
        visiting.add(path)
        relative = path.relative_to(project)
        package = relative.with_suffix('').parts[0]
        if package in ('Init', 'Lean', 'Std', 'Lake', 'LeanSys') or (
                package == 'LeanNative' and (project != ROOT or relative.parts[1:2] != ('Tests',))):
            raise ValueError(f'source shadows a validator or toolchain package: {relative}')
        output = scratch / relative.with_suffix('.olean')
        output.parent.mkdir(exist_ok=True, parents=True)
        dependencies = subprocess.check_output([*lean, '--src-deps', relative], cwd=project,
                                               env=env, text=True)
        for line in dependencies.splitlines():
            dependency = (project / line).resolve()
            if not dependency.is_relative_to(toolchain):
                elaborate(dependency)
        subprocess.run([*lean, '-o', output, relative], cwd=project, env=env, check=True)
        visiting.remove(path)
        built.add(path)

    elaborate((project / source).resolve())
    library = ROOT / '.lake/build/lib/lean'
    if (scratch / 'LeanNative').exists():
        for parent in sorted((scratch / 'LeanNative').rglob('*'), reverse=True) + [scratch / 'LeanNative']:
            original = library / parent.relative_to(scratch)
            if parent.is_dir() and original.is_dir():
                for sibling in original.iterdir():
                    target = parent / sibling.name
                    if not target.exists() and not target.with_suffix('.olean').exists():
                        target.symlink_to(sibling)
    env['LEAN_PATH'] = os.pathsep.join([str(scratch), str(library),
                                       str(ROOT / '.lake/packages/lean-sys/.lake/build/lib/lean')])
    return lean, env


def source_guard(source, namespace, names):
    module = source[:-5].replace('/', '.')
    targets = ', '.join(f'`{namespace}.{name}' for name in names)
    return f'''
set_option autoImplicit false
open Lean in
run_cmd do
  for target in [{targets}] do
    unless (← findModuleOf? target) == some `{module} do
      throwError "expected {{target}} defined in {module}"
'''


def axiom_guard(roots):
    targets = ', '.join(f'``{name}' for name in roots)
    if not targets:
        raise ValueError('empty RV32 proof audit')
    return '''
open Lean Elab Command in
run_cmd do
  let roots := [ROOTS]
  for root in roots do
    let deps ← liftCoreM <| Lean.collectAxioms root
    for dep in deps do
      unless [``propext, ``Quot.sound].contains dep do
        throwError "unexpected axiom {dep} in {root}"
    logInfo m!"{root}: {deps}"
  let violations := LeanNative.Proofs.auditExecutableCone (← getEnv) roots
  unless violations.isEmpty do
    throwError "RV32 dependency audit rejected {LeanNative.Proofs.renderConeViolations violations}"
'''.replace('ROOTS', targets)


def verify(directory, source, namespace, names, images, project):
    lean, env = fresh_source(directory, source, project)
    proof = ('import LeanNative.Proofs.AxiomCone\nimport LeanNative.Proofs.RV32ScalarTactic\n'
             + images + source_guard(source, namespace, names))
    proof += f'\nnamespace {namespace}\n'
    for name in names:
        target = f'_root_.{namespace}.{name}'
        proof += (f'theorem {name}_validated : LeanNative.RV32Scalar.BoundedImplements {name}PC {name}Bytes '
                  f'{target} := by rv32_validate\n'
                  f'theorem {name}_loaded (fetch : LeanNative.RV32Leaf.Fetch) '
                  f'(mapped : LeanNative.RV32Leaf.Loaded fetch {name}PC {name}Bytes) : '
                  f'LeanNative.RV32Scalar.Bounded fetch {name}PC (fun regs => {target} (regs 10) (regs 11)) := '
                  f'{name}_validated.loaded fetch mapped\n'
                  f'theorem {name}_placed : LeanNative.RV32Scalar.Placed imageUsesRVC {name}PC {name}Bytes '
                  f'{target} := {name}_validated.place (by unfold LeanNative.RV32Scalar.aligned; decide +kernel) '
                  f'(by decide +kernel) (by decide +kernel)\n'
                  f'theorem {name}_firstExit : LeanNative.RV32Scalar.FirstExit imageUsesRVC {name}PC '
                  f'{name}Bytes {target} := {name}_placed.firstExit\n')
    proof += f'end {namespace}\n'
    proof += axiom_guard(f'{namespace}.{name}_{suffix}' for name in names
                         for suffix in ('loaded', 'placed', 'firstExit'))
    report = subprocess.run([*lean, '--stdin'], input=proof, text=True, cwd=ROOT,
                            env=env, stdout=subprocess.PIPE)
    print(report.stdout, end='')
    report.check_returncode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument('--elf-out', type=Path, help='save a new ELF only after successful validation')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--linked-elf', type=Path, help='validate an existing ELF instead of compiling one')
    mode.add_argument('--march', choices=('rv32im', 'rv32imc'), default='rv32im')
    parser.add_argument('--project', type=Path, default=ROOT, help='source root for an existing ELF')
    parser.add_argument('--byte-loader', action='store_true', help='assume exact byte loads, not page mappings')
    parser.add_argument('--source', default=SOURCE)
    parser.add_argument('--namespace', default=NAMESPACE)
    parser.add_argument('names', nargs='*')
    args = parser.parse_args()
    args.project = args.project.resolve()
    fixture = (not args.linked_elf and args.march == 'rv32im' and args.source == SOURCE
               and args.namespace == NAMESPACE and not args.names)
    if (args.project != ROOT or args.byte_loader) and not args.linked_elf:
        parser.error('--project and --byte-loader require --linked-elf')
    if not fixture and (args.write or not args.names):
        parser.error('custom sources require declaration names and cannot replace the fixture')
    identifier = r'[A-Za-z][A-Za-z0-9]*'
    if (not re.fullmatch(rf'{identifier}(?:/{identifier})*\.lean', args.source) or
            not re.fullmatch(rf'{identifier}(?:\.{identifier})*', args.namespace) or
            any(not re.fullmatch(identifier, name) for name in args.names)):
        parser.error('expected simple module, namespace and declaration names')
    names = args.names or NAMES
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        elf = Path(temp) / 'kernels.elf'
        if args.linked_elf:
            elf.write_bytes(args.linked_elf.read_bytes())
        else:
            generate(Path(temp), names, args.source, args.namespace, args.march)
        snapshot = elf.read_bytes()
        print('ELF SHA256', sha256(snapshot).hexdigest(), flush=True)
        module = args.source[:-5].replace('/', '.')
        print('Load granularity:', 'exact bytes' if args.byte_loader else '4096-byte pages')
        result = extract(elf, names, module, args.namespace, byte_loader=args.byte_loader)
        verify(Path(temp), args.source, args.namespace, names, result, args.project.resolve())
        if elf.read_bytes() != snapshot:
            raise SystemExit('ELF changed during proof generation')
        if args.write:
            OUTPUT.write_text(result)
        elif fixture and (not OUTPUT.exists() or OUTPUT.read_text() != result):
            raise SystemExit("RV32Images.lean differs. Regenerate with --write.")
        if args.elf_out:
            with args.elf_out.open('xb') as destination:
                destination.write(snapshot)
