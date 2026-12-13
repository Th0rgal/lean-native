"""Translate Lean ByteArray kernels under a flat-buffer ABI and check their linked bytes."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, extract, extract_definitions, fresh_source, source_guard, symbol_name


SOURCE = 'LeanNative/Tests/RV32Buffers.lean'
NAMESPACE = 'LeanNative.RV32Buffers'
KERNELS = {'copyOne': 1, 'copyTwo': 2, 'copyFour': 4}
ENTRIES = {name + suffix: name for suffix in ('', '___redArg') for name in KERNELS}
OUTPUT = ROOT / 'LeanNative/Proofs/RV32BufferImages.lean'


def build(directory):
    ir, elf = directory / 'buffers.ll', directory / 'buffers.elf'
    subprocess.run([ROOT / '.lake/build/bin/lean-native', 'emit-llvm', SOURCE,
                    '--arch', 'riscv64', '-o', ir], cwd=ROOT, check=True)
    names = [symbol_name(NAMESPACE, name) for name in ENTRIES]
    subprocess.run(['clang-18', '--target=riscv32-unknown-elf', '-march=rv32im', '-mabi=ilp32',
                    '-O2', '-flto', '-ffunction-sections', '-nostdlib', '-fuse-ld=lld-18',
                    '-mno-relax', '-Wl,--no-relax,--gc-sections,-Ttext=0x20000,-e,' + names[0],
                    *['-Wl,-u,' + symbol for symbol in names[1:]], ir,
                    ROOT / 'scripts/rv32_flat_buffers.ll', '-o', elf], check=True)
    return elf


def check_mutations(elf):
    report, = json.loads(subprocess.check_output([
        'llvm-readobj-18', '--elf-output-style=JSON', '--sections', '--symbols', elf]))
    text, = [row['Section'] for row in report['Sections'] if row['Section']['Name']['Name'] == '.text']
    data = elf.read_bytes()
    mutant = elf.with_name('mutant.elf')
    module = 'LeanNative.Proofs.RV32Buffers'
    proofs = [f'import {module}', f'namespace {NAMESPACE}']
    for entry, name in ENTRIES.items():
        symbol, = [row['Symbol'] for row in report['Symbols']
                   if row['Symbol']['Name']['Name'] == symbol_name(NAMESPACE, entry)]
        start = text['Offset'] + symbol['Value'] - text['Address']
        for label, offset, mask in [('loadBase', 1, 0x80), ('storeOffset', 4, 0x80),
                                    ('returnBase', symbol['Size'] - 3, 0x80)]:
            changed = bytearray(data)
            changed[start + offset] ^= mask
            mutant.write_bytes(changed)
            image = extract_definitions(mutant, [entry], NAMESPACE)
            proofs.extend([f'namespace {label}_{entry}', image,
                           f'example : checkImage {entry}PC {entry}Bytes {KERNELS[name] - 1} = false '
                           ':= by decide +kernel', f'end {label}_{entry}'])
    proofs.append(f'end {NAMESPACE}')
    subprocess.run(['lake', 'env', 'lean', '-j2', '-DwarningAsError=true', '--stdin'],
                   input='\n'.join(proofs), text=True, cwd=ROOT, check=True)
    malformed = bytearray(data)
    malformed[36] = 8
    mutant.write_bytes(malformed)
    try:
        extract(mutant, ENTRIES, module, NAMESPACE)
    except ValueError as error:
        if str(error) != 'expected a linked little-endian RV32 soft-float ELF':
            raise
    else:
        raise ValueError('accepted incompatible ELF flags')
    print(f'Kernel rejected {3 * len(ENTRIES)} instruction mutations; extractor rejected RV32E flags')


def verify(elf):
    snapshot = elf.read_bytes()
    print('ELF SHA256', sha256(snapshot).hexdigest(), flush=True)
    proof = extract(elf, ENTRIES, 'LeanNative.Proofs.RV32Buffers', NAMESPACE)
    proof += f'\nnamespace {NAMESPACE}\n\nexample : imageUsesRVC = false := by decide +kernel\n\n'
    roots = []
    for entry, name in ENTRIES.items():
        args = f'{entry}PC {entry}Bytes {KERNELS[name] - 1} {name}'
        proof += (f'theorem {entry}_placed : Placed {args} := by\n'
                  f'  rv32_buffer {name}\n\n')
        roots.append(f'``{NAMESPACE}.{entry}_placed')
        if entry == name:
            proof += f'theorem {name}_correct : Implements {args} := {name}_placed.implements\n\n'
    proof += f'end {NAMESPACE}\n'
    audit = '''
open Lean Elab Command in
run_cmd do
  for root in [ROOTS] do
    let deps ← liftCoreM <| Lean.collectAxioms root
    for dep in deps do
      unless [``propext, ``Quot.sound].contains dep do
        throwError "unexpected axiom {dep} in {root}"
    logInfo m!"{root}: {deps}"
'''.replace('ROOTS', ', '.join(roots))
    lean, env = fresh_source(elf.parent, SOURCE, ROOT)
    result = subprocess.run([*lean, '--stdin'], env=env,
                            input='import Lean\n' + proof + source_guard(SOURCE, NAMESPACE, KERNELS) + audit,
                            text=True, cwd=ROOT, stdout=subprocess.PIPE)
    print(result.stdout, end='')
    result.check_returncode()
    if elf.read_bytes() != snapshot:
        raise ValueError('ELF changed during proof generation')
    return proof


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--no-build', action='store_true')
    parser.add_argument('--mutations', action='store_true')
    args = parser.parse_args()
    if not args.no_build:
        subprocess.run(['turbo-lean', 'build', 'LeanNative.Proofs.RV32Buffers', 'lean-native'],
                       cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as temp:
        elf = build(Path(temp))
        generated = verify(elf)
        if args.mutations:
            check_mutations(elf)
        if args.write:
            OUTPUT.write_text(generated)
        elif OUTPUT.read_text() != generated:
            raise SystemExit('linked buffer images differ from the committed fixture')
