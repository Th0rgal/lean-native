"""Translate Lean ByteArray kernels under a flat-buffer ABI and check their linked bytes."""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, axiom_guard, code_digest, extract, extract_definitions, fresh_source, source_guard, symbol_name


@dataclass(frozen=True)
class Suite:
    module: str
    kernels: dict[str, int | None]
    tactic: str
    output: Path

    @property
    def entries(self):
        return {name + suffix: name for suffix in ('', '___redArg') for name in self.kernels}

    @property
    def namespace(self):
        return 'LeanNative.' + self.module

    @property
    def source(self):
        return f'LeanNative/Tests/{self.module}.lean'


COPY = Suite('RV32Buffers', {'copyOne': 1, 'copyTwo': 2, 'copyFour': 4}, 'rv32_buffer',
             ROOT / 'LeanNative/Proofs/RV32BufferImages.lean')
CHECKSUM = Suite('RV32Checksum', {'checksumOne': 1, 'checksumTwo': 2, 'checksumFour': 4, 'checksumEight': 8,
                                 'balanced': 4, 'reversed': 8, 'shuffled': 8},
                 'rv32_checksum', ROOT / 'LeanNative/Proofs/RV32ChecksumImages.lean')
XOR = Suite('RV32Xor', {'xorOne': 1, 'xorTwo': 2, 'xorFour': 4, 'xorEight': 8},
            'rv32_xor', ROOT / 'LeanNative/Proofs/RV32XorImages.lean')
FOLD = Suite('RV32FoldBytes', {'sumBytes': None, 'xorBytes': None, 'mulBytes': None, 'commutedSum': None},
             'rv32_fold_bytes', ROOT / 'LeanNative/Proofs/RV32FoldBytesImages.lean')
WRITE_LOOP = Suite('RV32WriteLoop', {'copyBytes': None, 'xorBytes': None, 'xorBytesComm': None},
                   'rv32_write_loop', ROOT / 'LeanNative/Proofs/RV32WriteLoopImages.lean')
WRITE_SHA256 = 'b5fcbf16db7a0a431b6e64162f1969333dd9cbbe1245eeb26247623848bcfa4c'
PACKET = Suite('RV32Packet', {'header': None}, 'decide +kernel', ROOT / 'LeanNative/Proofs/RV32PacketImages.lean')
PACKET_SHA256 = '6e3716068a232ae3e02f824699c3d12952743036f5ce82fe914e2958f7887f82'


def build(directory, suite):
    ir, elf = directory / 'buffers.ll', directory / 'buffers.elf'
    subprocess.run(['lake', 'env', ROOT / '.lake/build/bin/lean-native', 'emit-llvm', suite.source,
                    '--arch', 'riscv64', '-o', ir], cwd=ROOT, check=True)
    names = [symbol_name(suite.namespace, name) for name in suite.entries]
    adapters = [ROOT / 'scripts/rv32_flat_buffers.ll']
    if suite in (FOLD, WRITE_LOOP):
        adapters.append(ROOT / 'scripts/rv32_flat_indices.ll')
    subprocess.run(['clang-18', '--target=riscv32-unknown-elf', '-march=rv32im', '-mabi=ilp32',
                    '-O2', '-flto', '-ffunction-sections', '-nostdlib', '-fuse-ld=lld-18',
                    '-mno-relax', '-Wl,-mllvm,-mattr=+m',
                    '-Wl,--no-relax,--gc-sections,-Ttext=0x20000,-e,' + names[0],
                    *['-Wl,-u,' + symbol for symbol in names[1:]], ir,
                    *adapters, '-o', elf], check=True)
    return elf


def check_mutations(elf, suite, lean, env):
    report, = json.loads(subprocess.check_output([
        'llvm-readobj-18', '--elf-output-style=JSON', '--sections', '--symbols', elf]))
    text, = [row['Section'] for row in report['Sections'] if row['Section']['Name']['Name'] == '.text']
    data = elf.read_bytes()
    mutant = elf.with_name('mutant.elf')
    module = 'LeanNative.Proofs.' + suite.module
    proofs = [f'import {module}', f'namespace {suite.namespace}']
    operand = ('storeOffset', 4, 0x80) if suite == COPY else ('loadOffset', 2, 0x10)
    mutations = 0
    for entry, name in suite.entries.items():
        symbol, = [row['Symbol'] for row in report['Symbols']
                   if row['Symbol']['Name']['Name'] == symbol_name(suite.namespace, entry)]
        start = text['Offset'] + symbol['Value'] - text['Address']
        extra = []
        def locate(mask, value):
            return next(offset for offset in range(0, symbol['Size'], 4)
                        if int.from_bytes(data[start + offset:start + offset + 4], 'little') & mask == value)

        if suite == XOR or (suite == CHECKSUM and suite.kernels[name] > 1):
            xor = locate(0xfe00707f, 0x4033)
            extra = [('xorToOr', xor + 1, 0x20), ('xorOperand', xor + 2, 0x10)]
        if suite == XOR:
            store = locate(0x707f, 0x23)
            extra.extend([('storeOffset', store, 0x80), ('storeBase', store + 1, 0x80)])
        changes = [('loadBase', 1, 0x80), operand, *extra, ('returnBase', symbol['Size'] - 3, 0x80)]
        if suite == PACKET:
            changes = [('xorToOr', 1, 32), ('channel', 2, 16), ('firstOffset', 4, 128),
                       ('shift', 10, 16), ('secondOffset', 12, 128), ('returnBase', 17, 128)]
        if suite == FOLD:
            changes = [('guard', 1, 1), ('bias', 6, 16), ('pointer', 10, 16), ('loadBase', 13, 128),
                       ('loadOffset', 14, 16), ('counter', 18, 16), ('operand', 22, 16),
                       ('copy', 26, 16), ('back', 29, 1), ('returnBase', 33, 128)]
        if suite == WRITE_LOOP:
            store = locate(0x707f, 0x23)
            changes = [('guard', 1, 1), ('targetBias', 6, 16), ('sourceBias', 10, 16),
                       ('pointer', 14, 16), ('loadBase', 17, 128), ('loadOffset', 18, 16),
                       ('storeOffset', store, 128), ('storeBase', store + 1, 128),
                       ('storeValue', store + 2, 16), ('restore', store + 5, 128),
                       ('back', store + 9, 1), ('returnBase', store + 13, 128)]
            if name in ('xorBytes', 'xorBytesComm'):
                changes.extend([('targetPointer', 21, 128), ('targetRead', 25, 128),
                                ('targetReadBase', 26, 1), ('targetReadOffset', 26, 16),
                                ('counter', 30, 16), ('xorToOr', 33, 32), ('xorOperand', 34, 128)])
            else:
                changes.extend([('targetPointer', 25, 128), ('counter', 22, 16)])
            if {offset // 4 for _, offset, _ in changes} != set(range(symbol['Size'] // 4)):
                raise ValueError(f'incomplete write-loop instruction coverage for {entry}')
        for label, offset, mask in changes:
            changed = bytearray(data)
            mutations += 1
            changed[start + offset] ^= mask
            mutant.write_bytes(changed)
            image = extract_definitions(mutant, [entry], suite.namespace)
            parameter = ('' if suite in (WRITE_LOOP, PACKET) else
                         f'((inferOp {entry}PC {entry}Bytes).getD .add)' if suite == FOLD
                         else str(suite.kernels[name] - 1))
            proofs.extend([f'namespace {label}_{entry}', image,
                           f'example : checkImage {entry}PC {entry}Bytes {parameter} = false '
                           ':= by decide +kernel', f'end {label}_{entry}'])
    proofs.append(f'end {suite.namespace}')
    subprocess.run([*lean, '--stdin'], env=env,
                   input='\n'.join(proofs), text=True, cwd=ROOT, check=True)
    malformed = bytearray(data)
    malformed[36] = 8
    mutant.write_bytes(malformed)
    try:
        extract(mutant, suite.entries, module, suite.namespace)
    except ValueError as error:
        if str(error) != 'expected a linked little-endian RV32 soft-float ELF':
            raise
    else:
        raise ValueError('accepted incompatible ELF flags')
    print(f'Kernel rejected {mutations} instruction mutations; extractor rejected RV32E flags')


def verify(elf, suite, lean, env):
    snapshot = elf.read_bytes()
    print('ELF SHA256', sha256(snapshot).hexdigest(), flush=True)
    digest, _ = code_digest(snapshot, elf, suite.entries, suite.namespace)
    if suite == WRITE_LOOP and digest != WRITE_SHA256:
        raise ValueError(f'write-loop ELF differs from the pinned artifact: {digest}')
    if suite == PACKET and digest != PACKET_SHA256:
        raise ValueError(f'packet ELF differs from the pinned artifact: {digest}')
    proof = extract(elf, suite.entries, 'LeanNative.Proofs.' + suite.module, suite.namespace)
    proof += f'\nnamespace {suite.namespace}\n\nexample : imageUsesRVC = false := by decide +kernel\n\n'
    roots = []
    for entry, name in suite.entries.items():
        if suite == PACKET:
            proof += f'theorem {entry}_placed : checkImage {entry}PC {entry}Bytes = true := by {suite.tactic}\n\n'
            roots.append(f'{suite.namespace}.{entry}_placed')
            continue
        length = suite.kernels[name]
        index = '' if length is None else f'{length - 1} '
        args = f'{entry}PC {entry}Bytes {index}_root_.{suite.namespace}.{name}'
        if suite == WRITE_LOOP:
            args += ' false (steps false) 44' if name == 'copyBytes' else ' true (steps true) 52'
        proof += (f'theorem {entry}_placed : Placed {args} := by\n'
                  f'  {suite.tactic} _root_.{suite.namespace}.{name}\n\n')
        roots.append(f'{suite.namespace}.{entry}_placed')
        if suite == COPY and entry == name:
            proof += f'theorem {name}_correct : Implements {args} := {name}_placed.implements\n\n'
    proof += f'end {suite.namespace}\n'
    if suite == WRITE_LOOP:
        roots.append('LeanNative.RV32WriteLoop.Recurrence.result')
        roots.append('LeanNative.RV32WriteLoop.Placed.prefix_execution')
        roots.append('LeanNative.RV32WriteLoop.Recurrence.arena_result')
        roots.append('LeanNative.RV32WriteLoop.Placed.arena_execution')
    if suite == PACKET:
        roots.append(f'{suite.namespace}.header_correct')
    audit = axiom_guard(roots)
    imports, body = proof.split('\n', 1)
    guard = source_guard(suite.source, suite.namespace, suite.kernels)
    result = subprocess.run([*lean, '--stdin'], env=env,
                            input='import LeanNative.Proofs.AxiomCone\n' + imports + '\n' + guard + body + audit,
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
    suites = parser.add_mutually_exclusive_group()
    suites.add_argument('--checksum', action='store_true')
    suites.add_argument('--xor', action='store_true')
    suites.add_argument('--fold', action='store_true')
    suites.add_argument('--write-loop', action='store_true')
    suites.add_argument('--packet', action='store_true')
    args = parser.parse_args()
    suite = (PACKET if args.packet else WRITE_LOOP if args.write_loop else FOLD if args.fold else XOR if args.xor
             else CHECKSUM if args.checksum else COPY)
    if not args.no_build:
        subprocess.run(['lake', 'build', 'LeanNative.Proofs.AxiomCone', 'LeanNative.Proofs.' + suite.module, 'lean-native'],
                       cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as temp:
        elf = build(Path(temp), suite)
        lean, env = fresh_source(elf.parent, suite.source, ROOT)
        generated = verify(elf, suite, lean, env)
        if args.mutations:
            check_mutations(elf, suite, lean, env)
        if args.write:
            suite.output.write_text(generated)
        elif suite.output.read_text() != generated:
            raise SystemExit('linked buffer images differ from the committed fixture')
