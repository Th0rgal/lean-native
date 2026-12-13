"""Replay paired-index arithmetic windows inside linked checked-arena kernels."""

from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, axiom_guard, extract_definitions, fresh_source, source_guard, symbol_name


SOURCE = 'LeanNative/Tests/RV32PairArena.lean'
ENTRIES = ('copy___redArg', 'xorBytes___redArg', 'copy', 'xorBytes')
DIGEST = 'a55a6ebfb128e23cb7cede7b7d0f033f8c9cbed45ca9b67b89d08e57b9ca0f22'


def build(directory):
    ir, elf = directory / 'arena.ll', directory / 'arena.elf'
    subprocess.run(['lake', 'env', ROOT / '.lake/build/bin/lean-native', 'emit-llvm', SOURCE,
                    '--arch', 'riscv64', '-o', ir], cwd=ROOT, check=True)
    names = [symbol_name('Arena', name) for name in ENTRIES]
    subprocess.run(['clang-18', '--target=riscv32-unknown-elf', '-march=rv32im', '-mabi=ilp32',
                    '-O2', '-flto', '-ffunction-sections', '-nostdlib', '-fuse-ld=lld-18', '-mno-relax',
                    '-Wl,-mllvm,-mattr=+m', '-Wl,--no-relax,--gc-sections,-Ttext=0x20000,--section-start=.arena=0x40000',
                    '-Wl,-e,' + names[0], *['-Wl,-u,' + name for name in names[1:]], ir,
                    ROOT / 'scripts/rv32_checked_arena.ll', '-o', elf], check=True)
    return elf


def replay(elf):
    digest = sha256(elf.read_bytes()).hexdigest()
    if digest != DIGEST:
        raise ValueError(f'unexpected paired arena ELF: {digest}')
    lean, env = fresh_source(elf.parent, SOURCE, ROOT)
    proof = ['import LeanNative.Tests.RV32PairArena', 'import LeanNative.Semantics.RV32PairPrologue',
             'import LeanNative.Semantics.RV32PairSource',
             'import LeanNative.Proofs.AxiomCone', source_guard(SOURCE, 'Arena', ['copy', 'xorBytes']),
             'namespace LeanNative.RV32PairWindow', extract_definitions(elf, ENTRIES, 'Arena')]
    roots = ['loaded_run', 'indices']
    for name, mode in [('copy', 'false'), ('xorBytes', 'true')]:
        proof.append(f'''theorem {name}_source : RV32PairSource.Recurrence (extent := 65536) Arena.{name} {mode} := by
  constructor
  · intro arena dst src size hd hs
    rw [Arena.{name}, dite_eq_left rfl]
  · intro arena dst src count size hd hs more insideD insideS nextSize nextD nextS
    rw [Arena.{name}, dite_eq_right more]
    rfl''')
        roots.append(name + '_source')
    mutations = 0
    for entry in ENTRIES:
        xor = entry.startswith('xorBytes')
        mode = str(xor).lower()
        proof.append(f'theorem {entry}_checked : checkImage {entry}PC {entry}Bytes {mode} = true ∧ '
                     f'RV32PairPrologue.check {entry}PC 0x40000 {entry}Bytes {mode} = true := by decide +kernel')
        roots.append(entry + '_checked')
        for offset in (0, 4, 8, 12, 16, 232 if xor else 216):
            proof.append(f'example : RV32PairPrologue.check {entry}PC 0x40000 '
                         f'({entry}Bytes.modify {offset + 2} (· ^^^ 16)) {mode} = false := by decide +kernel')
            mutations += 1
        for start in (20, 132 if xor else 124):
            for offset in range(start, start + 68, 4):
                proof.append(f'example : checkImage {entry}PC ({entry}Bytes.modify {offset + 2} (· ^^^ 16)) '
                             f'{mode} = false := by decide +kernel')
                mutations += 1
    audited = ['LeanNative.RV32PairWindow.' + name for name in roots]
    audited.append('LeanNative.RV32PairSource.Recurrence.represents')
    audited.extend('LeanNative.RV32PairPrologue.' + name for name in ('finish', 'empty', 'nonempty', 'first_window'))
    proof.extend(['end LeanNative.RV32PairWindow', axiom_guard(audited)])
    subprocess.run([*lean, '--stdin'], env=env, input='\n'.join(proof), text=True, cwd=ROOT, check=True)
    if sha256(elf.read_bytes()).hexdigest() != digest:
        raise ValueError('ELF changed during replay')
    print(f'Paired arena ELF {digest}: four prologues and returns, eight arithmetic windows, {mutations} rejected mutations')


if __name__ == '__main__':
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32PairPrologue', 'LeanNative.Semantics.RV32PairSource', 'LeanNative.Proofs.AxiomCone',
                    'lean-native'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        replay(build(Path(directory)))
