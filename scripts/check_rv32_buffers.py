"""Translate Lean ByteArray kernels under a flat-buffer ABI and check their linked bytes."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, extract, symbol_name


SOURCE = 'LeanNative/Tests/RV32Buffers.lean'
NAMESPACE = 'LeanNative.RV32Buffers'
KERNELS = {'copyOne': 1, 'copyTwo': 2, 'copyFour': 4}
OUTPUT = ROOT / 'LeanNative/Proofs/RV32BufferImages.lean'


def build(directory):
    ir, elf = directory / 'buffers.ll', directory / 'buffers.elf'
    subprocess.run([ROOT / '.lake/build/bin/lean-native', 'emit-llvm', SOURCE,
                    '--arch', 'riscv64', '-o', ir], cwd=ROOT, check=True)
    names = [symbol_name(NAMESPACE, name) for name in KERNELS]
    subprocess.run(['clang-18', '--target=riscv32-unknown-elf', '-march=rv32im', '-mabi=ilp32',
                    '-O2', '-flto', '-ffunction-sections', '-nostdlib', '-fuse-ld=lld-18',
                    '-Wl,--gc-sections,-Ttext=0x20000,-e,' + names[0],
                    *['-Wl,-u,' + symbol for symbol in names[1:]], ir,
                    ROOT / 'scripts/rv32_flat_buffers.ll', '-o', elf], check=True)
    return elf


def verify(elf):
    snapshot = elf.read_bytes()
    print('ELF SHA256', sha256(snapshot).hexdigest(), flush=True)
    proof = extract(elf, KERNELS, 'LeanNative.Proofs.RV32Buffers', NAMESPACE)
    proof += f'\nnamespace {NAMESPACE}\n\nexample : imageUsesRVC = false := by decide +kernel\n\n'
    audit = ''
    for name, length in KERNELS.items():
        proof += (f'theorem {name}_correct : Implements {name}PC {name}Bytes {length - 1} {name} := by\n'
                  f'  rv32_buffer {name}\n\n')
        audit += f'#print axioms {NAMESPACE}.{name}_correct\n'
    proof += f'end {NAMESPACE}\n'
    result = subprocess.run(['lean', '-j2', '-DwarningAsError=true', '--stdin'], input=proof + audit,
                            text=True, cwd=ROOT, stdout=subprocess.PIPE)
    print(result.stdout, end='')
    result.check_returncode()
    for name in KERNELS:
        expected = f"'{NAMESPACE}.{name}_correct' depends on axioms: [propext, Quot.sound]"
        if expected not in result.stdout.splitlines():
            raise ValueError(f'unexpected axiom report for {name}')
    if elf.read_bytes() != snapshot:
        raise ValueError('ELF changed during proof generation')
    return proof


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    subprocess.run(['lake', 'build', 'LeanNative.Proofs.RV32Buffers', 'lean-native'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as temp:
        generated = verify(build(Path(temp)))
        if args.write:
            OUTPUT.write_text(generated)
        elif OUTPUT.read_text() != generated:
            raise SystemExit('linked buffer images differ from the committed fixture')
