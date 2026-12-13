"""Relink two Lean modules and validate RV32 direct calls and stack frames."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, extract_definitions, fresh_source, source_guard, symbol_name


CALLS = 'LeanNative.RV32Calls'
KERNELS = 'LeanNative.RV32Kernels'
PAIRS = {'tagged': 'mix', 'adjusted': 'mix2'}
OUTPUT = ROOT / 'LeanNative/Proofs/RV32CallImages.lean'


def source(namespace):
    return 'LeanNative/Tests/' + namespace.split('.')[-1] + '.lean'


def link(directory):
    modules = []
    for namespace in (CALLS, KERNELS):
        ir = directory / (namespace + '.ll')
        subprocess.run(['lake', 'env', ROOT / '.lake/build/bin/lean-native', 'emit-llvm',
                        source(namespace), '--arch', 'riscv64', '-o', ir], cwd=ROOT, check=True)
        modules.append(ir)
    callers = [symbol_name(CALLS, name) for name in PAIRS]
    aliases = [f'-Wl,--defsym=lp_lean_x2dnative_{symbol[2:]}={symbol}'
               for symbol in (symbol_name(KERNELS, name) for name in PAIRS.values())]
    elf = directory / 'calls.elf'
    subprocess.run(['clang-18', '--target=riscv32-unknown-elf', '-march=rv32im', '-mabi=ilp32',
                    '-O2', '-ffunction-sections', '-nostdlib', '-fuse-ld=lld-18',
                    '-Wl,--gc-sections,-Ttext=0x20000,-e,' + callers[0],
                    *['-Wl,-u,' + symbol for symbol in callers[1:]], *aliases, *modules, '-o', elf],
                   cwd=ROOT, check=True)
    return elf


def verify(elf):
    snapshot = elf.read_bytes()
    lean, env = fresh_source(elf.parent, source(CALLS), ROOT)
    imports = ('import LeanNative.Semantics.RV32Call\nimport LeanNative.Proofs.RV32ScalarTactic\n'
               'import LeanNative.Tests.RV32Calls\n')
    guard = source_guard(source(CALLS), CALLS, PAIRS) + source_guard(source(KERNELS), KERNELS, PAIRS.values())
    body = '\nnamespace LeanNative.RV32CallImages\n\nopen RV32Scalar\n\n'
    for namespace, names in [(CALLS, PAIRS), (KERNELS, PAIRS.values())]:
        body += f'namespace {namespace.split(".")[-1]}\n'
        body += extract_definitions(elf, names, namespace)
        body += f'\nexample : imageUsesRVC = false := by decide +kernel\nend {namespace.split(".")[-1]}\n\n'
    body += 'open LeanNative.RV32CallImages.RV32Calls LeanNative.RV32CallImages.RV32Kernels\n\n'
    roots = []
    for caller, leaf in PAIRS.items():
        body += f'''theorem {leaf}_placed : Placed false {leaf}PC {leaf}Bytes _root_.{KERNELS}.{leaf} := by
  apply BoundedImplements.place
  · rv32_validate
  · unfold aligned; decide +kernel
  · decide +kernel
  · decide +kernel

theorem {caller}_correct : RV32Call.Implements {caller}PC {caller}Bytes {leaf}PC {leaf}Bytes
    _root_.{CALLS}.{caller} := by
  apply RV32Call.validate {leaf}_placed
  · decide +kernel
  · intro left right
    rw [_root_.{CALLS}.{caller}]
    try rw [UInt32.sub_eq_add_neg]
    apply congrArg (fun offset : UInt32 => _root_.{KERNELS}.{leaf} left right + offset)
    decide +kernel

'''
        roots.append(f'LeanNative.RV32CallImages.{caller}_correct')
        for offset, mask in [(2, 0x10), (5, 0x02), (10, 0x20), (18, 0x40), (22, 0x10), (25, 0x80)]:
            body += (f'example : RV32Call.checkPair {caller}PC ({caller}Bytes.modify {offset} (· ^^^ {mask})) '
                     f'{leaf}PC {leaf}Bytes\n    (RV32Call.adjustment {caller}PC {caller}Bytes) = false '
                     ':= by decide +kernel\n')
        body += f'''
theorem {caller}_wrong_result : ¬ ∀ left right, _root_.{CALLS}.{caller} left right =
    _root_.{KERNELS}.{leaf} left right + RV32Call.adjustment {caller}PC ({caller}Bytes.modify 14 (· ^^^ 16)) := by
  intro same
  have wrong := same 0 0
  revert wrong
  decide +kernel

'''
    body += 'end LeanNative.RV32CallImages\n'
    audit = ''.join(f'#print axioms {root}\n' for root in roots)
    result = subprocess.run([*lean, '--stdin'], input=imports + guard + body + audit,
                            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE)
    print(result.stdout, end='')
    result.check_returncode()
    for root in roots:
        if f"'{root}' depends on axioms: [propext, Quot.sound]" not in result.stdout.splitlines():
            raise ValueError(f'call audit mismatch: {root}')
    if snapshot != elf.read_bytes():
        raise ValueError('ELF changed during proof generation')
    print('ELF SHA256', sha256(snapshot).hexdigest())
    return imports + body


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--no-build', action='store_true')
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if not args.no_build:
        subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32Call', 'LeanNative.Proofs.RV32ScalarTactic',
                        'LeanNative.Tests.RV32Calls', 'lean-native'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as temp:
        generated = verify(link(Path(temp)))
        if args.write:
            OUTPUT.write_text(generated)
        elif OUTPUT.read_text() != generated:
            raise SystemExit('linked call images differ from the committed fixture')
