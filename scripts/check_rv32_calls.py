"""Relink Lean modules and validate RV32 direct calls and nested stack frames."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, TOOLCHAIN, axiom_guard, extract_definitions, fresh_source, source_guard, symbol_name


NESTED = 'LeanNative.RV32Nested'
CALLS = 'LeanNative.RV32Calls'
KERNELS = 'LeanNative.RV32Kernels'
PAIRS = {'tagged': 'mix', 'adjusted': 'mix2'}
OUTER = {'bumped': 'tagged', 'lowered': 'adjusted'}
OUTPUT = ROOT / 'LeanNative/Proofs/RV32CallImages.lean'


def source(namespace):
    return 'LeanNative/Tests/' + namespace.split('.')[-1] + '.lean'


def link(directory, env, nested=False):
    (directory / 'build').mkdir()
    (directory / 'build/olean').symlink_to(directory / 'fresh')
    modules = []
    namespaces = [CALLS, KERNELS]
    if nested:
        namespaces.insert(0, NESTED)
    for namespace in namespaces:
        ir = directory / (namespace + '.ll')
        subprocess.run([ROOT / '.lake/build/bin/lean-native', 'emit-llvm', ROOT / source(namespace),
                        '--arch', 'riscv64', '-o', ir], cwd=directory, env=env, check=True)
        modules.append(ir)
    callers = [symbol_name(namespaces[0], name) for name in (OUTER if nested else PAIRS)]
    elf = directory / 'calls.elf'
    subprocess.run(['clang-18', '--target=riscv32-unknown-elf', '-march=rv32im', '-mabi=ilp32',
                    '-O2', '-ffunction-sections', '-nostdlib', '-fuse-ld=lld-18',
                    '-Wl,--gc-sections,-Ttext=0x20000,-e,' + callers[0],
                    *['-Wl,-u,' + symbol for symbol in callers[1:]], *modules, '-o', elf],
                   cwd=ROOT, check=True)
    return elf


def check_mutations(elf, lean, env, nested):
    report, = json.loads(subprocess.check_output([
        'llvm-readobj-18', '--elf-output-style=JSON', '--sections', '--symbols', elf]))
    text, = [row['Section'] for row in report['Sections'] if row['Section']['Name']['Name'] == '.text']
    original = elf.read_bytes()
    mutant = elf.with_name('mutant.elf')
    tests = 'RV32Nested' if nested else 'RV32Calls'
    proofs = ['import LeanNative.Semantics.RV32Call', f'import LeanNative.Tests.{tests}',
              'namespace LeanNative.RV32Call']
    groups = [(CALLS, PAIRS, KERNELS)]
    if nested:
        groups.append((NESTED, OUTER, CALLS))
    count = 0
    for namespace, pairs, targets in groups:
        for name, child in pairs.items():
            symbol, = [row['Symbol'] for row in report['Symbols']
                       if row['Symbol']['Name']['Name'] == symbol_name(namespace, name)]
            start = text['Offset'] + symbol['Value'] - text['Address']
            proofs.extend([f'namespace {name}', extract_definitions(elf, [child], targets)])
            for offset, mask in [(2, 16), (5, 2), (10, 32), (18, 64), (22, 16), (25, 128)]:
                changed = bytearray(original)
                changed[start + offset] ^= mask
                mutant.write_bytes(changed)
                proofs.extend([f'namespace mutation{offset}', extract_definitions(mutant, [name], namespace),
                               f'example : check {name}PC {name}Bytes {child}PC (adjustment {name}PC '
                               f'{name}Bytes) = false := by decide +kernel', f'end mutation{offset}'])
                count += 1
            changed = bytearray(original)
            changed[start + 14] ^= 16
            mutant.write_bytes(changed)
            proofs.extend(['namespace result', extract_definitions(mutant, [name], namespace),
                           wrong_result(namespace, name, targets, child, f'{name}Bytes'),
                           'end result', f'end {name}'])
            count += 1
    for leaf in dict.fromkeys(PAIRS.values()):
        symbol, = [row['Symbol'] for row in report['Symbols']
                   if row['Symbol']['Name']['Name'] == symbol_name(KERNELS, leaf)]
        changed = bytearray(original)
        start = text['Offset'] + symbol['Value'] - text['Address']
        changed[start + 6] ^= 16
        mutant.write_bytes(changed)
        proofs.extend([f'namespace {leaf}', extract_definitions(mutant, [leaf], KERNELS),
                       f'example : (RV32Leaf.run (RV32Scalar.image {leaf}PC {leaf}Bytes) 4 '
                       f'⟨{leaf}PC, fun reg => if reg = 10 then 8 else 0⟩).map (fun final => final.read 10) '
                       f'≠ some (_root_.{KERNELS}.{leaf} 8 0) := by decide +kernel',
                       f'end {leaf}'])
        count += 1
        malformed = bytearray(original)
        malformed[start] ^= 1
        mutant.write_bytes(malformed)
        try:
            extract_definitions(mutant, [leaf], KERNELS)
        except ValueError as error:
            if str(error) != f'invalid RV32 instruction bytes for {leaf}':
                raise
        else:
            raise ValueError(f'accepted compressed width in {leaf}')
    proofs.append('end LeanNative.RV32Call')
    subprocess.run([*lean, '--stdin'], env=env, input='\n'.join(proofs), text=True, cwd=ROOT, check=True)
    malformed = bytearray(original)
    malformed[36] = 8
    mutant.write_bytes(malformed)
    try:
        extract_definitions(mutant, list(PAIRS), CALLS)
    except ValueError as error:
        if str(error) != 'expected a linked little-endian RV32 soft-float ELF':
            raise
    else:
        raise ValueError('accepted RV32E call image')
    print(f'Kernel rejected {count} linked mutations; extractor rejected RV32E flags')


def pair_mutations(caller, leaf):
    return ''.join(
        f'example : RV32Call.checkPair {caller}PC ({caller}Bytes.modify {offset} (· ^^^ {mask})) '
        f'{leaf}PC {leaf}Bytes\n    (RV32Call.adjustment {caller}PC {caller}Bytes) = false '
        ':= by decide +kernel\n'
        for offset, mask in [(2, 0x10), (5, 0x02), (10, 0x20), (18, 0x40), (22, 0x10), (25, 0x80)])


def wrong_result(namespace, caller, targets, leaf, code):
    return f'''
theorem {caller}_wrong_result : ¬ ∀ left right, _root_.{namespace}.{caller} left right =
    _root_.{targets}.{leaf} left right + RV32Call.adjustment {caller}PC {code} := by
  intro same
  have wrong := same 0 0
  revert wrong
  decide +kernel

'''


def chain_proof(path):
    leaf = path[-1][1]
    entry = path[0][1]
    sections = ', '.join(f'({name}PC, {name}Bytes)' for _, name in path)
    proof = f'''def {entry}Sections : RV32Call.Sections := [{sections}]

theorem {entry}_correct : RV32Call.Nested {entry}PC {entry}Sections {len(path) - 1}
    _root_.{path[0][0]}.{entry} := by
  have {leaf}Chain := RV32Call.Chain.leaf {leaf}_placed
'''
    for (namespace, name), (callee_ns, callee) in reversed(list(zip(path, path[1:]))):
        proof += f'''  have {name}Chain := RV32Call.Chain.push (pc := {name}PC) (bytes := {name}Bytes)
    (fn := _root_.{namespace}.{name}) {callee}Chain (by decide +kernel) (by
      intro left right
      rw [_root_.{namespace}.{name}]
      try rw [UInt32.sub_eq_add_neg]
      apply congrArg (fun offset : UInt32 => _root_.{callee_ns}.{callee} left right + offset)
      decide +kernel)
'''
    return proof + f'''  apply RV32Call.nested_correct {entry}Chain
  · unfold RV32Call.Layout; decide +kernel
  · decide +kernel

'''


def verify(elf, lean, env, nested=False):
    snapshot = elf.read_bytes()
    groups = [(CALLS, PAIRS), (KERNELS, list(dict.fromkeys(PAIRS.values())))]
    if nested:
        groups.insert(0, (NESTED, OUTER))
    semantics, tests = ('RV32Nested', 'RV32Nested') if nested else ('RV32Call', 'RV32Calls')
    imports = (f'import LeanNative.Semantics.{semantics}\nimport LeanNative.Proofs.RV32ScalarTactic\n'
               f'import LeanNative.Tests.{tests}\n')
    guard = ''.join(source_guard(source(ns), ns, names) for ns, names in groups)
    scope = 'LeanNative.RV32NestedImages' if nested else 'LeanNative.RV32CallImages'
    body = f'\nnamespace {scope}\n\nopen RV32Scalar\n\n'
    for namespace, names in groups:
        body += f'namespace {namespace.split(".")[-1]}\n'
        body += extract_definitions(elf, names, namespace)
        body += f'\nexample : imageUsesRVC = false := by decide +kernel\nend {namespace.split(".")[-1]}\n\n'
    body += f'open {scope}.RV32Calls {scope}.RV32Kernels\n\n'
    if nested:
        body += f'open {scope}.RV32Nested\n\n'
    roots = []
    for leaf in dict.fromkeys(PAIRS.values()):
        roots.append(f'{scope}.{leaf}_placed')
        body += f'''theorem {leaf}_placed : Placed false {leaf}PC {leaf}Bytes _root_.{KERNELS}.{leaf} := by
  apply BoundedImplements.place
  · rv32_validate
  · unfold aligned; decide +kernel
  · decide +kernel
  · decide +kernel

'''
    for caller, leaf in PAIRS.items():
        body += f'''theorem {caller}_correct : RV32Call.Implements {caller}PC {caller}Bytes {leaf}PC {leaf}Bytes
    _root_.{CALLS}.{caller} := by
  apply RV32Call.validate {leaf}_placed
  · decide +kernel
  · intro left right
    rw [_root_.{CALLS}.{caller}]
    try rw [UInt32.sub_eq_add_neg]
    apply congrArg (fun offset : UInt32 => _root_.{KERNELS}.{leaf} left right + offset)
    decide +kernel

'''
        roots.append(f'{scope}.{caller}_correct')
        body += pair_mutations(caller, leaf)
        body += wrong_result(CALLS, caller, KERNELS, leaf, f'({caller}Bytes.modify 14 (· ^^^ 16))')
        roots.append(f'{scope}.{caller}_wrong_result')
    if nested:
        roots.extend(['LeanNative.RV32Call.Nested.firstExit', 'LeanNative.RV32Call.Nested.unique'])
        for name, caller in OUTER.items():
            body += chain_proof([(NESTED, name), (CALLS, caller), (KERNELS, PAIRS[caller])])
            body += pair_mutations(name, caller)
            body += wrong_result(NESTED, name, CALLS, caller, f'({name}Bytes.modify 14 (· ^^^ 16))')
            roots.append(f'{scope}.{name}_wrong_result')
            roots.append(f'{scope}.{name}_correct')
    body += f'end {scope}\n'
    audit = axiom_guard(roots)
    result = subprocess.run([*lean, '--stdin'],
                            input='import LeanNative.Proofs.AxiomCone\n' + imports + guard + body + audit,
                            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE)
    print(result.stdout, end='')
    result.check_returncode()
    if snapshot != elf.read_bytes():
        raise ValueError('ELF changed during proof generation')
    print('ELF SHA256', sha256(snapshot).hexdigest())
    return imports + body


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--no-build', action='store_true')
    parser.add_argument('--nested', action='store_true')
    parser.add_argument('--mutations', action='store_true')
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.nested:
        OUTPUT = OUTPUT.with_name('RV32NestedImages.lean')
    if not args.no_build:
        subprocess.run(['lake', 'build', 'LeanNative.Proofs.AxiomCone', 'LeanNative.Semantics.RV32Nested', 'LeanNative.Proofs.RV32ScalarTactic',
                        'lean-native'], cwd=ROOT, env=dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN), check=True)
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp).resolve()
        lean, env = fresh_source(directory, source(NESTED if args.nested else CALLS), ROOT)
        elf = link(directory, env, args.nested)
        generated = verify(elf, lean, env, args.nested)
        if args.mutations:
            check_mutations(elf, lean, env, args.nested)
        if args.write:
            OUTPUT.write_text(generated)
        elif OUTPUT.read_text() != generated:
            raise SystemExit('linked call images differ from the committed fixture')
