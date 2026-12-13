"""Mutate the linked kernel ELF; reject unrelated tool failures."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from check_rv32_scalar import NAMES, NAMESPACE, ROOT, symbol_name


COMPACT_NAMESPACE = 'LeanNative.RV32Compact'
COMPACT = ('--source', 'LeanNative/Tests/RV32Compact.lean', '--namespace', COMPACT_NAMESPACE,
           'tag', 'page', 'nibble', 'alignDown', 'second', 'shift', 'subtract', 'twice')


def mutations(elf, compact=False):
    data = elf.read_bytes()
    report, = json.loads(subprocess.check_output([
        'llvm-readobj-18', '--elf-output-style=JSON', '--sections', '--symbols', elf,
    ]))
    sections = {row['Section']['Name']['Name']: row['Section'] for row in report['Sections']}
    text, table = sections['.text'], sections['.symtab']
    symbols = [row['Symbol'] for row in report['Symbols']]

    def locate(name):
        index, = [index for index, symbol in enumerate(symbols)
                  if symbol['Name']['Name'] == symbol_name(COMPACT_NAMESPACE if compact else NAMESPACE, name)]
        offset = text['Offset'] + symbols[index]['Value'] - text['Address']
        return offset, table['Offset'] + index * table['EntrySize']

    def patch(*changes):
        result = bytearray(data)
        for offset, expected, replacement in changes:
            if struct.unpack_from('<I', data, offset)[0] != expected:
                raise ValueError(f'unexpected fixture word at {offset:#x}')
            struct.pack_into('<I', result, offset, replacement)
        return result

    if compact:
        for name, old, new in [('tag', 0x4545, 0x4549), ('page', 0x650d, 0x6511),
                               ('nibble', 0x893d, 0x8939), ('alignDown', 0x9941, 0x8941),
                               ('subtract', 0x156d, 0x1571)]:
            address, _ = locate(name)
            expected = 'unsolved goals' if name in ('nibble', 'alignDown') else 'differs at zero inputs'
            yield name + ' immediate', patch((address, 0x80820000 | old, 0x80820000 | new)), expected
        tag, _ = locate('tag')
        yield 'compressed write to s0', patch((tag, 0x80824545, 0x80824445)), 'unsupported RV32 leaf'
        yield 'compressed wrong return', patch((tag, 0x80824545, 0x81024545)), 'unsupported RV32 leaf'
        yield 'RVC disabled', patch((36, 1, 0)), 'invalid RV32 instruction bytes'
        return

    product, entry = locate('product')
    mix, _ = locate('mix')
    minimum, _ = locate('minimum')
    mixed, _ = locate('mixedMax')
    reorder, _ = locate('reorder')
    loop, loop_entry = locate('foldDown')
    seed, _ = locate('seededFold')
    masked, _ = locate('boundedHash')
    yield 'wrong count mask', patch((masked, 0x0ff5f593, 0x07f5f593)), 'case init'
    if struct.unpack_from('<I', data, 36)[0] == 1:
        yield 'compressed seed changed', patch((seed, 0xc5890545, 0xc5890549)), 'case init'
        yield 'compressed preheader clobbers s0', patch((seed, 0xc5890545, 0xc5890445)), 'invalid loop preheader'
        yield 'compressed guard removed', patch((seed, 0xc5890545, 0x05050545)), 'recursive wrapper requires'
        invalid = 'invalid loop layout'
        yield 'compressed loop trailing instruction', patch((loop_entry + 8, 12, 14)), invalid
        yield 'compressed guard skips return', patch((loop, 0x8d2dc589, 0x8d2dc591)), invalid
        yield 'compressed wrong back edge', patch((loop + 8, 0x8082fded, 0x8082fde5)), invalid
        yield 'compressed wrong return', patch((loop + 8, 0x8082fded, 0x8102fded)), invalid
        yield 'compressed increment', patch((loop + 4, 0x051d15fd, 0x051d0585)), 'loop counter does not decrement'
        yield 'compressed wrong update', patch((loop + 4, 0x051d15fd, 0x052115fd)), 'case recurrence.e_acc'
        return
    yield 'seed changed', patch((seed, 0x01150513, 0x01250513)), 'case init'
    yield 'preheader clobbers s0', patch((seed, 0x01150513, 0x01150413)), 'invalid loop preheader'
    yield 'preheader guard removed', patch((seed + 4, 0x00058a63, 0x293)), 'recursive wrapper requires'
    yield 'loop guard skips return', patch((loop, 0x00058a63, 0x00058c63)), 'invalid loop layout'
    yield 'loop trailing instruction', patch((loop_entry + 8, 24, 28)), 'invalid loop layout'
    hashed, _ = locate('hashDown')
    yield 'hash loop dropped', patch((hashed, 0x00058a63, 0x293),
                                     (hashed + 16, 0xfe059ae3, 0x293)), 'recursive source requires a validated loop'
    yield 'fold reduced to one branch', patch((loop, 0x00058a63, 0x00b07863),
                                              (loop + 16, 0xfe059ae3, 0x8067),
                                              (loop_entry + 8, 24, 20)), 'recursive source requires a validated loop'
    yield 'loop back edge skips XOR', patch((loop + 16, 0xfe059ae3, 0xfe059ce3)), 'invalid loop layout'
    yield 'counter increments', patch((loop + 8, 0xfff58593, 0x00158593)), 'loop counter does not decrement'
    yield 'incorrect recurrence', patch((loop + 12, 0x00750513, 0x00850513)), 'case recurrence.e_acc'
    invalid = 'unsupported RV32 leaf or ABI violation'
    yield 'wrong multiply operand', patch((product, 0x02a58533, 0x02a50533)), 'unsolved goals'
    yield 'wrong reassociated constant', patch((reorder + 4, 0x01150513, 0x01250513)), 'differs at zero inputs'
    yield 'jump replacing return', patch((product + 4, 0x8067, 0x6f)), invalid
    yield 'reversed branch', patch((minimum, 0x00b56463, 0x00b57463)), 'omega could not prove'
    yield 'out-of-image target', patch((minimum, 0x00b56463, 0x00b56863)), 'unsupported branch'
    yield 'clobber s0, preserve result', patch(
        (mix, 0x00a5c5b3, 0x00a5c433), (mix + 4, 0x00759593, 0x00741593)), invalid
    yield 'extent past return', patch((entry + 8, 8, 12)), invalid
    info, = struct.unpack_from('<I', data, entry + 12)
    if info & 0xffff != 0x12:
        raise ValueError('expected a standard global function')
    for label, change in [('local', 0x10), ('weak', 0x30), ('variant calling convention', 0x8000)]:
        yield label, patch((entry + 12, info, info ^ change)), 'invalid .text function product'
    yield 'prefix clobbers s0', patch((mixed, 0x00050613, 0x00050413)), 'prefix ABI violation'
    phoff, = struct.unpack_from('<I', data, 28)
    stride, count = struct.unpack_from('<HH', data, 42)
    loads = []
    for index in range(count):
        header = phoff + index * stride
        kind, start, address, _, size = struct.unpack_from('<5I', data, header)
        if kind == 1:
            loads.append(header)
        if kind == 0x6474e551:
            yield 'executable stack', patch((header + 24, 6, 7)), 'executable stack in static image'
        if kind == 1 and start <= product < start + size:
            yield 'physical mapping', patch((header + 12, address, address + 4)), \
                'invalid static load range'
    _, code, other = loads
    _, offset, base, _, length, memory, flags, alignment = struct.unpack_from('<8I', data, other)
    assert base == text['Address'] + text['Size'] + 4096
    invalid = 'invalid static load range'
    yield 'unrelated wrap', patch((other + 20, memory, 0xffffffff)), invalid
    yield 'file exceeds memory', patch((other + 20, memory, 0)), invalid
    yield 'empty mapping', patch((other + 16, length, 0), (other + 20, memory, 0)), invalid
    yield 'large alignment alias', patch((other + 28, alignment, 65536)), 'overlapping or unordered'
    yield 'truncated load', patch((other + 4, offset, len(data))), invalid
    yield 'writable executable', patch((other + 24, flags, 7)), invalid
    yield 'bad alignment', patch((other + 28, alignment, 3)), 'invalid load alignment'
    yield 'same-page alias', patch((other + 8, base, base - 4096),
                                   (other + 12, base, base - 4096)), 'overlapping or unordered'
    yield 'dynamic header', patch((other, 1, 2)), 'unsupported program header'
    yield 'non-executable text', patch((code + 24, 5, 4)), 'not uniquely file-backed'


def check(elf, label, expected=None, *, compact=False):
    result = subprocess.run([
        sys.executable, ROOT / 'scripts/check_rv32_scalar.py', '--linked-elf', elf,
        *(COMPACT if compact else NAMES),
    ], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    passed = result.returncode == 0 if expected is None else (
        result.returncode == 1 and expected in result.stdout and 'timeout' not in result.stdout
        and 'maximum recursion depth' not in result.stdout)
    if not passed:
        raise SystemExit(f'{label}: expected {expected or "success"}, got {result.returncode}\n{result.stdout}')
    print(f'PASS: {label}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    parser.add_argument('--compact', action='store_true')
    args = parser.parse_args()
    check(args.elf, 'positive baseline', compact=args.compact)
    with tempfile.TemporaryDirectory() as directory:
        mutant = Path(directory) / 'mutant.elf'
        for label, image, expected in mutations(args.elf, args.compact):
            mutant.write_bytes(image)
            check(mutant, label, expected, compact=args.compact)
