"""Replay source-to-return proofs for paired-register checked-arena kernels."""

from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, axiom_guard, extract_definitions, fresh_source, source_guard, symbol_name


SOURCE = 'LeanNative/Tests/RV32PairArena.lean'
ENTRIES = ('copy___redArg', 'xorBytes___redArg', 'copy', 'xorBytes')
DIGEST = 'a55a6ebfb128e23cb7cede7b7d0f033f8c9cbed45ca9b67b89d08e57b9ca0f22'

WITNESSES = '''
def observe (pc : UInt32) (bytes : List UInt8) (fuel : Nat) : Option (UInt32 × UInt8 × UInt8 × UInt8) :=
  let regs : Reg → UInt32 := fun reg => if reg = 10 then 0x40000 else if reg = 1 then 0x8001
    else if reg = 13 then 1 else if reg = 15 then 2 else 0
  let data : Bytes := fun address => if address = 0x40000 then 1 else if address = 0x40001 then 2 else 3
  (RV32Permissions.run (image pc bytes) (fun address => decide (0x40000 ≤ address ∧ address ≤ 0x40002))
    (fun address => decide (address = 0x40000 ∨ address = 0x40001)) fuel ⟨⟨pc, regs⟩, data⟩).map
    (fun out => (out.cpu.pc, out.data 0x40000, out.data 0x40001, out.data 0x40002))

theorem descending_overlap : observe copyPC copyBytes 55 = some (0x8000, 3, 3, 3) := by decide +kernel

theorem xor_required :
    let correct := fun bytes => observe xorBytesPC bytes 59 = some (0x8000, 0, 1, 3)
    let mutant := xorBytesBytes.modify 113 (· ^^^ 32)
    correct xorBytesBytes ∧ ¬correct mutant ∧ observe xorBytesPC mutant 59 = some (0x8000, 2, 3, 3) := by
  decide +kernel
'''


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
    proof = ['import LeanNative.Tests.RV32PairArena', 'import LeanNative.Semantics.RV32PairKernel',
             'import LeanNative.Proofs.AxiomCone', source_guard(SOURCE, 'Arena', ['copy', 'xorBytes']),
             'namespace LeanNative.RV32PairWindow', 'open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers',
             extract_definitions(elf, ENTRIES, 'Arena')]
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
        name = entry.split('___')[0]
        proof.append(f'''theorem {entry}_checked : RV32PairIteration.validate {entry}PC 0x40000 {entry}Bytes {mode} = true := by
  decide +kernel
theorem {entry}_mapped : Loaded (image {entry}PC {entry}Bytes) {entry}PC {entry}Bytes :=
  image_loaded (by decide +kernel)
theorem {entry}_linked {{fetch : Fetch}} (loaded : Loaded fetch {entry}PC {entry}Bytes)
    {{regs : Reg → UInt32}} {{data : Bytes}} {{arena : ByteArray}} (initial : Represents data 0x40000 arena)
    (dst src count : USize) (size hd hs)
    (cursor : RV32PairIteration.Cursor regs 0x40000 dst.toNat src.toNat count.toNat)
    {{read write : Writable}} (access : RV32WriteLoop.Access {mode} read write
      (addr 0x40000 dst.toNat) (addr 0x40000 src.toNat) count.toNat) :
    ∃ final : Machine, RV32Permissions.run fetch read write (RV32PairIteration.total {mode} count.toNat)
      ⟨⟨{entry}PC, regs⟩, data⟩ = some final ∧ final.cpu.pc = regs 1 &&& 0xfffffffe ∧
      final.cpu.read 10 = 0x40000 ∧ RV32PairIteration.Frame regs final.cpu.regs ∧
      Represents final.data 0x40000 (Arena.{name} arena dst src count size hd hs) ∧
      (∀ address, (∀ index < count.toNat, address ≠ addr 0x40000 (dst.toNat + index)) → final.data address = data address) ∧
      (CodeBacked fetch write data → CodeBacked fetch write final.data) := by
  obtain ⟨out, ran, link, result, saved, represented, _, frame, backed⟩ :=
    RV32PairIteration.linked {name}_source {entry}_checked loaded initial dst src count size hd hs cursor access
  exact ⟨out, ran, link, result, saved, represented, frame, backed⟩''')
        roots.extend(entry + suffix for suffix in ('_checked', '_mapped', '_linked'))
        for start, stop, steady in [(88, 132 if xor else 124, 'false'),
                                    (200 if xor else 192, 232 if xor else 216, 'true')]:
            for offset in range(start, stop, 4):
                proof.append(f'example : RV32PairIteration.bodyCheck (image {entry}PC '
                             f'({entry}Bytes.modify {offset + 2} (· ^^^ 16))) {entry}PC 0x40000 '
                             f'{mode} {steady} = false := by decide +kernel')
                mutations += 1
        for offset in (0, 4, 8, 12, 16, 232 if xor else 216):
            proof.append(f'example : RV32PairPrologue.check {entry}PC 0x40000 '
                         f'({entry}Bytes.modify {offset + 2} (· ^^^ 16)) {mode} = false := by decide +kernel')
            mutations += 1
        for start in (20, 132 if xor else 124):
            for offset in range(start, start + 68, 4):
                proof.append(f'example : checkImage {entry}PC ({entry}Bytes.modify {offset + 2} (· ^^^ 16)) '
                             f'{mode} = false := by decide +kernel')
                mutations += 1
    proof.append(WITNESSES)
    roots.extend(['descending_overlap', 'xor_required'])
    audited = ['LeanNative.RV32PairWindow.' + name for name in roots]
    audited.append('LeanNative.RV32PairSource.Recurrence.represents')
    audited.extend('LeanNative.RV32PairPrologue.' + name for name in ('finish', 'empty', 'nonempty', 'first_window'))
    proof.extend(['end LeanNative.RV32PairWindow', axiom_guard(audited)])
    subprocess.run([*lean, '--stdin'], env=env, input='\n'.join(proof), text=True, cwd=ROOT, check=True)
    if sha256(elf.read_bytes()).hexdigest() != digest:
        raise ValueError('ELF changed during replay')
    print(f'Paired arena ELF {digest}: four source-to-return proofs, {mutations} rejected mutations')


if __name__ == '__main__':
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32PairKernel', 'LeanNative.Proofs.AxiomCone',
                    'lean-native'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        replay(build(Path(directory)))
