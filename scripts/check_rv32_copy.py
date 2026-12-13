"""Check actual linked fixed-buffer copy fixtures against the RV32 memory contract."""

from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, extract, symbol_name


def check(length, directory):
    namespace = 'CopyFixture'
    name = f'copy{length}'
    symbol = symbol_name(namespace, name)
    code = f'void {symbol}(unsigned char *dst, const unsigned char *src) {{\n'
    code += ''.join(f'dst[{index}] = src[{index}];\n' for index in range(length)) + '}\n'
    elf = directory / f'{name}.elf'
    subprocess.run(['clang-18', '--target=riscv32-unknown-elf', '-march=rv32im', '-mabi=ilp32',
                    '-O2', '-nostdlib', '-fuse-ld=lld-18', f'-Wl,-e,{symbol},-Ttext=0x20000',
                    '-x', 'c', '-', '-o', elf], input=code, text=True, check=True)
    snapshot = elf.read_bytes()
    images = extract(elf, [name], 'LeanNative.Semantics.RV32CopyRange', namespace)
    proof = images + f'''
namespace {namespace}
open LeanNative LeanNative.RV32CopyRange LeanNative.RV32Scalar
example : imageUsesRVC = false ∧ {name}Bytes.length = 8 * {length} + 4 := by decide +kernel
theorem {name}_correct (regs : RV32Leaf.Reg → UInt32) (data : RV32Memory.Bytes)
    (readable writable : RV32Memory.Writable) (bounds : Bounds (regs 11) (regs 10) {length})
    (access : ∀ index, index < {length} → readable (addr (regs 11) index) = true ∧
      writable (addr (regs 10) index) = true) :
    ∃ final : RV32Memory.Machine,
      RV32Permissions.run (image {name}PC {name}Bytes) readable writable ({length} * 2 + 1)
        ⟨⟨{name}PC, regs⟩, data⟩ = some final ∧
      final.cpu.pc = regs 1 &&& 0xfffffffe ∧ final.cpu.read 10 = regs 10 ∧
      (∀ reg, temporary reg = false → final.cpu.read reg = (RV32Leaf.State.mk {name}PC regs).read reg) ∧
      Prefix data final.data (regs 11) (regs 10) {length} ∧
      (CodeBacked (image {name}PC {name}Bytes) writable data →
        CodeBacked (image {name}PC {name}Bytes) writable final.data) := by
  have checked : checkCopy (image {name}PC {name}Bytes) {name}PC {length} = true := by decide +kernel
  obtain ⟨final, ran, link, dst, saved, copied⟩ :=
    copy_separate (start := ⟨⟨{name}PC, regs⟩, data⟩) checked bounds access
  exact ⟨final, ran, link, dst, saved, copied, fun backed =>
    code_preserved (start := ⟨⟨{name}PC, regs⟩, data⟩) checked bounds access backed ran⟩
#print axioms {name}_correct
end {namespace}
'''
    report = subprocess.run(['lean', '-j2', '-DwarningAsError=true', '--stdin'], input=proof,
                            text=True, cwd=ROOT, stdout=subprocess.PIPE)
    print(name, sha256(snapshot).hexdigest(), report.stdout, flush=True)
    report.check_returncode()
    expected = f"'{namespace}.{name}_correct' depends on axioms: [propext, Quot.sound]"
    if expected not in report.stdout.splitlines() or elf.read_bytes() != snapshot:
        raise ValueError('copy audit or snapshot mismatch')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        for size in (1, 2, 4, 8):
            check(size, Path(temp))
