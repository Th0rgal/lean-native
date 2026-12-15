"""Check production conditional kernels and refute reversed equality branches."""

from hashlib import sha256
from pathlib import Path
import tempfile

from check_rv32_scalar import ROOT, axiom_guard, extract, generate, verify


SOURCE = 'LeanNative/Tests/RV32Conditional.lean'
NAMESPACE = 'LeanNative.RV32Conditional'
NAMES = ['condReorder', 'condRotate', 'equalGuard', 'nonzeroGuard']


def reversed_guard(name, mask, expression):
    return f'''
def {name}Reversed (x y : UInt32) : UInt32 := {expression}

theorem {name}_reject : ¬ FirstExit imageUsesRVC {name}PC
    ({name}Bytes.modify 1 (· ^^^ {mask})) {name} := by
  intro claimed
  have actual : BoundedImplements {name}PC ({name}Bytes.modify 1 (· ^^^ {mask}))
      {name}Reversed := by rv32_validate
  have placed := actual.place (compressed := imageUsesRVC) (by unfold aligned; decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have same := claimed.unique placed.firstExit placed.witness (link := 0x400)
    (by unfold aligned; decide +kernel) (by decide +kernel)
  exact (by decide +kernel : {name} 0 0 ≠ {name}Reversed 0 0) (congrFun (congrFun same 0) 0)
'''


def check(march):
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        directory = Path(temp)
        generate(directory, NAMES, SOURCE, NAMESPACE, march)
        elf = directory / 'kernels.elf'
        snapshot = elf.read_bytes()
        images = extract(elf, NAMES, 'LeanNative.Tests.RV32Conditional', NAMESPACE)
        images += f'namespace {NAMESPACE}\nopen LeanNative.RV32Scalar\n'
        images += reversed_guard('equalGuard', 16, 'if x = y then x ^^^ y else (x + 17) + y')
        images += reversed_guard('nonzeroGuard', 32 if march == 'rv32imc' else 16,
                                 'if y ≠ 0 then x ^^^ 7 else (x + 17) + y')
        images += f'end {NAMESPACE}\n'
        images += axiom_guard(f'{NAMESPACE}.{name}_reject' for name in ('equalGuard', 'nonzeroGuard'))
        verify(directory, SOURCE, NAMESPACE, NAMES, images, ROOT)
        if snapshot != elf.read_bytes():
            raise ValueError('ELF changed during proof generation')
        print(march, sha256(snapshot).hexdigest())


if __name__ == '__main__':
    for architecture in ('rv32im', 'rv32imc'):
        check(architecture)
