"""Rebuild and validate RV32 register-only crypto word primitives."""

from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, axiom_guard, extract, fresh_source, generate, source_guard


SOURCE = 'LeanNative/Tests/RV32CryptoWords.lean'
NAMESPACE = 'LeanNative.CryptoWords'
ARITIES = dict(choose=3, majority=3, chi=3, bigSigma1=1, roundSum=5, parity=5, sumEight=8)
DIGEST = 'c4cfc074c5b89669b00869cc7fbacf62c4d1fec840af9f73c016a41bba11a4b9'


def replay(directory):
    names = list(ARITIES)
    generate(directory, names, SOURCE, NAMESPACE)
    elf = directory / 'kernels.elf'
    snapshot = elf.read_bytes()
    digest = sha256(snapshot).hexdigest()
    if digest != DIGEST:
        raise ValueError(f'unexpected RV32 word ELF {digest}')
    lean, env = fresh_source(directory, SOURCE, ROOT)
    proof = 'import LeanNative.Proofs.AxiomCone\nimport LeanNative.Proofs.RV32Words\n'
    proof += extract(elf, names, 'LeanNative.Tests.RV32CryptoWords', NAMESPACE)
    proof += source_guard(SOURCE, NAMESPACE, names)
    proof += f'namespace {NAMESPACE}\nopen LeanNative.RV32Words LeanNative.RV32Scalar\n'
    for name, count in ARITIES.items():
        args = ' '.join(f'(regs {index})' for index in range(10, 10 + count))
        proof += f'''
theorem {name}_validated : Validated imageUsesRVC {name}PC {name}Bytes {count} {name} := by rv32_words
theorem {name}_exit : FirstExitResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := {name}_validated.firstExit
'''
    proof += '''
def wrongBytes := sumEightBytes.set 26 0x05
def duplicated (first second third fourth fifth sixth seventh _eighth : UInt32) : UInt32 :=
  first + second + third + fourth + fifth + sixth + seventh + seventh

theorem wrong_result : Validated imageUsesRVC sumEightPC wrongBytes 8 duplicated := by rv32_words

theorem wrong_register : ¬ Validated imageUsesRVC sumEightPC wrongBytes 8 sumEight := by
  intro claimed
  let regs : RV32Leaf.Reg → UInt32 := fun reg => if reg = 17 then 1 else 0
  have same := FirstExitResult.agree claimed.firstExit wrong_result.firstExit wrong_result.witness
    regs (by unfold aligned; decide +kernel) (by decide +kernel)
  exact absurd same (by decide +kernel)

theorem trailing_bytes : inferImage chiPC (chiBytes ++ [0x67, 0x80, 0, 0]) = none := by decide +kernel

theorem excess_arity (fn : WordFn 9) : ¬ Validated imageUsesRVC sumEightPC sumEightBytes 9 fn := by
  intro claimed
  exact (by decide : ¬ (9 ≤ 8)) claimed.supported.2
'''
    proof += f'end {NAMESPACE}\n'
    roots = [f'{name}_{suffix}' for name in names for suffix in ('validated', 'exit')]
    roots.extend(['wrong_result', 'wrong_register', 'trailing_bytes', 'excess_arity'])
    proof += axiom_guard(f'{NAMESPACE}.{root}' for root in roots)
    subprocess.run([*lean, '--stdin'], input=proof, text=True, cwd=ROOT, env=env, check=True)
    if elf.read_bytes() != snapshot:
        raise ValueError('ELF changed during proof generation')
    print(f'Validated {len(names)} word functions: {digest}')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as scratch:
        replay(Path(scratch))
