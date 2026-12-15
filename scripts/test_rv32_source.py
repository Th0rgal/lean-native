"""Exercise the declaration guard and full scalar verification with fresh project imports."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import os
import subprocess
import tempfile

from check_rv32_scalar import ROOT, TOOLCHAIN, axiom_guard, fresh_source, source_guard, verify


def verify_mix(project):
    images = '''import Example.Kernel
namespace Example
def imageUsesRVC : Bool := false
def mixPC : UInt32 := 0x20000
def mixBytes : List UInt8 := [0x33, 0x05, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]
end Example
'''
    with tempfile.TemporaryDirectory() as work:
        verify(Path(work), 'Example/Kernel.lean', 'Example', ['mix'], images, project)


def check(project, definitions, body, expected=None):
    (project / 'Example/Defs.lean').write_text(definitions)
    source = 'Example/Kernel.lean'
    (project / 'Example/Mid.lean').write_text('import Example.Defs\n')
    (project / source).write_text('import Example.Mid\n' + body)
    with tempfile.TemporaryDirectory() as work:
        lean, env = fresh_source(Path(work), source, project)
        proof = 'import Lean\nimport Example.Kernel\n' + source_guard(source, 'Example', ['mix'])
        proof += 'example : _root_.Example.mix 7 3 = 10 := by decide +kernel\n'
        result = subprocess.run([*lean, '--stdin'], env=env, cwd=ROOT, input=proof, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
        if expected is None:
            result.check_returncode()
        elif result.returncode != 1 or expected not in result.stdout:
            raise RuntimeError(result.stdout)


if __name__ == '__main__':
    probe = 'import LeanNative.Proofs.AxiomCone\ndef choiceProbe : Nat := Classical.choice (inferInstance : Nonempty Nat)\n'
    rejection = subprocess.run(['lake', 'env', 'lean', '-j2', '--stdin'], input=probe + axiom_guard(['choiceProbe']),
                               text=True, cwd=ROOT, env=dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN),
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    if rejection.returncode != 1 or 'unexpected axiom Classical.choice in choiceProbe' not in rejection.stdout:
        raise RuntimeError(f'axiom guard did not reject choice: {rejection.stdout}')
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory) / 'linked'
        (Path(directory) / 'actual').mkdir()
        root.symlink_to(Path(directory) / 'actual', target_is_directory=True)
        (root / 'lean-toolchain').write_text('not-a-real-toolchain\n')
        (root / 'Example').mkdir()
        helper = 'def helper (left right : UInt32) := left + right\n'
        target = 'def Example.mix := helper\n'
        check(root, helper, target)
        verify_mix(root)
        check(root, 'partial def unusedSpin (x : UInt32) : UInt32 := unusedSpin x\n',
              'def Example.mix (x y : UInt32) := let _ := unusedSpin x; x + y\n')
        try:
            with redirect_stdout(StringIO()):
                verify_mix(root)
        except subprocess.CalledProcessError as error:
            if error.returncode != 1 or 'unusedSpin (p-flagged declaration)' not in (error.stdout or ''):
                raise RuntimeError(error.stdout) from error
        else:
            raise RuntimeError('verify accepted a transitive partial definition')
        check(root, helper, target)
        stale = root / '.lake/build/lib/lean/Example/Defs.olean'
        stale.parent.mkdir(parents=True)
        subprocess.run(['lean', '-j2', '-o', stale, 'Example/Defs.lean'], cwd=root, check=True,
                       env=dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN))
        (root / 'Example/Defs.lean').write_text(helper.replace('left + right', 'left + right + 1'))
        try:
            with redirect_stdout(StringIO()):
                verify_mix(root)
        except subprocess.CalledProcessError as error:
            if error.returncode != 1 or 'RV32 result differs at zero inputs' not in (error.stdout or ''):
                raise RuntimeError(error.stdout) from error
        else:
            raise RuntimeError('verify accepted stale Example.Defs.olean')
        check(root, helper.replace('+', '-'), target, 'is false')
        wrong = 'expected Example.mix defined in Example.Kernel'
        check(root, helper + target, '', wrong)
        check(root, helper, 'def mix := helper\n', 'Unknown constant `Example.mix`')
        (root / 'Lean').mkdir()
        (root / 'Lean/Shadow.lean').write_text(helper)
        try:
            fresh_source(root, 'Lean/Shadow.lean', root)
        except ValueError as error:
            if 'shadows a validator' not in str(error):
                raise
        else:
            raise RuntimeError('accepted toolchain-package shadowing')
        print('PASS: full verify, partial helper, symlink, two-hop imports, stale object, module, namespace, package shadowing')
