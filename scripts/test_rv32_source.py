"""Exercise the declaration guard and fresh project imports without a compiler cache."""

from pathlib import Path
import os
import subprocess
import tempfile

from check_rv32_scalar import ROOT, TOOLCHAIN, fresh_source, source_guard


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
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory) / 'linked'
        (Path(directory) / 'actual').mkdir()
        root.symlink_to(Path(directory) / 'actual', target_is_directory=True)
        (root / 'lean-toolchain').write_text('not-a-real-toolchain\n')
        (root / 'Example').mkdir()
        helper = 'def helper (left right : UInt32) := left + right\n'
        target = 'def Example.mix := helper\n'
        check(root, helper, target)
        stale = root / '.lake/build/lib/lean/Example/Defs.olean'
        stale.parent.mkdir(parents=True)
        subprocess.run(['lean', '-o', stale, 'Example/Defs.lean'], cwd=root, check=True,
                       env=dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN))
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
        print('PASS: symlink, two-hop imports, stale object, module, namespace, package shadowing')
