"""Build the native OpenMP demonstrator and record validated wall-clock samples."""
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def run(*args, **kwargs):
    return subprocess.check_output(args, cwd=ROOT, text=True, **kwargs).strip()


def main():
    cpus = sorted(os.sched_getaffinity(0))[:16]
    if len(cpus) < 16:
        raise RuntimeError('requires 16 CPUs')
    schedule, a, b = run('lake', 'env', 'lean', '--run', 'benchmarks/G10Progressive.lean').split()
    flags = ['-O3', '-march=native', '-fopenmp', '-Wall', '-Werror']
    fields = ['affine_ms', 'scan_ms', 'plain_ms', 'tiled_ms', 'small_ns']
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'progressive'
        run('gcc', *flags, HERE / 'g10_progressive.c', '-o', exe)
        for w in range(1, 17):
            env = dict(os.environ, OMP_DYNAMIC='FALSE', OMP_PROC_BIND='close',
                       OMP_PLACES=','.join('{%d}' % i for i in cpus[:w]))
            raw = run(exe, str(w), a, b, env=env)
            samples = [list(map(float, line.split())) for line in raw.splitlines()]
            times = dict(zip(fields, map(median, zip(*samples))))
            rows.append(dict(workers=w, median=times, samples=samples))
            print(w, *times.values())
    result = dict(compiler=run('gcc', '--version').splitlines()[0], flags=flags, cpus=cpus,
                  n=8388608, mnk=[383, 397, 389], tile=32, small_n=256, small_schedule=schedule,
                  small_batch=10000, warmups=1, fields=fields, rows=rows)
    path = HERE / 'results/LN-G10-02_progressive_scaling.json'
    path.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
