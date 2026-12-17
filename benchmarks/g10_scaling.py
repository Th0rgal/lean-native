"""Run from the checkout root after building LeanNativeTests."""
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

SIZES = [0, 1, 7, 4096, 100000000, 100000003]
CORES = [1, 2, 4, 8, 16]
CPUS = sorted(os.sched_getaffinity(0))
NAMES = ['sumOfSquares', 'shifted', 'subtractSquares']


def output(*args):
    return subprocess.check_output(args, text=True)


def sample(binary, name, n, cores):
    k = (NAMES.index(name) * len(SIZES) + SIZES.index(n)) * len(CORES) + CORES.index(cores)
    mask = ','.join(map(str, CPUS[:cores]))
    units, workers, result, ns = map(int, output('taskset', '-c', mask, binary, str(k)).split())
    total = n * (n - 1) * (2 * n - 1) // 6
    expected = [total, 17 + total + 3*n, 17 - total][NAMES.index(name)] % 2**64
    width = 1 if n <= 4096 or name == 'subtractSquares' else cores
    if (units, workers, result) != (n, width, expected) or ns <= 0:
        raise ValueError((name, n, cores, units, workers, result, expected))
    return dict(work_units=n, workers=workers, digest_u64=result, ns=ns)


def measure(binary, cores):
    def run(w):
        return sample(binary, 'sumOfSquares', 100000000, w)['ns']

    aa, ab = [], []
    for i in range(11):
        aa.append([run(1), run(1)])
        ab.append([run(cores), run(1)][::-1] if i % 2 else [run(1), run(cores)])
    a, b = map(median, zip(*ab))
    return dict(cores=cores, aa_ns=aa, ab_ns=ab, speedup=a/b,
                aa_spread_permille=median(abs(x-y)*1000//x for x, y in aa),
                ab_gain_permille=(a-b)*1000//a)


def main():
    if len(CPUS) < 16:
        raise RuntimeError('requires 16 available CPUs')
    with tempfile.TemporaryDirectory() as tmp:
        jobs = output('lake', 'env', 'lean', 'benchmarks/G10.lean')
        Path(tmp, 'jobs.inc').write_text(jobs)
        binary = Path(tmp, 'g10')
        flags = ['-O3', '-std=c11', '-pthread', '-Wall', '-Wextra', '-Werror']
        subprocess.run(['cc', *flags, '-I', tmp, 'runtime/lean_native_par_rt.c', '-o', binary], check=True)
        checks = [dict(name=name, cores=w, **sample(binary, name, n, w))
                  for name in NAMES for n in SIZES for w in CORES]
        scaling = [measure(binary, w) for w in CORES]
    report = dict(runs=11, error_count=0, work_units_matched=True, digests_matched=True,
                  compiler=output('cc', '--version').splitlines()[0], flags=flags, cpus=CPUS,
                  protocol='sumOfSquares 100000000; AA then alternating AB/BA stored as AB; '
                           'monotonic ns including fork/join, excluding process launch',
                  scaling=scaling, checks=checks)
    path = Path('benchmarks/results/LN-G10-01_sumsq_scaling.json')
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(report, indent=2) + '\n')
    print([(r['cores'], r['speedup']) for r in scaling])


if __name__ == '__main__':
    main()
