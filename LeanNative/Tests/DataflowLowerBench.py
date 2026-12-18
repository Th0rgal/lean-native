"""Run once from the repository root with lake env python3 -B ... <fresh-directory>."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess as sp
import sys
import time

OUT = Path(sys.argv[1]).resolve()
OUT.mkdir()
os.environ["TMPDIR"] = str(OUT)
FLAGS = ["gcc", "-O3", "-march=native", "-fno-tree-vectorize", "-fno-tree-scev-cprop", "-pthread", "-std=gnu11"]
LEAN = ["lean", "--run", "LeanNative/Tests/DataflowLowerConsumer.lean"]
TARGETS = ["seq", "multi", "simd"]
HEADER = """
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
#include <time.h>
typedef uint64_t U;
typedef struct {U digest,work;} Result;
"""
MAIN = """
static U ns(void){
    struct timespec t;
    if(clock_gettime(CLOCK_MONOTONIC_RAW,&t))abort();
    return t.tv_sec*1000000000ULL+t.tv_nsec;
}
int main(void){
    while(getchar()!=EOF){
        U start=ns();
        Result r=target();
        U elapsed=ns()-start;
        printf("%lu %lu %lu\\n",elapsed,r.digest,r.work);
        fflush(stdout);
    }
}
"""


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_one(n, kind):
    stem = OUT / f"{n}-{kind}"
    src = stem.with_suffix(".c")
    asm = stem.with_suffix(".asm")
    start = time.monotonic_ns()
    body = sp.check_output(LEAN + [kind, str(n)], text=True)
    emit_ns = time.monotonic_ns() - start
    src.write_text(HEADER + body + MAIN)
    cmd = FLAGS + [str(src), "-o", str(stem)]
    start = time.monotonic_ns()
    result = sp.run(["/usr/bin/time", "-f", "%M"] + cmd, check=True, text=True, capture_output=True)
    compile_ns = time.monotonic_ns() - start
    assembly = sp.check_output(["objdump", "-d", str(stem)], text=True)
    asm.write_text(assembly)
    # Ignore the timer's own imul. Require a multiply inside each hot function.
    names = [f"worker{i}" for i in range(4)] if kind == "multi" else ["target"]
    mul = {}
    for name in names:
        code = assembly.split(f"<{name}>:", 1)[1].split("\n\n", 1)[0]
        mul[name] = [line.strip() for line in code.splitlines() if "mul" in line]
        assert ("vpmullq" if kind == "simd" else "imul") in code, code
        assert ("vpmul" in code) == (kind == "simd"), code
    return dict(command=cmd, emit_wall_ns=emit_ns, compile_wall_ns=compile_ns,
                compiler_peak_rss_bytes=int(result.stderr.strip())*1024,
                hashes={p.name: sha(p) for p in (src, stem, asm)}, multiply=mul)


def sample(proc, kind, role, pair, n):
    proc.stdin.write("x")
    proc.stdin.flush()
    ns, digest, work = map(int, proc.stdout.readline().split())
    hwm = next(line for line in Path(f"/proc/{proc.pid}/status").read_text().splitlines()
               if line.startswith("VmHWM:"))
    return dict(target=kind, role=role, pair=pair, ns=ns, work_units=work, digest=digest,
                peak_rss_bytes=int(hwm.split()[1])*1024,
                digest_ok=digest == (n*(n-1)*(2*n-1)//6) % (1 << 64), work_ok=work == n)


def measure(n, rows):
    procs = {k: sp.Popen([str(OUT / f"{n}-{k}")], stdin=sp.PIPE, stdout=sp.PIPE, text=True)
             for k in TARGETS}
    try:
        def take(kind, role, pair):
            row = sample(procs[kind], kind, role, pair, n)
            rows.append(row)
            with (OUT / "samples.jsonl").open("a") as stream:
                print(json.dumps(dict(n=n, **row)), file=stream)

        for k in TARGETS:
            take(k, "warmup", -1)
        for i in range(11):
            take("seq", "aa1", i)
            take("seq", "aa2", i)
            # Each B has its own sequential A. Rotate targets and alternate pair order.
            for k in TARGETS[i % 3:] + TARGETS[:i % 3]:
                order = [("seq", "a_"+k), (k, "b_"+k)]
                for kind, role in (order if i % 2 == 0 else order[::-1]):
                    take(kind, role, i)
    finally:
        for proc in procs.values():
            proc.stdin.close()
            assert proc.wait(timeout=10) == 0


def summarize(rows, kind):
    def series(role):
        return [r["ns"] for r in rows if r["role"] == role]

    def median(xs):
        return sorted(xs)[len(xs)//2]

    aa, control = series("aa1"), series("aa2")
    ref, opt = series("a_"+kind), series("b_"+kind)
    spread = max(abs(a-b)*1000//a for a, b in zip(aa, control, strict=True))
    gain = max(0, median(ref)-median(opt))*1000//median(ref)
    errors = sum(not (r["work_ok"] and r["digest_ok"]) for r in rows)
    inputs = [len(aa), len(opt), errors, int(all(r["work_ok"] for r in rows)),
              int(all(r["digest_ok"] for r in rows)), gain, spread]
    cmd = LEAN + ["gate"] + list(map(str, inputs))
    gate = sp.check_output(cmd, text=True).strip()
    return dict(median_ref_ns=median(ref), median_target_ns=median(opt),
                peak_rss_bytes=max(r["peak_rss_bytes"] for r in rows if r["target"] == kind),
                error_count=errors, ab_gain_permille=gain, aa_spread_permille=spread,
                gate_command=cmd, benchmarkGate=gate)


report = dict(host=platform.platform(), flags=FLAGS, consumer=LEAN, sizes={})
for n in [1024, 65536, 4194304, 100000000]:
    entry = report["sizes"][n] = dict(build={}, raw=[], results={})
    for k in TARGETS:
        entry["build"][k] = compile_one(n, k)
    measure(n, entry["raw"])
    for k in TARGETS:
        entry["results"][k] = summarize(entry["raw"], k)
        print(n, k, entry["results"][k], flush=True)
    (OUT / "report.json").write_text(json.dumps(report, indent=2))
