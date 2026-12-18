# Wave 3 (8b) dogfood kernels

Three hot kernels from downstream Lean projects, each paired with a faster kernel that the stock
Lean compiler substitutes through a pure-kernel `@[csimp]` equation, and an N = 11 A/A + A/B
measurement under the `lean-native optimize` protocol and `benchmarkGate`.

| File | Kernel (upstream) | `@[csimp]` | Faster kernel |
|---|---|---|---|
| `Xxh64Slice.lean` | `LeanSys.Hash.xxh64Slice` (`Th0rgal/lean-sys@661b5c7`, `LeanSys/Hash.lean:71`), verbatim | `xxh64Slice_csimp : @xxh64Slice = @xxh64SliceFast` | 32-byte block loop on `USize` offsets with proof-indexed `ByteArray.uget` loads: no per-byte bounds test, no `Nat` arithmetic |
| `JsonTape.lean` | `LeanSys.Codec.JsonTape.indexJsonObject` / quoted-string scan (`LeanSys/Codec.lean:140`), parameterized over the quote scanner | `scanJsonQuote_csimp`, `indexJsonObject_csimp` | SWAR: skip any 8-byte word with no `"` or `\` lane |
| `SdfLayout.lean` | `LeanUI.Vulkan.sdfRoundedRect16` (`Th0rgal/lean-ui@f86c2c4`, `lean/LeanUI/Vulkan.lean:287`) | `sdfRoundedRect16_csimp` | no `isqrt` when one clamped axis distance is `0` |

Each file is self-contained (core Lean only) and has its own `main` that prints
`<work_units> <error_count> <digest>`.

Proof notes:

- `xxh64Slice_csimp` replaces the verbatim shipped `xxh64Slice` itself. `mixBlocksU_eq` shows each
  `USize` block step is the shipped `mixWords` 32-byte branch, and `readWord64U_eq` shows the
  `uget` load is the shipped in-bounds `readWord64LE`. The earlier single-word reference pair
  (`xxh64SliceRef_csimp : @xxh64SliceRef = @xxh64SliceOpt`, `xxh64SliceRef_eq_shipped`) is kept as
  extra proof but is not what the benchmark measures.
- `JsonTape.lean` does not paste `indexJsonObject` unchanged. `indexJsonObjectWith` is the shipped
  indexer body with the quoted-string scanner turned into a parameter, and
  `indexJsonObjectRef`/`indexJsonObjectOpt` instantiate it with the recursive byte-wise scanner
  (`scanJsonQuoteBytewise`, the recursive form of shipped `scanQuotedString`) and with the SWAR
  scanner.
- `isqrt_mul_self` proves Newton convergence of the shipped 64-step `isqrt` on `m * m` for every
  `m < 2 ^ 32`, which is what makes the SDF axis fast path exact.
- Every `@[csimp]` theorem depends only on `[propext, Classical.choice, Quot.sound]`. This is
  checked by the build, see the next section.

## Axiom audit and receipt gate (`lake build Wave3Dogfood`)

The three kernel files are standalone benchmark sources: each has a root `main`, so no single
environment can import two of them, and `LeanNative.Proofs.AxiomAudit` imports none of them. They
are audited through an opt-in lake library instead:

```sh
lake build Wave3Dogfood        # kernels + axiom audit + receipt gate
lake build Wave3DogfoodTests   # rejection tests
```

Neither library is a default target and no `LeanNative` module imports them, so the default
`LeanNative` library and the `lean-native` executable are unchanged.

| Module | Role |
|---|---|
| `AuditXxh64Slice.lean`, `AuditJsonTape.lean`, `AuditSdfLayout.lean` | import one kernel file unchanged, then run `#verify_lean_native_axioms for <module>` and `#verify_wave3_receipt <module>` |
| `ReceiptGate.lean` | `#verify_wave3_receipt`: re-checks `receipts.json` at build time |
| `AuditRejectionTests.lean` | compile-time rejection probes for both commands |

`#verify_lean_native_axioms for M` (defined in `LeanNative/Proofs/AxiomAudit.lean`) audits the
theorems registered for `M` in `LeanNative.Proofs.dogfoodCsimpTheorems`. It fails the build when a
registered theorem is missing, is not a theorem, is not tagged `@[csimp]`, is defined in another
module, depends on anything outside `[propext, Classical.choice, Quot.sound]`, or reaches an
unsafe, partial or axiom-grade constant in the executable cone walk. It also fails when `M`
defines a `@[csimp]` theorem that is not registered. Seven theorems are registered: the four
headline ones (`xxh64Slice_csimp`, `scanJsonQuote_csimp`, `indexJsonObject_csimp`,
`sdfRoundedRect16_csimp`) and the three other `@[csimp]` theorems of `Xxh64Slice.lean`
(`xxh64SliceShipped_csimp`, `xxh64SliceRef_csimp`, `readWord64LE_csimp`), which feed the compiler
just the same.

`#verify_wave3_receipt M` reads `receipts.json` and the kernel source and rejects the receipt
unless:

- `environment.base_commit` is the frozen kernel baseline pinned in `ReceiptGate.taskHead`, and the
  kernel sources were byte-identical to that commit when measured (a stale receipt is refused,
  including one whose `base_commit` is an ancestor of that baseline);
- `source_hash64` matches the kernel source being built;
- the `targets` array is exactly the contract target set (`Xxh64Slice`, `JsonTape`, `SdfLayout`),
  each once and in any order: a malformed row, a row for an unknown target, a second row for a
  target (wherever it sits relative to the valid one) and a missing target are refused;
- the receipt's `csimp` list is exactly the audited registry for `M`;
- every raw `aa_pairs_ns` / `ab_pairs_ns` sample is positive, and medians, spread, gain and
  `speedup_x1000` recomputed from them equal the recorded ones;
- `runs` equals the number of A/A pairs and of A/B pairs recorded;
- `work_units` and `digest` equal the contract values, and `benchmarkGate`
  (`LeanNative/Driver/Optimize.lean`, the real function, not a copy) passes.

`receipts.json` is declared as a lake `input_file` that both libraries need, so editing it
re-runs these checks.

`ReceiptGate.taskHead` (`cc03c414cec0312346b60649b23f394e28ae5af3`) is a frozen baseline for the
measured kernels, not the head of the branch that carries the gate. It is the commit whose
`Xxh64Slice.lean`, `JsonTape.lean` and `SdfLayout.lean` were measured; the receipt is tied to it by
`base_commit`, `kernel_sources_match_base_commit` and `source_hash64`. The signed integration head
is a later commit that adds the audit, the gate, the runner and the receipt on top of that baseline
and leaves the three kernel sources byte-identical. It is not recorded in the receipt and the gate
does not check it. Changing a kernel source, or moving `taskHead`, requires a new measurement.

Rejection tests (`AuditRejectionTests.lean`) cover: the pure screen
`LeanNative.Proofs.csimpAxiomViolations` (the function `csimpRootViolations` applies to the result
of `Lean.collectAxioms`) on hypothetical collected lists, where the audited set and the list
really collected for `sdfRoundedRect16_csimp` are accepted and every other name is reported
(alone, before, inside and after the audited set, repeated, and when it only resembles an audited
name); untagged, missing, non-theorem and duplicate roots; an unregistered
`@[csimp]` theorem; a module that is not imported or not registered; a forged digest, forged
`work_units`, cleared `digests_matched`, non-zero `error_count`, `runs < 11`, forged median, forged
gain, forged `speedup_x1000` (one above and one below the recomputed value, inflated, zero and
non-numeric) and forged `csimp` list; a stale `base_commit`; a receipt for a different kernel text; a
widened axiom list; a forged duplicate target row after (and before) the valid one, a missing
target, an unknown target and malformed rows, with the reversed and rotated receipt accepted; `runs`
that disagrees with the sample counts; and a zero timing sample.

The last two are not tied to the recorded receipt having 11 pairs or to where a sample sits
relative to a median. The test reads the A/A and A/B sample counts from the raw arrays of the row
under test and derives the expected diagnostic from them (`runsDiagnostic`: fewer than 11 runs or
pairs is refused by `benchmarkGate`, any other `runs` that differs from either count is refused as
a mismatch, and `runs` equal to both counts is accepted). It does so for the recorded row and for
synthetic rows of 11, 12, 13 and 16 unsorted pairs whose statistics are re-derived from their
samples (`withSamples`, which reproduces the recorded row from its own samples). The synthetic
rows are accepted unmodified; a 10-pair row and rows with unequal A/A and A/B counts (12/11,
11/12, 13/12, 10/11, 11/10) are refused for every `runs` tried. The zero sample is tried at every
position and in both components of both arrays of each of these rows, once with the recorded
statistics kept and once with every statistic re-derived from the forged samples; all are refused
with `a raw timing sample is not positive`.

The test module declares no theorem and no axiom, and adds nothing to the environment: the names
it feeds to the screen are plain `Name` values under `Wave3Dogfood.AuditRejection.Hypothetical`.
`lean-native lint` passes on the whole directory with no entry in `TRUSTED.md`; `Runner.lean`
renders its JSON by structural recursion.

### Source mutation controls (not committed)

That the audit rejects a real kernel file with an unfinished proof, or with a proof that goes
through native evaluation, is checked on mutated copies of `SdfLayout.lean` kept outside the
repository. Each copy is compiled as the module `Wave3Dogfood.SdfLayout` and audited by an
unchanged copy of `AuditSdfLayout.lean`, so the command, the registry and the screen are the
production ones. With `M` an empty directory outside the repository, from the repository root
after `lake build Wave3Dogfood`:

```sh
LIB=$PWD/.lake/build/lib/lean:$PWD/.lake/packages/lean-sys/.lake/build/lib/lean
cp benchmarks/Wave3Dogfood/AuditSdfLayout.lean $M/AuditSdfLayout.lean
for v in control unfinished native; do
  mkdir -p $M/$v/Wave3Dogfood
  cp benchmarks/Wave3Dogfood/SdfLayout.lean $M/$v/Wave3Dogfood/SdfLayout.lean   # then mutate, below
  ln -sf $PWD/.lake/build/lib/lean/Wave3Dogfood/ReceiptGate.olean $M/$v/Wave3Dogfood/ReceiptGate.olean
  LEAN_PATH=$LIB lean --root=$M/$v -o $M/$v/Wave3Dogfood/SdfLayout.olean $M/$v/Wave3Dogfood/SdfLayout.lean
  LEAN_PATH=$M/$v:$LIB lean $M/AuditSdfLayout.lean
done
```

| Copy | Change to `SdfLayout.lean` | Kernel copy compiles | Audit exit | Audit output |
|---|---|---|---:|---|
| `control` | none | yes | 0 | `[AxiomAudit] Verified 1 @[csimp] theorems of Wave3Dogfood.SdfLayout (0 sorryAx, 0 native_decide, 0 trustCompiler) + executable cone audit: [Wave3Dogfood.Sdf.sdfRoundedRect16_csimp]` |
| `unfinished` | the two tactic lines of `sdfRoundedRect16_csimp` replaced by `sorry` | yes (`warning: declaration uses 'sorry'`) | 1 | `error: [AxiomAudit] @[csimp] audit rejected Wave3Dogfood.SdfLayout: Wave3Dogfood.Sdf.sdfRoundedRect16_csimp depends on non-standard axiom sorryAx; cone audit rejected 1 reachable constant(s): sorryAx (unregistered axiom-grade declaration)` |
| `native` | `theorem nativeAux : (10 : Nat) < 20 := by native_decide` added before the theorem and `have _h := nativeAux` added as the second tactic line of its proof | yes | 1 | `error: [AxiomAudit] @[csimp] audit rejected Wave3Dogfood.SdfLayout: Wave3Dogfood.Sdf.sdfRoundedRect16_csimp depends on non-standard axiom Wave3Dogfood.Sdf.nativeAux._native.native_decide.ax_1_1; cone audit rejected 1 reachable constant(s): Wave3Dogfood.Sdf.nativeAux._native.native_decide.ax_1_1 (unregistered axiom-grade declaration)` |

Recorded on the measurement machine below at Lean 4.36.0. In all three runs
`#verify_wave3_receipt` still prints its pass line: run this way it reads `receipts.json` and
`SdfLayout.lean` from the repository (`readSibling` falls back to the working directory), not from
`$M`, so the rejection above comes from the axiom audit alone.

## Reproduce

From the repository root, with Lean 4.36.0 (`lean`, `leanc`) on `PATH`:

```sh
lean --run benchmarks/Wave3Dogfood/Runner.lean /tmp/wave3-dogfood 11
```

The third argument is the commit recorded as `base_commit` (default: `git rev-parse HEAD`). The
gate accepts only the frozen kernel baseline `ReceiptGate.taskHead`, so pass that commit:

```sh
lean --run benchmarks/Wave3Dogfood/Runner.lean /tmp/wave3-dogfood 11 <commit>
cp /tmp/wave3-dogfood/receipts.json benchmarks/Wave3Dogfood/receipts.json
lake build Wave3Dogfood
```

For each target the runner builds `ref` (the file with its `@[csimp]` attributes removed, so the
reference kernel runs: the verbatim shipped `xxh64Slice`, `indexJsonObjectRef`, and the verbatim
shipped `sdfRoundedRect16` respectively) and `opt` (the file unchanged), both with
`lean T.lean -c T.c && leanc -O3 -mbranches-within-32B-boundaries T.c -o T`. It then runs 1 warmup
pair, 11 A/A pairs (`ref`, `ref`) and 11 alternating A/B pairs, takes medians, and applies the gate:

- `error_count = 0`
- matching `work_units` and digest on every run
- `ab_gain_permille > 0`
- `ab_gain_permille ≥ 2 * aa_spread_permille`

It exits non-zero if any target fails the gate. It writes `<workDir>/receipts.json`, the document
recorded here as `receipts.json`, with the raw per-pair samples, the compile times and binary sizes
of both variants, and the peak resident memory of one extra execution of each binary (outside the
timed runs). Compile time and memory are reported and not gated.

Peak resident memory is read by GNU `time`: `/usr/bin/time -f %M -o <temporary file> -- <binary>`
(`Runner.peakRssKb`). The report goes to the temporary file, apart from the binary's stdout and
stderr. The value is recorded only when `time` exits `0` (it exits with the binary's status) and
the file holds exactly one positive number; a missing or different `time`, a failing binary or
any other report gives `null`. `time` forks and executes the binary from its own image, so the
smallest value it can report is about 1.2 MiB (`/bin/true`: 1260 KiB on the measurement machine).
The helper it replaces read `RUSAGE_CHILDREN` from a `python3` launcher, whose own resident size
is charged to the child between `fork` and `exec`: it reported 11584 KiB for `/bin/true` on the
same machine, so the 11476 to 11644 KiB recorded in the previous receipt were that floor and not
the kernels' memory. The helper can be run alone, without building or timing anything:

```sh
lean --run benchmarks/Wave3Dogfood/Runner.lean --peak-rss /usr/bin/time <cmd> [args...]
```

It prints the peak RSS in KiB, or `null`. Checked on the measurement machine with this runner:
`/bin/true` gives 1260; a C program that allocates and writes 64, 256 and 512 MiB gives 67172,
263784 and 525928 (direct `/usr/bin/time -f %M` on the 256 MiB run: 263784); a script that prints
large numbers on stdout and stderr gives 1748; `/bin/false`, the 256 MiB program exiting `7`, a
script that kills itself with `SIGKILL`, a missing command, a missing `time`, and stand-in `time`
programs that write nothing, write only to stdout, write `n/a`, write `0` or write two lines all
give `null`.

## Measured at `cc03c41` (AMD EPYC, Linux 7.0.0-44, Lean 4.36.0, clang 23.1.1)

Recorded run: `lean --run benchmarks/Wave3Dogfood/Runner.lean /tmp/wave3-dogfood 11
cc03c414cec0312346b60649b23f394e28ae5af3`, N = 11 A/A pairs and N = 11 alternating A/B pairs per
target, on a 16 vCPU KVM virtual machine without CPU pinning, on 2026-12-18. `cc03c41` is the
frozen kernel baseline, not the commit the runner was started from: the working tree was a later
commit with the three kernel sources byte-identical to it
(`kernel_sources_match_base_commit = true`). It is the only measurement run made with this runner
(`runner_sha256` `b6fbd9edc7cf3a5be3f4fecdf60aaf4fcb94ab610a8840f0825ad63a9a24f21c`), started in
a new work directory; no run was discarded and none was repeated for timing. The `--peak-rss`
checks listed above were made with the same runner before it and build and time no kernel.

| Target | Ref kernel → opt kernel | A/A ref₁ median | A/A ref₂ median | A/A spread ‰ | A/B ref median | A/B opt median | A/B gain ‰ | Speedup | Gate |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `xxh64Slice` | verbatim shipped `xxh64Slice` → `xxh64SliceFast` | 40.55 ms | 38.95 ms | 41 | 37.68 ms | 23.77 ms | 369 | 1.585× | pass |
| `JsonTape` | `indexJsonObjectRef` → `indexJsonObjectOpt` | 104.93 ms | 109.06 ms | 39 | 110.46 ms | 87.14 ms | 211 | 1.267× | pass |
| `sdfRoundedRect16` | verbatim shipped `sdfRoundedRect16` → fast path | 96.45 ms | 103.82 ms | 76 | 95.97 ms | 59.98 ms | 375 | 1.600× | pass |

`work_units` / digest on every run: `12288` / `14426894524807665714`, `81920` /
`13948681426310292037`, `976096` / `16670035283432416697`; `error_count = 0`. All three targets
pass the unchanged gate. The A/A spread is wider than in the previous receipt (41, 39 and 76 ‰
against 9, 28 and 21 ‰); the gain is at least 4.9 times the spread on every target, against the
required 2 times.

Recorded separately from the runtime gate:

| Target | `lean` + `leanc` ref | `lean` + `leanc` opt | Binary ref | Binary opt | Peak RSS ref | Peak RSS opt |
|---|---:|---:|---:|---:|---:|---:|
| `xxh64Slice` | 1375 + 880 ms | 1395 + 845 ms | 5507872 B | 5519744 B | 9276 KiB | 9344 KiB |
| `JsonTape` | 1149 + 714 ms | 1190 + 713 ms | 5488264 B | 5494088 B | 11400 KiB | 11392 KiB |
| `sdfRoundedRect16` | 528 + 696 ms | 456 + 764 ms | 5507208 B | 5507912 B | 9192 KiB | 9496 KiB |

Peak RSS is one execution per binary under GNU `time`, as described under Reproduce. One sample
per binary is not a distribution: differences of a few hundred KiB between `ref` and `opt` are
not a measured effect of the kernels.

These numbers replace four earlier receipts, all kept in git history only:

| Base commit | `runner_sha256` | Machine | Speedups |
|---|---|---|---|
| `cc03c41` | `f3778b87…` | AMD EPYC | 1.56×, 1.20×, 1.62× |
| `cc03c41` | `f0038068…` | AMD EPYC | 1.43×, 1.23×, 1.59× |
| `cc03c41` | `796054f7…` | AMD Ryzen 9 9950X3D | 1.69×, 1.29×, 1.58× |
| `95f5ca9` | not recorded | Intel i7-7700 | 1.98×, 1.38×, 1.61× |

The receipt was re-measured because the runner changed (the peak RSS helper), so that it carries
the SHA of the runner in the tree and memory read by that helper. The peak RSS values of the
`f3778b87…` receipt came from the `python3` launcher and are not comparable with the ones above. The runner no longer writes a `supersedes` field: the earlier runner hardcoded it to
the `95f5ca9` receipt, which was not the receipt being replaced, and the receipt now names no
earlier receipt at all. Absolute times and speedups differ between receipts because the machine
and its load differ; the receipts are not an A/B of each other. The earlier side measurement of
JsonTape against the verbatim `while`-loop `scanQuotedString` (1.47× on the i7-7700) was not part
of `Runner.lean` and was not re-run.

In row 1 `ref` is the verbatim shipped `LeanSys.Hash.xxh64Slice` (`Hash.lean:51-82`, `mixWords`
strided core), not the slower `List.range` reference `xxh64SliceRef`.

Workloads:

- **xxh64:** 3 × 4096 slices (lengths 0–4095, shifting offsets) of an 8 KiB pseudo-random payload.
- **JsonTape:** 40 × 256 JSON-RPC style objects. Each has escaped strings, nested arrays and
  0.3–4.3 KB string payloads.
- **SDF:** 4 frames rasterising 8 `lean-ui` rounded rectangles plus a 2 px apron, which covers
  interior, edge, corner and exterior pixels.
