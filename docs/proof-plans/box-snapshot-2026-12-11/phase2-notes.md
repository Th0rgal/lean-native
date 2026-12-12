

<!-- ===== source: phase2/xxh64-plan.md ===== -->

# Phase 2, xxh64Slice: plan, baseline, candidates (09:49–10:00 WET)

## How the gate works (LeanNative/Driver/Optimize.lean)
- `lean-native optimize F --runs N`:
  - Ingests F, runs the DAG producer and `optimizeModuleCore`, and FastChecks every declaration.
  - It benchmarks only if a FastCheck-sampled **whole i64 cone** changed, or a DAG sub-cone proposal survived.
  - It then builds stock `lake-llvm -O2` (ref) against `hybrid -O2 ThinLTO` (opt), with 1 warmup pair, N A/A ref pairs and N alternating A/B pairs.
  - Gate: errors = 0, digests match, gain > 0, and gain ≥ 2 × A/A spread.
  - The A/B is **stock vs hybrid**, not "hybrid with the rewrite vs hybrid without".
- Baseline `optimize` run on Xxh64Slice: `gate_reason = not_benchmarked: no fast-checked changed scalar cone`, `dag_proposed_count = 0`.
  - The hot declaration (`mixBlocksU___redArg`: ByteArray, USize, USize, u64 → obj pair) is not a whole i64 cone.
  - So a rewrite inside it never reaches the tool's benchmark unless it goes through the DAG sub-cone path.

## Baseline (box clock, shared box). Tool: /workspace/phase2/tools/Bench.lean
It reuses `classifyFromIngested`, `buildExecutableFromClassified` and `runInterleavedABBenchmark`, so the protocol is identical to the tool's.

| run | mode | N | A/A ref1 med | A/A ref2 med | A/A spread ‰ | A/B ref med | A/B opt med | gain ‰ | errors |
|---|---|---|---|---|---|---|---|---|---|
| 1 | stock vs hybrid | 11 | 50.76 ms | 50.25 ms | 10 | 47.08 ms | 48.25 ms | 0 (hybrid 2.5% slower) | 0 |
| 2 | stock vs hybrid | 11 | 48.18 ms | 49.49 ms | 27 | 46.64 ms | 45.85 ms | 16 | 0 |
| 3 | hybrid vs same hybrid binary (A/A control) | 11 | 53.75 ms | 51.41 ms | 45 | 56.20 ms | 54.03 ms | 38 (pure noise) | 0 |

So noise on this box is 1–4.5%. A candidate needs about ≥ 10% to pass the gate robustly.

## Hot loop (opt.lnir.ll / objdump)
- Per 32-byte block: 32 × `lean_native_rt_byte_array_uget`, each followed by zext, shl and or, then 4 × mix64Word. ThinLTO inlines everything into the `sweep` loop.
- Each byte load keeps lean.h's assert checks (tag == 248 and bounds), giving 650 `lean_notify_assert` sites. There is no load combining.
- The stock C build has the same per-byte checks (452 sites).
- The dead `lean_native_rt_box(0)` calls (erased proof args, 32 per block) are already removed by LTO (0 left in the binary).
- Loop exit: 3 small allocations (boxed u64, boxed usize, pair) per slice.

## Candidates
| # | rewrite | est. gain | proof difficulty | status |
|---|---|---|---|---|
| C1 | Fuse 8 consecutive `byte_array_uget` + zext/shl/or into one 64-bit LE load shim | 30–45% (removes 7/8 of checked loads) | needs a NEW runtime shim (RuntimeAbi.lean + runtime C + `scripts/check_runtime_abi_sync.py`, TRUSTED base). Its refinement lemma needs the shim's semantics in the Eval shim oracle (#149, frozen) | **blocked** (frozen/TCB + #149) |
| C2 | Dead `letLit _ obj (imm _)` elimination (erased proof args) | ~0: LTO already deletes the `box(0)` calls | easy (OmniEval letLit with an unused var) | not worth a PR: cannot pass the gate |
| C3 | Unbox the `(u64 × usize)` return of `mixBlocksU` (extend UnboxScalarTuple across the call) | ≤ 1.5% (3 allocs per slice × 12 288 slices) | medium-hard (calling-convention change across declarations) | below noise (1–4.5%): cannot pass the gate |

## Decision
No candidate within the rules can pass the gate on xxh64Slice:
- The only large lever (C1) needs a TCB shim plus #149 semantics.
- C2 and C3 are below the measured noise floor.

I did not open a PR (the rule is to open one only if the gate passes).


<!-- ===== source: phase2/round3-notes.md ===== -->

Round 3 (09:56–10:36 WET). JsonTape: no gated candidate (json1 receipts). Compile time: PR #172, parseTypeFull fast fuel; see ct-table.md, ct-digest.txt, pr-ct.md.
Next candidates: other `.length + 1` fuel sites in Parse.lean (288..968). parseTypeFull alone is now done.


<!-- ===== source: phase2/ct-table.md ===== -->

| module | N | A/A median old#1 / old#2 (ms) | A/A spread ‰ | old median (ms) | new median (ms) | gain ‰ | gate (gain ≥ 2×spread) | errors |
|---|---|---|---|---|---|---|---|---|
| Xxh64Slice | 11 | 18127 / 18139 | 1 | 18133 | 9690 | 466 | PASS | 0 |
| JsonTape | 11 | 16876 / 16943 | 4 | 16932 | 8712 | 485 | PASS | 0 |
| SdfLayout | 11 | 7097 / 7095 | 0 | 7096 | 4164 | 413 | PASS | 0 |
| HotPolyBenchmark | 11 | 741 / 738 | 4 | 740 | 718 | 29 | PASS | 0 |
| R1 | 11 | 1089 / 1087 | 2 | 1088 | 945 | 131 | PASS | 0 |
| R2 | 11 | 1118 / 1142 | 21 | 1132 | 1025 | 94 | PASS | 0 |
| R3 | 11 | 1233 / 1248 | 12 | 1246 | 1036 | 168 | PASS | 0 |
| R4 | 11 | 1032 / 1017 | 15 | 1024 | 899 | 122 | PASS | 0 |


<!-- ===== source: phase2/ct-digest.txt ===== -->

Xxh64Slice old[0 e287e0104f76fdb7 efde972d2e5ca890] new[0 e287e0104f76fdb7 efde972d2e5ca890] match=yes
JsonTape old[0 0d707e3638a83707 835cff0e1a749ba2] new[0 0d707e3638a83707 835cff0e1a749ba2] match=yes
SdfLayout old[0 30fc13bc3e63dd23 6c96e0d47f111841] new[0 30fc13bc3e63dd23 6c96e0d47f111841] match=yes
HotPolyBenchmark old[0 1e53b7006cb52fca 3d0297914283ef4e] new[0 1e53b7006cb52fca 3d0297914283ef4e] match=yes
R1 old[0 6d345074b142845c ceecc931559f114c] new[0 6d345074b142845c ceecc931559f114c] match=yes
R2 old[0 0620809d31347ad7 30d31fc3684e9deb] new[0 0620809d31347ad7 30d31fc3684e9deb] match=yes
R3 old[0 5419113297246e60 0f6166b2b1df8a14] new[0 5419113297246e60 0f6166b2b1df8a14] match=yes
R4 old[0 cacec764cedd3060 6abc052aa3cf774a] new[0 cacec764cedd3060 6abc052aa3cf774a] match=yes


<!-- ===== source: phase2/pr-ct.md ===== -->

## Phase 2 — compile time: O(1)-fuel fast path for `Parse.parseTypeFull` (certified)

Owned by the Lean-Native Prover mission (Thomas's autonomous proof campaign).

### Diagnosis
Profiling `build-exe --backend=hybrid` on the 8 benchmark modules: `LLVMAst.parseModule` (run by `verifyModuleRoundtrip` in `lowerModuleChecked`, twice per compile) took ~5 s of the ~18 s on Xxh64Slice/JsonTape and grew quadratically with the module size. The cause: `parseTypeFull cs := PP.parseType (cs.length + 1) cs` walks the whole rest of the module text (`cs.length`) for **every** type occurrence.

### Change (non-frozen `Backend/LLVMAst/Parse.lean`)
`parseTypeFull` first tries the constant fuel `parseTypeFastFuel = 64` and only falls back to `cs.length + 1` when that returns `none`. LLVMLower.lean, the Driver and TRUSTED.md are not touched.

### Certification
- New `Proofs/LLVMAst/ParseTypeFuelMono.lean`:
  `theorem parseType_fuel_mono : ∀ f, (∀ cs r g, PP.parseType f cs = some r → f ≤ g → PP.parseType g cs = some r) ∧ (∀ cs r g, PP.parseFieldsTail f cs = some r → f ≤ g → PP.parseFieldsTail g cs = some r)`
- In `ModuleRoundtripProofs.lean`, only the proof of the private `parseTypeFull_append` changed. Its statement is unchanged: `Parse.parseTypeFull ((PP.ppType ty).toList ++ rest) = some (ty, rest)`, proved by cases on fast fuel versus length fuel using `parseType_fuel_mono` and `parseType_roundtrip`. Every downstream theorem (`ppModule_roundtrip`, `lowerModuleChecked_parse_pp`, `lowerDeclChecked_parse_pp`, …) is re-checked against the new definition with its statement unchanged.
- There is no sorry, admit, native_decide, axiom, `inductive` or `structure`. check.sh is green: `[true,[],3073]`.

### Benchmark (compile wall time, `lean-native build-exe <m> --backend=hybrid --lto=thin`, old vs new binary, interleaved A1/B/A2 per round with the order alternating, after 1 warmup each; shared, noisy box)
| module | N | A/A median old#1 / old#2 (ms) | A/A spread ‰ | old median (ms) | new median (ms) | gain ‰ | gate (gain ≥ 2×spread) | errors |
|---|---|---|---|---|---|---|---|---|
| Xxh64Slice | 11 | 18127 / 18139 | 1 | 18133 | 9690 | 466 | PASS | 0 |
| JsonTape | 11 | 16876 / 16943 | 4 | 16932 | 8712 | 485 | PASS | 0 |
| SdfLayout | 11 | 7097 / 7095 | 0 | 7096 | 4164 | 413 | PASS | 0 |
| HotPolyBenchmark | 11 | 741 / 738 | 4 | 740 | 718 | 29 | PASS | 0 |
| R1 | 11 | 1089 / 1087 | 2 | 1088 | 945 | 131 | PASS | 0 |
| R2 | 11 | 1118 / 1142 | 21 | 1132 | 1025 | 94 | PASS | 0 |
| R3 | 11 | 1233 / 1248 | 12 | 1246 | 1036 | 168 | PASS | 0 |
| R4 | 11 | 1032 / 1017 | 15 | 1024 | 899 | 122 | PASS | 0 |

Gate: N = 11, gain ≥ 2× the A/A spread, error_count = 0. **It passes on all 8 modules.**

### Byte-identical outputs (old vs new, same output path; sha256 prefixes: exe, .lnir.ll)
```
Xxh64Slice old[0 e287e0104f76fdb7 efde972d2e5ca890] new[0 e287e0104f76fdb7 efde972d2e5ca890] match=yes
JsonTape old[0 0d707e3638a83707 835cff0e1a749ba2] new[0 0d707e3638a83707 835cff0e1a749ba2] match=yes
SdfLayout old[0 30fc13bc3e63dd23 6c96e0d47f111841] new[0 30fc13bc3e63dd23 6c96e0d47f111841] match=yes
HotPolyBenchmark old[0 1e53b7006cb52fca 3d0297914283ef4e] new[0 1e53b7006cb52fca 3d0297914283ef4e] match=yes
R1 old[0 6d345074b142845c ceecc931559f114c] new[0 6d345074b142845c ceecc931559f114c] match=yes
R2 old[0 0620809d31347ad7 30d31fc3684e9deb] new[0 0620809d31347ad7 30d31fc3684e9deb] match=yes
R3 old[0 5419113297246e60 0f6166b2b1df8a14] new[0 5419113297246e60 0f6166b2b1df8a14] match=yes
R4 old[0 cacec764cedd3060 6abc052aa3cf774a] new[0 cacec764cedd3060 6abc052aa3cf774a] match=yes
```

Based on main (f6bd755; the files touched are byte-identical between 4648822 and f6bd755, and no name clashes on main). check.sh was run locally on a tree whose Backend/Driver code matches main. 3 files, about +40 LOC.
