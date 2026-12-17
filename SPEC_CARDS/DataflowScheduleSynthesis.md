# G10 stage 2 - dataflow schedule synthesis, slice 1

Repository: `lfglabs-dev/lean-native`; sync commit `44d5b59087017f31e78d27b225d2d3b8a8fe0808`.
Coverage: `LeanNative/{Dataflow/*.lean,Semantics/DataflowEval.lean,Proofs/Dataflow/ScheduleSoundness.lean,Tests/G10DataflowAutoParSpecLock.lean}`,
`benchmarks/{G10.lean,g10_scaling.py}`, `runtime/lean_native_par_rt.c`.

**Frozen observation.** For every plan, proof-carrying fact table and candidate,
`execute p facts (checked p facts candidate) = evalPlan p` (`checkedSound`).
Only ordered contiguous reductions of fused maps may run in parallel. Other shapes
retain the original order. Costs never authorize reassociation. `UInt64` bounds
include zero and exclude 2^64; data arithmetic wraps, index arithmetic does not.

**Kernel checked.** `MapReduceFusionLaw` eliminates the intermediate list.
`chunkCoverage` gives the original range in order, hence no duplicates or holes,
even for empty chunks. `indexSafe` bounds each element. `foldHom`, `chunkFold`
and `chunkedSound` combine identity-seeded partials in order, applying the caller's
seed once. Add, multiply, xor, and, or have identities 0, 1, 0, all ones, 0.
`subNonAssoc` supplies a counterexample. `UserMonoid` permits separate user proofs.
`sumOfSquaresSound` connects the intended plan to the source for every profile.

**Reachable traces and mutants.** At 7, three chunks are [0,3), [3,5), [5,7);
with seed 17 the answer is 108, whereas replicated seeds give 142. The spec lock
also detects overlap, dropped remainder, accumulator dependency, zero workers,
parallel subtraction and a profitable-looking proposal at 4096. At 100000000
the default 16-core profile chooses 16 workers. Width 1 stays sequential.

**Executable evidence.** After `lake build LeanNativeTests`, run
`python3 benchmarks/g10_scaling.py` on a Linux host with 16 available CPUs.
The Expr recognizer accepts canonical `List.range`/`foldl` loops with literal
seeds, square or square plus a literal and add/subtract. It checks the elaborated
instances and bound variables; unknown expressions return `none`. The driver
compiles Lean-emitted jobs, uses a bounded fork/join team and verifies each result
modulo 2^64 against the integer sum-of-squares formula. See
`benchmarks/results/LN-G10-01_sumsq_scaling.json` for raw pairs and affinity.

**Unchecked / outside scope.** No general Expr-to-plan theorem, C refinement,
pthread or timing proof. The heuristic is advisory. This is a standalone driver,
not an enabled compiler optimization. Arbitrary join-point graphs, custom native
callbacks, SIMD, balanced tree execution and GPU emission are outside this slice.
