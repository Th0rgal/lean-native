# G10 stage 2 - dataflow schedule synthesis, slices 1 and 2

Repository: `lfglabs-dev/lean-native`; slice 2 base `4ceb837`.
Coverage: `LeanNative/{Dataflow/*.lean,Semantics/DataflowEval.lean,Proofs/Dataflow/*.lean,Tests/G10*SpecLock.lean}`,
`benchmarks/{G10.lean,g10_scaling.py}`, `runtime/lean_native_par_rt.c`.

**Frozen observation.** For every plan, proof-carrying fact table and candidate,
`execute p facts (checked p facts candidate) = evalPlan p` (`checkedSound`).
Parallel candidates cover ordered chunk and tree reductions, two-phase scans and
recursive task pairs. Costs never authorize reassociation. `UInt64` bounds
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

**Slice 2.** `chunkedUserSound` and `treeUserSound` require positive workers and
two-sided identity and associativity. The tree splits consecutive totals in half.
Affine composition modulo 2^64 distinguishes a reversed fold already at length 2.
`twoPhaseSound` uses identity-seeded totals, exclusive carries starting at the
caller seed and local scans without duplicate heads. `legalSound` requires both
children to pass, including nested tasks. The checker accepts 1 through 16 workers;
the heuristic still proposes only the original fused CPU schedule or sequential.
`matmulTiled_eq_ref` uses a positive tile count on each axis, stitches rectangular
blocks by rows and includes short and empty tiles. Dropping the last K tile fails
at K=3 with two tiles and constant-one operands.

**GPU boundary.** `VectorPlan` carries two signed i32 buffers and an alpha.
`lowerGPU` requires a grid of exact coverage, block width 1 through 1024,
more than 256 elements, GPU cores and modeled savings exceeding launch cost.
`lowerGPUSound` proves well-formed disjoint launches and equality to `launchRef`.
Metal uses the general `LaunchProofs` results; CUDA, SPIR-V and AMDGPU are
translation-validated on the supplied data. That validation executes interpreters
and is outside the cost estimate. The lock admits both kernels at 512 elements.

**Native measurements.** Run `python3 benchmarks/g10_progressive_bench.py` after
building. `G10Progressive.lean` checks the small schedule and supplies an affine
fixture. `g10_progressive.c` times pinned OpenMP workers with 32-wide matrix
blocks. Raw samples and medians are in `benchmarks/results/LN-G10-02_progressive_scaling.json`.

**Unchecked / outside scope.** No general Expr-to-plan theorem, C refinement,
pthread or timing proof. The heuristic is advisory. This is a standalone driver,
not an enabled compiler optimization. Arbitrary join-point graphs, custom native
callbacks, SIMD scheduling and physical GPU execution are outside this slice.
