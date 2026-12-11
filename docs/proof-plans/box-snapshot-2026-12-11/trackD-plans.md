

<!-- ===== source: trackD/trackD-plan.md ===== -->

# Track D: progress
- 2026-12-11 08:50–09:02 WET: #164 https://github.com/Th0rgal/lean-native/pull/164 (prover/trackD-pipe-lower @0fe6ed9, base prover/trackB-callwit).
  This PR adds PipeLower.lean: pipeLowerOK, pipeline_lower_sim, callWit_* witnesses, and callWit_end_to_end (f 3 -> i64 6 on the optimized and lowered module).
  check.sh green: [true,[],3041].
- Coverage (cov.txt, CovD.lean, run.sh): whole-module 0/8. Per declaration, the chain is ready for 9/296 (Xxh64 1, JsonTape 4, HotPoly 2, R1 2).
- README section draft: PROVEN-section-draft.md (not pushed).
- Next: a restriction lemma, OmniEval on m' implies OmniEval on its callee-closed submodule (induction on OmniEval with callsIn).
  It is also needed to show that lowering the submodule gives the same fn as lowering per declaration. With both, the per-declaration 9 become formal.
  Alternatively, a per-declaration lowering entry point.
- 2026-12-11 09:03–09:13 WET: #165 (prover/trackD-pipe-lower-decl, base prover/trackD-pipe-lower) adds PipeLowerDecl.lean: omni_restrict, pipeline_lower_sim_decl, pipeline_lower_sim_fn, and the declWit witnesses.
  Coverage (cov2.txt, CovD2.lean): pipeLowerFnOK holds for 9/296, re-checked directly. The LLVM object is the lowering of subOf (optimizeModule m).1 (closeOver fn ...). No commutation is claimed.
- Next ideas: widen the Track B fragment (cases with a default branch, jp/jmp), which is where the 287 uncovered declarations fail. README draft: add the per-declaration theorem.


<!-- ===== source: trackD/PROVEN-section-draft.md ===== -->

<!-- DRAFT for README / docs/PROVEN.md. Not pushed. Track D step 1, 2026-12-11 (WET). -->

## What is proven end to end (optimizer + LLVM lowering)

### The theorem
`LeanNative/Proofs/Lowering/PipeLower.lean`, `pipeline_lower_sim` (PR #164, stacked on #157–#163; Track A merged in #145/#146):

> For a module `m`, a set of declaration names `S`, and an extern-call oracle `ext` satisfying the
> oracle assumptions below: if the **checked** Boolean `pipeLowerOK extSig m S` is `true`, then
> `lowerModuleFrag (optimizeModule m).1 = some ll`. For every declaration `fn ∈ S`:
> if the source declaration, started in an admitted configuration (`pipeOwnAdm`) with arguments
> `vals` (normalized words, related to LLVM arguments `args` by `ArgsLL`), terminates under the
> `LNIR0` big-step semantics `OmniEval` with an observation-closed postcondition `Q`, then the
> lowered **optimized** function `llfn` in `ll`, run by the `LLVMAst` interpreter `execFn` with at
> least `4097·|topo| + 4096` fuel, returns `some lv`. Here `lv` is related by `ValLL` to an
> `LNIR0` value `v` with `Q v h`, and the LLVM type of `v` matches the declared return type.

- **No condition on any module is assumed.** `pipeLowerOK` is one decidable Boolean. It conjoins
  Track A's `pipeOwnOK` on the source module, Track B's `callModOK` on the *optimized* module, and the
  success of `lowerModuleFrag` on the optimized module. It evaluates the actual optimizer.
- **What is preserved.** The observation predicate `Q` itself, through `RefinesOn` (requires
  `ObsClosed roots Q`), and a `ValLL` value relation at the LLVM boundary. `ValLL` means equal
  scalar tag, with LLVM bits equal to the word's payload at the scalar's LLVM width. `unit` is `i8 0`.
- **It is a total-correctness transfer.** If the source run terminates with `Q`, the LLVM run terminates
  and returns. It says nothing about source runs that diverge or get stuck.
- **Non-vacuity.** `callWit_end_to_end` is a two-declaration module where the optimizer inlines `g`
  into `f`, so the optimized code differs from the source. On it, every hypothesis is discharged on
  the concrete run `f 3`, and the lowered optimized `f` returns `i64 6`.
- **Coverage today.** **0 of 8 benchmark modules** satisfy the whole-module theorem: no optimized
  benchmark module is in the lowering fragment `lfModule`. Per declaration, **9 of 296** are
  ready for the full chain. They are in Track A's `S` (238/296) and also pass `callModOK` and
  lowering on their callee-closed submodule of the optimized module. The composed theorem does not
  yet apply to them formally, because it lowers whole modules.

### Per-declaration form (PR #165)
`PipeLowerDecl.lean`, `pipeline_lower_sim_fn`: the same guarantee for a single declaration `fn`.
The checked Boolean is `pipeLowerFnOK extSig m S fn`. The LLVM output is the lowering of the
**optimized module restricted to the callee closure of `fn`**,
`lowerModuleFrag (subOf (optimizeModule m).1 (closeOver fn (optimizeModule m).1))`, not of the whole
optimized module. It rests on `omni_restrict`: a jp-free run whose calls stay inside a closed name
set is also a run on the restricted module. No commutation of the optimizer with restriction is
used. **Coverage: 9 of 296 benchmark declarations** (Xxh64 1, JsonTape 4, HotPoly 2, R1 2).
The whole-module form still covers 0 of the 8 benchmark modules.

### Fragments (what the theorem is *about*)
- Optimizer side (Track A): the default pipeline `InlineCases → UnboxScalarTuple → PerceusReuse →
  WordPeephole`, per declaration on the ownership fragment `pipeOwnOK`. The conditions are
  `NamesNodup`, `ownClosed` before and after inline/unbox, and `ReuseFree` after inlining.
- Lowering side (Track B): `lowerModuleFrag` on `callModOK` modules. These have:
  - scalar-only, tree-shaped code (`ret`, scalar `letLit`/`letOp`, simple `guard`s, word-literal
    `cases` without default, internal calls in a checked call order);
  - no heap objects (`obj`), no `rcInc`/`rcDec`/`alloc`/`reuse`, no `jp`/`jmp`;
  - no runtime-shim calls (`lean_native_rt_*`) and no `extern` signatures;
  - types that are injective at the LLVM level (`tyInj`).
- Therefore, in the composed theorem, **the lowered code never touches the heap or reference counts**.
  The RC/heap reasoning of Track A is used only to justify the optimizer on such declarations.

### Assumptions stated as hypotheses (not checked)
- Oracle assumptions on the extern-call oracle `ext`: `ExtRename` (address-insensitive),
  `ExtNorm` (returns normalized values), `ExtOwnSig extSig ext` (respects the declared ownership
  signature), `ExternDet` (deterministic). They hold trivially for the extern-free oracle used in the witness.
- Run preconditions: `pipeOwnAdm` (well-formed heap, RC invariant, normalized env/heap, bound
  roots), `ObsClosed roots Q`, `bindParamList`, `ArgsLL`, `ArgsNorm`.

### Still trusted (outside this theorem)
- **The model of LLVM.** The theorem is about the Lean interpreter `LLVMAst.Eval` (`execFn`). Two things
  are trusted:
  - that it agrees with what `clang`/LLVM actually does with the emitted IR: optimization passes,
    instruction selection, undefined-behaviour exploitation, and the target ABI (the
    `lean-mlir`/`LNSym`/`sail-riscv` bridges cover only synchronized slices);
  - the textual printing of `LLVMAst` to `.ll`.
- **clang/LLVM, the assembler and the linker** (including symbol resolution and calling convention at link time).
- **The C runtime and shims** (`runtime/lean_native_rt.c`, `stock.c`, `__lnir_const_*`, the
  `RuntimeShimAbi` table). The ABI is checked only by `scripts/check_runtime_abi_sync.py` (a prototype
  sync, not a proof). The composed fragment excludes shim calls, but whole programs still link them.
- **FFI.** `@[extern]` and project FFI functions (`lean-sys`, `lean-ui`) are modeled only through the
  oracle `ext` and its assumptions. Their C implementations are trusted.
- **Floats.** `LNIR0` scalars are `i1/i8/i16/i32/i64/usize`. Floating-point values and operations
  are not modeled by this theorem.
- **Multithreaded reference counting.** `OmniEval` models single-threaded, positive reference
  counts (`rc ≥ 1`). Atomic/MT (`m_rc < 0`) transitions are not modeled.
- **Ingest (Track C, pending).** The theorem starts from an `LNIR0` module. The translation
  `LCNF (.impure) → LNIR0` (`LCNFIngest`) is not yet proven to preserve the meaning of Lean's
  compiler IR. So are the stock Lean front end and the LCNF pipeline that produces `.impure` LCNF.
- **The Lean kernel and the axiom base** `propext`, `Classical.choice`, `Quot.sound`. This is
  audited by `AxiomAudit.lean`. No `sorry`, `native_decide`, or new axioms are used.
- **The interpreter in place of the compiled binary at the top level.** Fuel is a lower bound on
  interpreter steps, not a statement about wall-clock time or stack size of the native binary.


<!-- ===== source: trackD/cov.txt ===== -->

Xxh64Slice: decls=56 trackA_S=42 (pipeOwnOK=true) optimized_lfModule=false wholeModule_pipeLowerOK=false trackB_optimized_closedSub=1 (callModOK∧lowers=true) chain(A∩B)=1 names=[l_Wave3Dogfood_Xxh64_mix64Word]
JsonTape: decls=66 trackA_S=50 (pipeOwnOK=true) optimized_lfModule=false wholeModule_pipeLowerOK=false trackB_optimized_closedSub=4 (callModOK∧lowers=true) chain(A∩B)=4 names=[l___private_JsonTape_0__Wave3Dogfood_Json_swarZeroByte, l___private_JsonTape_0__Wave3Dogfood_Json_swarHit, l_Wave3Dogfood_Json_verifyJsonlTape, l___private_JsonTape_0__Wave3Dogfood_Json_pack8]
SdfLayout: decls=54 trackA_S=33 (pipeOwnOK=true) optimized_lfModule=false wholeModule_pipeLowerOK=false trackB_optimized_closedSub=0 (callModOK∧lowers=true) chain(A∩B)=0 names=[]
HotPolyBenchmark: decls=12 trackA_S=12 (pipeOwnOK=true) optimized_lfModule=false wholeModule_pipeLowerOK=false trackB_optimized_closedSub=2 (callModOK∧lowers=true) chain(A∩B)=2 names=[l_hotCone, l_hotStep]
Wave1.R1: decls=32 trackA_S=28 (pipeOwnOK=true) optimized_lfModule=false wholeModule_pipeLowerOK=false trackB_optimized_closedSub=2 (callModOK∧lowers=true) chain(A∩B)=2 names=[l_mix3, l_pick]
Wave1.R2: decls=23 trackA_S=20 (pipeOwnOK=true) optimized_lfModule=false wholeModule_pipeLowerOK=false trackB_optimized_closedSub=0 (callModOK∧lowers=true) chain(A∩B)=0 names=[]
Wave1.R3: decls=30 trackA_S=30 (pipeOwnOK=true) optimized_lfModule=false wholeModule_pipeLowerOK=false trackB_optimized_closedSub=0 (callModOK∧lowers=true) chain(A∩B)=0 names=[]
Wave1.R4: decls=23 trackA_S=23 (pipeOwnOK=true) optimized_lfModule=false wholeModule_pipeLowerOK=false trackB_optimized_closedSub=0 (callModOK∧lowers=true) chain(A∩B)=0 names=[]


<!-- ===== source: trackD/cov2.txt ===== -->

Xxh64Slice: decls=56 trackA_S=42 wholeModule_pipeLowerOK=false chain(A∩B, old method)=1 pipeLowerFnOK=1 (direct recheck 1) names=[l_Wave3Dogfood_Xxh64_mix64Word]
JsonTape: decls=66 trackA_S=50 wholeModule_pipeLowerOK=false chain(A∩B, old method)=4 pipeLowerFnOK=4 (direct recheck 4) names=[l___private_JsonTape_0__Wave3Dogfood_Json_swarZeroByte, l___private_JsonTape_0__Wave3Dogfood_Json_swarHit, l_Wave3Dogfood_Json_verifyJsonlTape, l___private_JsonTape_0__Wave3Dogfood_Json_pack8]
SdfLayout: decls=54 trackA_S=33 wholeModule_pipeLowerOK=false chain(A∩B, old method)=0 pipeLowerFnOK=0 (direct recheck 0) names=[]
HotPolyBenchmark: decls=12 trackA_S=12 wholeModule_pipeLowerOK=false chain(A∩B, old method)=2 pipeLowerFnOK=2 (direct recheck 2) names=[l_hotCone, l_hotStep]
Wave1.R1: decls=32 trackA_S=28 wholeModule_pipeLowerOK=false chain(A∩B, old method)=2 pipeLowerFnOK=2 (direct recheck 2) names=[l_mix3, l_pick]
Wave1.R2: decls=23 trackA_S=20 wholeModule_pipeLowerOK=false chain(A∩B, old method)=0 pipeLowerFnOK=0 (direct recheck 0) names=[]
Wave1.R3: decls=30 trackA_S=30 wholeModule_pipeLowerOK=false chain(A∩B, old method)=0 pipeLowerFnOK=0 (direct recheck 0) names=[]
Wave1.R4: decls=23 trackA_S=23 wholeModule_pipeLowerOK=false chain(A∩B, old method)=0 pipeLowerFnOK=0 (direct recheck 0) names=[]
