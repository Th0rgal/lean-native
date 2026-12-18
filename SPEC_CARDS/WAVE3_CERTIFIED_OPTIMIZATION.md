# Spec Card — Wave 3 Certified Optimization (+ Wave 1b `AiPcc` join points)

- **Repository**: `Th0rgal/lean-native`
- **Base Commit**: `2c948e42325422f067cf25e30428027fa984060f` (`origin/main`, after #51)
- **Track**: `docs/wave3-spec-card`
- **Delivered by**: #32 (audit registration), #34 (benchmark gate), #37 (`DagEmbed`), #39 (`CtxFact`),
  #40 (`AiPcc` join points), #42 (gated landing), #43 (dogfood kernels), #47 (`auditCone`),
  #50 (sub-cone landing + ThinLTO hybrid bench), #51 (runtime shim inlining).
- **Covered files**:
  - `LeanNative/Transform/CertifiedGate.lean` — `CertifiedGate` (`maxWitnessSize`, `witnessSize`,
    `check`), `evalGate`, `withFallback`, `withAdmission`.
  - `LeanNative/Transform/CongruenceDag.lean` — two-polarity DAG congruence checker, `CtxFact`
    (`nonPoison`, `shiftLt`, `bitsLt`), `bitsUpper`, `dischargeCtx`, `ctxHolds`, `dagRewriteGate`.
  - `LeanNative/Transform/DagEmbed.lean` — `embed : Code → Option Embedded` (straight-line `i64`
    `LNIR0` into the DAG).
  - `LeanNative/Transform/DagLand.lean` — `backMap`, untrusted default producer, `landWith`,
    `proposeCode`, `landSubConesWith`, `proposeSubCones`, `subCones`, `landDagModule`.
  - `LeanNative/Transform/Firewall.lean` — kernel-reduction idioms (`Firewall`, `IndexedCut`,
    `runPow2`).
  - `LeanNative/Analysis/AiPcc.lean` (`LN-A2`) — `Tnum`, `WrappedInterval`, `StridedCong`,
    `Initialized`, reduced product `Abst`, `Wto`.
  - `LeanNative/Analysis/AiPccJoin.lean` — `JpCert`, single-pass checker `ana`, `certify`.
  - `LeanNative/Proofs/Passes/{CongruenceDagProofs,DagEmbedProofs,DagLandProofs,FirewallProofs,AiPccProofs,AiPccJoinProofs}.lean`.
  - `LeanNative/Driver/Optimize.lean` — `benchmarkGate`, `coneCertEligible`,
    `selectCertCandidates`, `wholeSampledDecl`, `fastCheckSubCones`, landing in `runOptimizeWith`.
  - `LeanNative/Proofs/AxiomAudit.lean` — `pureKernelTheorems`, `bvDecideTheorems`,
    `allowedPureAxioms`, `auditCone`.
  - `LeanNative/Tests/{Wave3GateTests,Wave3CtxFactTests,Wave3DagEmbedTests,Wave3LandTests,Wave3SubConeTests,AiPccJoinPointTests}.lean`.
  - `benchmarks/Wave3Dogfood/{Xxh64Slice,JsonTape,SdfLayout,Runner}.lean`, `README.md`,
    `receipts.json`.

### Spec Card: `lean-native optimize` certified landing (`lean-native@2c948e4`)

- **Intent & violation harm:** an untrusted producer (e-graph saturation, rewrite search, the
  built-in default producer) proposes faster `LNIR0`. Nothing it proposes may change observable
  behaviour. A wrong rewrite would ship silently wrong machine code (wrong hash, wrong parse,
  wrong pixel) with no trap. A rewrite with no measured win must not land either, because every
  landed cone becomes proof and review debt.

- **Pipeline (in order, each step fails closed):**
  1. `proposeSubCones` / `proposeCode` lower the producer's candidate back to `LNIR0` **without**
     checking it. This is what FastCheck and the benchmark measure.
  2. FastCheck: `wholeSampledDecl` declarations are sampled whole; every other declaration is
     checked by `fastCheckSubCones`, which samples the free `i64` inputs of each changed
     `subCones` element (256 samples) and fails closed when a changed sub-cone does not evaluate.
  3. `benchmarkGate`: `runs`, A/A pairs and A/B samples `≥ minBenchmarkRuns` (`= 11`),
     `errorCount = 0`, matching `workUnits` and `digest`, `abGainPermille > 0` and
     `abGainPermille ≥ 2 * aaSpreadPermille`.
  4. `landDagModule producer skip (gate.passed && benchmarked)` checks each certificate through
     `dagRewriteGate … withAdmission` and lands it through `backMap`. A declaration whose landed
     body is neither its ingested body nor its benchmarked proposal is re-landed with that
     declaration skipped, so only exactly-benchmarked code ships.
  5. `selectCertCandidates` emits certificates only when the gate passed, and only for
     `coneCertEligible` cones (sampled, all samples agreed, changed, scalar `i64` signature).

- **Requirement mapping:**
  - `bounded checker work` -> `CertifiedGate.evalGate` rejects `witnessSize w > maxWitnessSize`
    before `check` runs: `evalGate_rejects_oversized`, `evalGate_sound`
    (`CongruenceDagProofs.lean:30,34`).
  - `fallback is always sound` -> `withFallback_sound` (`CongruenceDagProofs.lean:41`):
    for reflexive `R` whose accepted checks imply `R`, `R input (withFallback …)`.
  - `benchmark admission precedes checking` -> `withAdmission_sound`, `withAdmission_false`
    (`DagLandProofs.lean:36,43`).
  - `two-polarity congruence` -> `Polarity.eqExact` / `Polarity.refines`,
    `wordRefines src tgt := src = .poison ∨ tgt = src`; `checkDagStep_sound`, `runTrace_sound`,
    `checkDagTrace_sound`, `dagRewriteGate_sound`, `demo_rewrite_certified`.
  - `contextual guard discharge` -> `CtxFact.{nonPoison,shiftLt,bitsLt}`, `bitsUpper_sound`,
    `dischargeCtx_sound`, `ctxHolds_sound`, `and_lowmask_eq`, `shift_bits`,
    `shift_mask_elim_discharged`, `freeze_shift_discharged`.
  - `LNIR0 ↔ DAG` -> `embed_sound`, `embed_gate_sound` (`DagEmbedProofs.lean`), `backMap_sound`,
    `backMap_embed_roundtrip`, `backMap_embed_equivOn` (`DagLandProofs.lean`).
  - `whole-cone landing` -> `landWith_sound` (`DagLandProofs.lean:254`): for inputs bound to
    `i64` words, `OmniEval … (landWith producer allowed c).code Q ↔ OmniEval … c Q`.
  - `sub-cone landing` -> `landSubConesWith_sound` (`DagLandProofs.lean:622`),
    `landSubConesWith_refinesOn`, `landSubConesWith_sound_prog`. This is **forward refinement**
    (`OmniEval … c Q → OmniEval … landed Q`, i.e. `RefinesOn`), not equivalence.
  - `module landing` -> `landDagModule_sound`, `landDagModule_refinesOn` (every declaration refined
    with all callees landed simultaneously), `landDagModule_none`.
  - `failed gate changes nothing` -> `landSubConesWith_not_admitted_landed`,
    `landDagModule_not_admitted` (`allowed = false` leaves `m.decls` unchanged).
  - `AiPcc join points (Wave 1b)` -> `ana_sound`, `certify_refines`, `certify_refines_top`,
    `Abst.widen_sound`, `AEnv.widen_sound`, `Abst.widen_rank` (`AiPccJoinProofs.lean`); lattice and
    CFG checker: `Abst.reduce_sound`, `Abst.join_sound`, `postFixB_sound`, `check_sound`,
    `checkAll_sound`, `checkAll_guards_hold` (`AiPccProofs.lean`).
  - `kernel-reduction idioms` -> `Firewall.iff`, `Firewall.mono`, `IndexedCut.chain_sound`,
    `ite_elim_imp_sound`, `bool_cond_elim_sound`, `runPow2_eq_iterN`, `runPow2Opt_fixed`
    (`FirewallProofs.lean`).

- **Reachable positive traces:**
  - `demo_rewrite_certified`: a context-discharged trace reduces root `8` to node `4` and
    `evalDag env demoDag 8 = evalDag env demoDag 4`.
  - `shift_mask_elim_discharged`: `x << ((y & 63) & 63) ⟶ x << (y & 63)` with no caller assumption.
  - `xxhRound_rewrite_accepted` / `xxhRound_rewrite_sound` (`DagEmbedProofs.lean`): the xxh64 round
    fragment embeds and a gate-checked rewrite of its root is accepted.
  - `witnessLoop_refines` (`AiPccJoinProofs.lean`): the `jp` / `jmp` shift-mask loop is certified,
    its guard elided, and the guard-free loop refines the original on every input;
    `doublingLoop_certified` converges only through widening; `termWitnessLoop_evaluates`.
  - `runPow2_reaches_1024` (`FirewallProofs.lean`).
  - End-to-end `runOptimizeWith` cases in `Wave3LandTests.lean` (certified + benchmark win lands
    and emits Stage-1 `@[csimp]`; failed certificate lands nothing) and sub-cone landing inside
    `jp`, `guard` and `cases` in `Wave3SubConeTests.lean`.
  - **Historical dogfood results** from [the #43 receipt](https://github.com/lfglabs-dev/lean-native/blob/3eeedc9161bb54eb406da90c01e60b649696ec79/benchmarks/Wave3Dogfood/receipts.json)
    (N = 11, all three targets passed the gate).

    | Target | Upstream | `@[csimp]` | A/A spread ‰ | A/B gain ‰ | Speedup |
    | :--- | :--- | :--- | ---: | ---: | ---: |
    | `Xxh64Slice` | `Th0rgal/lean-sys@661b5c7` `LeanSys/Hash.lean:71` (verbatim `xxh64Slice`) | `xxh64Slice_csimp`, `xxh64SliceShipped_csimp`, `xxh64SliceRef_csimp`, `readWord64LE_csimp` | 5 | 495 | 1.981× |
    | `JsonTape` | `Th0rgal/lean-sys@661b5c7` `LeanSys/Codec.lean:140` (indexer parameterized over the quote scanner) | `scanJsonQuote_csimp`, `indexJsonObject_csimp` | 7 | 277 | 1.383× |
    | `SdfLayout` | `Th0rgal/lean-ui@f86c2c4` `lean/LeanUI/Vulkan.lean:287` (verbatim `sdfRoundedRect16`) | `sdfRoundedRect16_csimp` | 1 | 380 | 1.614× |

    Supporting plain theorems: `xxh64Slice_eq_fast`, `mixWordsFast_eq`, `mixBlocksU_eq`,
    `readWord64U_eq`, `xxh64SliceRef_eq_shipped`, `isqrt_mul_self`, `outLenFast_eq`.

- **Epistemic boundary:**
  - **Proved (`kernel-checked`):** every theorem named in the mapping above that lives under
    `LeanNative/Proofs/**` is registered in `pureKernelTheorems` (420 entries at this commit, no
    duplicates; the audit throws on a duplicate) and depends only on `allowedPureAxioms =
    [propext, Classical.choice, Quot.sound]`. None is in `bvDecideTheorems` (16 entries, all
    pre-Wave 3). Per-module registrations: `CongruenceDagProofs` 21, `DagEmbedProofs` 15,
    `DagLandProofs` 54, `AiPccJoinProofs` 20. `auditCone` (#47) additionally walks the type,
    value, constructor and recursor-`all` edges of every registered theorem as defence in depth;
    `collectAxioms` stays authoritative. No new `TRUSTED.md` entry.
  - **Mutant-refuted:**
    - `xor_self_needs_ctx`: `x ^ x ⟶ 0` is only `.refines` without `nonPoison x`.
    - `symm_refines_unsound`: `.symm` at `.refines` is unsound and rejected.
    - `cong_freeze_refines_unsound`, `cong_freeze_split_rejected`: congruence through `freeze`
      is rejected unless exact and non-poison.
    - `oversized_witness_falls_back`: a valid but oversized trace is rejected and the root kept.
    - `shift_mask_elim_needs_shiftLt`: dropping the mask without a dischargeable `shiftLt` is
      rejected; it is wrong at `y = 64`.
    - `xxhRound_wrong_rewrite_rejected`, `embed_rejects_unsupported` (`DagEmbedProofs.lean`).
    - `mutant_mask127_guard_kept`, `mutant_forged_invariant_rejected`, `termMutantLoop_not_refines`
      (`AiPccJoinProofs.lean`); `mutant_and_bound_too_tight`, `mutant_ofNat_unclamped`,
      `mutant_wint_leB_swapped`, `mutant_open_cfg_rejected` (`AiPccProofs.lean`).
    - `iterN_misses_1024` (fuel shape matters).
  - **Unchecked (caller obligations & TCB):**
    - **The producer is untrusted, not verified.** Its rules (`cong`, `add_zero`, `band_idem`,
      `xor_self`, `xor_cancel`, `trans`, `shift_mask_elim`, `band_lowmask`) can propose anything;
      soundness comes only from the checker. `band_lowmask` never fires for `j = 6`, since a
      `& 63` may be the shift-amount mask.
    - **Benchmark gate is decided by measurement, not proof.** `benchmarkGate` is a pure function
      of the measured numbers (`Wave3GateTests.lean` pins it); the numbers themselves come from the
      host, the clock and the toolchain.
    - **Hybrid build layout.** The bench links `lnir.o` and the runtime shim as ThinLTO bitcode,
      but `stock.o` is compiled without `-flto` (`Optimize.lean:913-914`), so calls between stock
      C and native declarations stay cross-module. Measured gains are for that layout only.
    - **FastCheck is sampling.** It filters before benchmarking; it proves nothing. Correctness of
      what lands rests on the certificate check alone.
    - **Original measurement.** The table reports the #43 run on an Intel i7-7700 with
      Lean 4.36.0. The receipt was committed at `3eeedc9` and names `95f5ca9` as its base.
      The kernels were outside the Lake build and default axiom inventory at that time.
      The [current receipt](../benchmarks/Wave3Dogfood/receipts.json) records a separate
      run against the frozen kernel sources at `cc03c414`. Its measurements are host-specific.
    - **`JsonTape` is not verbatim upstream.** `indexJsonObjectWith` is the shipped indexer body
      with the quote scanner as a parameter; `ref` instantiates it with the recursive byte-wise
      scanner. The speedup is relative to that reference, not to the unmodified shipped function.
    - The certificate fingerprint written by `Optimize.lean` is a non-cryptographic FNV-1a hash
      (#47): it detects drift, not forgery.
  - **Outside scope:**
    - Non-`i64` widths in landing (`backMap` requires `dag.width = .i64`), floats, heap and
      `obj` code inside a cone (they bound sub-cones, they are never rewritten).
    - Equivalence for sub-cone landing (only `RefinesOn` is claimed).
    - Producer completeness, optimality, or that a landed cone is faster outside the benchmark.
    - `AiPcc` beyond `jp` / `jmp` cutpoints of a single declaration (no interprocedural invariants).
    - `@[implemented_by]` / `@[extern]` targets and recursor rule right-hand sides (not walked by
      `auditCone`).

## What is NOT done

- `docs/ROADMAP_V3.md` acceptance item 3 ("each dogfood target shows a measured speedup over the
  stock backend with the proof merged") is met by `@[csimp]` substitution in the stock compiler,
  not by `lean-native optimize` landing a `CongruenceDag` certificate on those kernels. No dogfood
  kernel is landed through `landDagModule` today.
- The opt-in `Wave3Dogfood` target audits the seven dogfood roots. Required CI does not
  yet enforce this separate audit or the `Wave3DogfoodTests` rejection suite.
- Search on `dgx-spark` / `colab:t4` (an external e-graph producer) is not wired; the only
  producer in-tree is the default rule set in `DagLand.lean`.
