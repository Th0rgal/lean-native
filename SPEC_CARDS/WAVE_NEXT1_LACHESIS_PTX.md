# Spec Card — Wave Next 1: Lachesis PTX Weak-Memory Bridge

- **Repository**: `lfglabs-dev/lean-native`
- **Base Commit**: `d6a2a875b2836ee4a0664231c57f28be51a6629e` (`origin/main`)
- **Track**: `feat/wave1-lachesis-ptx-bridge`
- **Covered files**: `LeanNative/CUDA/LachesisBridge.lean`, `LeanNative/Tests/WaveNext1LachesisSpecLock.lean`, `LeanNativeCUDA.lean`, `LeanNativeTests.lean`, `LeanNativeProofs.lean`, `LeanNative/Proofs/AxiomAudit.lean`, `scripts/check_lachesis_bridge_sync.py`, `verification/lachesis-bridge/` (`LachesisBridge.lean`, `LachesisBridge/MirroredModel.lean`, `LachesisBridge/Bridge.lean`), `.github/workflows/roadmap-conformance.yml`. `LeanNative/CUDA/Syntax.lean` and `LeanNative/CUDA/Eval.lean` are covered only through the byte-identical `MirroredModel.lean` slices.

**Claim.** The bridge translates two concrete CUDA exchange bodies into upstream `builtin-pb/lachesis` rev `52a52d7825e892590faa7e020fa6247598e65591` (`subDir = Lachesis`). For one CTA of two lanes, the synchronized program is safe and the barrier-free program is unsafe. The repository evaluator proves:
- `barExchangeKernel` (shared store, `barSync 0`, read the partner slot, global store) is evaluated by `evalPTXKernel` at one CTA of two threads to `[1, 0]` (`barExchangeKernel_eval`; `decide +kernel`);
- `dropBarExchangeKernel` (the `barSync 0` removed) is refuted by the evaluator's race detector as `.dataRace .shared 8` (`dropBarExchangeKernel_race`);
- `mapDoubleKernel` (the Wave 2 `map` shape, no shared memory / barrier) evaluates to `[6, 10]` (`mapDoubleKernel_eval`);
- `drf_cta_serial_equivalence`: every epoch-checked single-CTA `evalPTXKernel` success (which requires no data race and all active lanes rendezvousing before an epoch reset) has a `runCTA` serial execution with identical global bytes, for every kernel, lane count, fuel and heap.

**Bridge (`verification/lachesis-bridge`, toolchain `leanprover/lean4:v4.35.0`).**
- `MirroredModel.lean` embeds byte-identical slices of `LeanNative/CUDA/{Syntax,Eval,LachesisBridge}.lean` (three slices, SHA-256 pinned by `scripts/check_lachesis_bridge_sync.py`).
- `LachesisBridge/Bridge.lean` checks `body.mapM translate` against each lane's code. Both lanes use `%tid.x`, distinct 8-byte shared slots relocated by 1024, and a separate zeroed 16-byte output allocation. Each reaches `bar.sync 0` at pc 3 and then reads the peer slot.
- `exchange_fit` and `exchange_safe : Exchange.Safe` discharge the launch, progress, seven-step bound, fault and hang obligations. `exchange_realizable` applies `Lachesis.Exist.realizable_of_safe` for an admitted complete execution; `exchange_serial` applies `Lachesis.Exist.serial_of_safe` for a complete ranked serial execution.
- `DropBar` removes only pc 3. `drop_admitted` and `drop_race` exhibit an admitted racing prefix (lane 0 writes, lane 1 reads), proving `drop_unsafe : ¬DropBar.Safe`. The evaluator reports the other conflicting slot, at offset 8.
- `LachesisBridge.lean` audits every `bridgedTheorems` entry with `#verify_lachesis_bridge_axioms`: zero `sorryAx`, `native_decide`, custom axioms; axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}; at least 8 unique theorems required.
- `scripts/check_lachesis_bridge_sync.py` checks upstream rev pin, the `serial_of_safe`/`realizable_of_safe` upstream snippet SHA-256, slice byte-identity, forbidden tokens (`trustCompiler`, `ofReduceBool`), and `bridgedTheorems.Nodup` with count ≥ 8; `--self-test` checks drift/mutation rejection; wired into `.github/workflows/roadmap-conformance.yml` (`formal-bridge-sync`).

**Epistemic boundary.**
- `exchange_bridge` combines the checked instruction correspondence and Lachesis results with the evaluator's concrete `runCTA` witness and race report. The output `[1, 0]` is proved on the evaluator side only. No general decoder, cross-model simulation, or equality of all admitted outcomes is claimed. Doubling covers instruction translation and evaluator output only.
- Both `.github/workflows/ci.yml` (`tier1-bridges`) and roadmap conformance run the Python sync checks. The Lean axiom audit runs when building the explicit `LachesisBridge` target.
