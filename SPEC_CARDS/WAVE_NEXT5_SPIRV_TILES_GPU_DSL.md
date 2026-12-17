# Wave Next 5: SPIR-V 1.5 subset, integer tiles and `@[gpu_kernel]`

Repository: `lfglabs-dev/lean-native`, base `b0d32bc8754f4982c6f6bda44d9a2096a4869e87`.
Grammar: Khronos SPIRV-Headers `ce4f29cd5a7b810166292fcf2bb0f7fb9918c60e`,
899 instructions in the offline projection under `verification/spirv-grammar/`.

## Kernel-checked contracts

| Files | Observable contract and evidence |
| --- | --- |
| `LeanNative/SPIRV/{Syntax,Binary,Proofs}.lean` | `decodeInstrNonEmpty_append` preserves the suffix; `decodeInstrsAll_encodeInstrs` and `decodeSPV_roundtrip` require decodable instructions and representable lengths/bounds. `lock_spirv_opcode_count` locks 40 distinct constructors and selected numeric codes. The offline Python check compares 40 opcode and 37 enum values. |
| `LeanNative/SPIRV/Eval.lean`, `LeanNative/GPU/DSL.lean` | `spvVectorModule` emits Shader, Logical GLSL450, GLCompute entry 6, LocalSize 1x1x1, types, module variables and a single function. Dispatch uses one workgroup per lane. `spvVecAddModule_checked`, `lowerToSPIRV_vecAdd_checked` and `lowerToSPIRV_axpy_checked` establish validator acceptance (bound 64). `evalSpirvArtifact` decodes and checks the words before interpretation. `dec_axpy` covers every alpha, encoded as constant 20 with no launch override. `OpEntryPoint` retains its name words; the decoded auxiliary `entryName` field is empty. |
| `LeanNative/GPU/Tile/{Syntax,Eval,Proofs}.lean` | `wgmma_eq_tileGemm`, `mfma_eq_tileGemm` and `wgmma_agrees_with_cdna3_mfma` cover exact integer accumulation on the shared 16x16 region of Hopper 64x16 and CDNA3 16x16 tiles. `tmaCopyTile_eq_elementwise`, `tmaCopyTile_below` and `tmaCopyTile_above` give copy and frame behavior. `mbarrierTryWait_success` retires a ready matching phase. |
| `LeanNative/GPU/{Ref,DSL,LaunchProofs}.lean` | `#gpu_kernel` constructs tagged `vecAdd` and `axpy` declarations. `wellFormedLaunch` requires matching names, positive dimensions, exact coverage, equal lengths and disjoint regions. `launchRef` and Metal use signed modular `i32Wrap` arithmetic. `evalMetalBackend_vecAdd_eq_ref` and `evalMetalBackend_axpy_eq_ref` hold for all launches and alpha. Metal binds the grid position and axpy buffer slot 3 by lowered parameter name. CUDA emits register sigils directly in the DSL; `CUDA/Eval.lean` matches main. |

`LeanNative/Proofs/AxiomAudit.lean` and `LeanNative/Tests/WaveNext5SPIRVTilesDSLSpecLock.lean`
register all 153 public theorems under `LeanNative/SPIRV/` and `LeanNative/GPU/`.
The lock checks membership and transitive axioms against `propext`, `Classical.choice`, `Quot.sound`.

## Positive traces and counterexamples

- `evalSPIRVKernel_decodeSPV_vecAdd_witness`: `[10,20] + [3,7]` writes `[13,27]`.
  `badMagicModule_rejected`, `zeroWordCountModule_decodeSPV_none` (OpReturn, count zero),
  and `duplicateResultId_module_rejected` cover header, decoding and SSA failures.
  `constant_overwrites_seed` shows constant 42 replacing a pre-bound 1.
- `wgmma_mfma_witness`: the 2x2 product has rows `[19,22]`, `[43,50]`.
  `wgmmaBeforeWaitMutant_refuted` swaps only issue and parity wait; both traces contain
  commit and group wait. `staleTile_disagrees` separately compares copied and stale data.
- `vecAdd_crossBackend_agrees` and `axpy_i32_crossBackend_agrees` give `[40,-8]` and
  `[-12,12]` at alpha -3 on `canonLaunch`. `overflowLaunch_agrees` gives `[-1,2147483647]`
  at alpha 2 on all four backends. Four-way execution proofs cover these concrete cases only.
- `metalMissingParam_rejected` removes each scalar binding separately. `cudaSubMutant_disagrees`,
  `metalSubMutant_disagrees` and `spirvSubMutant_disagrees` replace add with subtract.
  `amdgpuBadEntryMutant_rejected` changes the LLVM function symbol itself.
- `aliasedOutLaunch_not_wellFormed` rejects overlapping output. `oobLaunch_not_wellFormed`
  rejects `shapeMismatchLaunch` (eight threads for four outputs); it is a shape check.

## Scope and unchecked assumptions

`checkSPIRVModule` checks the header, instruction word counts, SSA uniqueness and bounds.
The model uses a scalar invocation index and flat storage buffers. It does not establish full
SPIR-V typing, Vulkan layout or external `spirv-val` acceptance. The pre-Wave-2 `LLVMAst`
uses `.ccc`; `isAmdgpuKernel` checks the entry symbol, void return and parameter types
(three address-space-1 pointers, i32 index, optional i32 alpha), not LLVM `CallingConv`.
No device execution, hardware scheduling, floating-point tile semantics or compiler validation
is claimed. Backend failure yields `[]` without falling back to `launchRef`.

## Verification

```sh
turbo-lean build LeanNative lean-native LeanNativeProofs LeanNativeTests LeanNativeSPIRV LeanNativeGPU LeanNativeCUDA LeanNativeMetal
turbo-lean audit-spec --config turbo-lean.toml --no-daemon --no-telemetry LeanNative
./.lake/build/bin/lean-native lint --json
python3 scripts/check_spirv_grammar_sync.py --self-test && python3 scripts/check_spirv_grammar_sync.py
python3 scripts/check_lachesis_bridge_sync.py --self-test
python3 scripts/ci_classify.py --self-test
python3 -B verification/continuity/test_report.py
```
