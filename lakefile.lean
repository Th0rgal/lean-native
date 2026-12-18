import Lake
open Lake DSL

package «lean-native» where
  version := v!"2.0.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require «lean-sys» from git
  "https://github.com/Th0rgal/lean-sys.git" @ "077775ba387f1eeb2976cb8763b4633b8d5ce313"

/-- Clean CPU compiler core (`LCNF -> LNIR0 -> LLVMAst`, passes, hybrid linker, fast-check, lint).
    Links zero proof modules, zero test/mutant modules, zero EVM U256/storage bloat, and zero GPU stencils. -/
@[default_target]
lean_lib «LeanNative» where
  roots := #[`LeanNative]
  globs := #[
    .one `LeanNative,
    .one `LeanNative.Spec,
    .submodules `LeanNative.Dataflow,
    .submodules `LeanNative.IR,
    .submodules `LeanNative.Transform,
    .submodules `LeanNative.Backend,
    .submodules `LeanNative.Lint,
    .submodules `LeanNative.Driver
  ]

/-- Formal omni-semantics (`OmniEval`), `lnir_wp` tactic, pass/lowering soundness, Two-Mode Equivalence,
    two-sided mutants, and `#verify_lean_native_axioms` gate (`lake build LeanNativeProofs`). -/
lean_lib «LeanNativeProofs» where
  roots := #[`LeanNativeProofs]
  globs := #[
    .one `LeanNativeProofs,
    .submodules `LeanNative.Semantics,
    .submodules `LeanNative.Proofs
  ]

/-- Executable unit, differential, CLI, mutant, and `twins`/`TRUSTED.md` test suite (`lake build LeanNativeTests`). -/
lean_lib «LeanNativeTests» where
  roots := #[`LeanNativeTests]
  globs := #[
    .one `LeanNativeTests,
    .submodules `LeanNative.Tests
  ]

lean_lib «LeanNativeAMDGPU» where
  roots := #[`LeanNativeAMDGPU]
  globs := #[.one `LeanNativeAMDGPU, .submodules `LeanNative.AMDGPU]

/-- Opt-in Apple Metal 3.0 compute target (`lake build LeanNativeMetal`). -/
lean_lib «LeanNativeMetal» where
  roots := #[`LeanNativeMetal]
  globs := #[.one `LeanNativeMetal, .submodules `LeanNative.Metal]

/-- Opt-in NVIDIA CUDA PTX 8.0 compute target (`lake build LeanNativeCUDA`). -/
lean_lib «LeanNativeCUDA» where
  roots := #[`LeanNativeCUDA]
  globs := #[.one `LeanNativeCUDA, .submodules `LeanNative.CUDA]

/-- Opt-in OpenXLA StableHLO / Cloud TPU target (`lake build LeanNativeTPU`). -/
lean_lib «LeanNativeTPU» where
  roots := #[`LeanNativeTPU]
  globs := #[.one `LeanNativeTPU, .submodules `LeanNative.TPU]

/-- Opt-in direct binary SPIR-V 1.5 compute target (`lake build LeanNativeSPIRV`). -/
lean_lib «LeanNativeSPIRV» where
  roots := #[`LeanNativeSPIRV]
  globs := #[.one `LeanNativeSPIRV, .submodules `LeanNative.SPIRV]

/-- Opt-in GPU tensor tile primitives (Hopper `sm_90` / CDNA3 `gfx942`) and the unified
    `@[gpu_kernel]` host-launch DSL (`lake build LeanNativeGPU`). -/
lean_lib «LeanNativeGPU» where
  roots := #[`LeanNativeGPU]
  globs := #[.one `LeanNativeGPU, .submodules `LeanNative.GPU]

/-- Opt-in freestanding 32-bit embedded MCU target (`lake build LeanNativeEmbedded`). -/
lean_lib «LeanNativeEmbedded» where
  roots := #[`LeanNativeEmbedded]
  globs := #[.one `LeanNativeEmbedded, .submodules `LeanNative.Embedded]

/-- The recorded dogfood receipt, tracked so that editing it rebuilds `Wave3Dogfood.ReceiptGate`'s
    `#verify_wave3_receipt` checks. -/
input_file wave3DogfoodReceipts where
  path := "benchmarks/Wave3Dogfood/receipts.json"
  text := true

/-- Opt-in Wave 3 dogfood `@[csimp]` kernels, their axiom audit and the receipt gate
    (`lake build Wave3Dogfood`). Sources live in `benchmarks/Wave3Dogfood`. Each `Audit*` module
    imports one standalone kernel file plus `LeanNative.Proofs.AxiomAudit` and runs
    `#verify_lean_native_axioms for <module>`. Not a default target and imported by no `LeanNative`
    module, so the default `LeanNative` library and the `lean-native` executable link none of it. -/
lean_lib «Wave3Dogfood» where
  srcDir := "benchmarks"
  needs := #[wave3DogfoodReceipts]
  roots := #[`Wave3Dogfood]
  globs := #[
    .one `Wave3Dogfood.Xxh64Slice,
    .one `Wave3Dogfood.JsonTape,
    .one `Wave3Dogfood.SdfLayout,
    .one `Wave3Dogfood.AuditXxh64Slice,
    .one `Wave3Dogfood.AuditJsonTape,
    .one `Wave3Dogfood.AuditSdfLayout,
    .one `Wave3Dogfood.ReceiptGate
  ]

/-- Opt-in rejection tests for the dogfood audit and receipt gate (`lake build Wave3DogfoodTests`). -/
lean_lib «Wave3DogfoodTests» where
  srcDir := "benchmarks"
  needs := #[wave3DogfoodReceipts]
  roots := #[`Wave3DogfoodTests]
  globs := #[.one `Wave3Dogfood.AuditRejectionTests]

@[default_target]
lean_exe «lean-native» where
  root := `LeanNative.Driver.Main
  supportInterpreter := true
