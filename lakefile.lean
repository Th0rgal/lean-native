import Lake
open Lake DSL

package «lean-native» where
  version := v!"0.5.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require «lean-sys» from git
  "https://github.com/Th0rgal/lean-sys.git" @ "077775ba387f1eeb2976cb8763b4633b8d5ce313"

@[default_target]
lean_lib «LeanNativeCore» where
  roots := #[`LeanNative.Core]

@[default_target]
lean_lib «LeanNative» where
  roots := #[`LeanNative]
  globs := #[
    .one `LeanNative,
    .one `LeanNative.Core,
    .one `LeanNative.Spec,
    .one `LeanNative.SpecLocked,
    .one `LeanNative.Blake3,
    .one `LeanNative.Orchestrator,
    .submodules `LeanNative.IR,
    .submodules `LeanNative.Semantics,
    .submodules `LeanNative.Transform,
    .submodules `LeanNative.Backend,
    .submodules `LeanNative.Driver,
    .submodules `LeanNative.Frontend,
    .submodules `LeanNative.Runtime,
    .submodules `LeanNative.Proofs,
    .submodules `LeanNative.Plugins,
    .submodules `LeanNative.Spec
  ]

-- Full LeanNative test suite (non-default target: `lake build LeanNativeTests`).
lean_lib «LeanNativeTests» where
  roots := #[`LeanNativeTests]
  globs := #[.one `LeanNativeTests, .submodules `LeanNative.Tests]

-- Shadow-semantics checker fixtures (`lake env lean --run scripts/check_shadow_semantics.lean --self-test`).
-- Not a default target: built only by the shadow-semantics self-test step (`lake build ShadowFixtures`).
lean_lib «ShadowFixtures» where
  roots := #[`ShadowFixtures]
  globs := #[.andSubmodules `ShadowFixtures]

@[default_target]
lean_exe «lean-native-core» where
  root := `LeanNative.Driver.CoreMain
  supportInterpreter := false

@[default_target]
lean_exe «lean-native» where
  root := `LeanNative.Driver.Main
  supportInterpreter := true
