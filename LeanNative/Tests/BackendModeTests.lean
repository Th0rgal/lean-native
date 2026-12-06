import LeanNative.Driver.BackendMode

/-!
# Deterministic `BackendMode` Interoperability Tests (`--backend=lnir|lake-llvm|hybrid`)

Compile-time kernel `#guard` checks and deterministic IO assertions verifying:
1. CLI flag parsing for `--backend=lnir|lake-llvm|hybrid` and `--backend <mode>` (plus fail-closed
   errors on missing values, unknown modes, and conflicting repeated flags).
2. `lnir` dispatch: fails closed on unsupported declarations; succeeds with `fallback_decls = []`
   and `fully_proved_closure = true` when all declarations are proved natively.
3. `lake-llvm` dispatch: cleanly delegates every declaration to stock Lake/LLVM with
   `proved_decls = []`, `compiled_decls = []`, and `fully_proved_closure = false`.
4. `hybrid` dispatch: compiles supported declarations through verified `lnir` and routes
   unsupported ABI constructs to stock Lake/LLVM fallback, emitting exact structured JSON
   (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`).
-/

namespace LeanNative.Tests.BackendModeTests

open LeanNative.IR
open LeanNative.Driver

-- 1. Flag parsing across all 3 modes (equals form, split form, defaults, fail-closed errors).
#guard (parseBackendModeFlag []).toOption == some .lnir
#guard (parseBackendModeFlag ["--backend=lnir"]).toOption == some .lnir
#guard (parseBackendModeFlag ["--backend=lake-llvm"]).toOption == some .lakeLlvm
#guard (parseBackendModeFlag ["--backend=hybrid"]).toOption == some .hybrid
#guard (parseBackendModeFlag ["build-exe", "Foo.lean", "--backend", "lnir", "-o", "foo"]).toOption == some .lnir
#guard (parseBackendModeFlag ["build-exe", "Foo.lean", "--backend", "lake-llvm"]).toOption == some .lakeLlvm
#guard (parseBackendModeFlag ["build-exe", "Foo.lean", "--backend", "hybrid"]).toOption == some .hybrid
#guard (parseBackendModeFlag ["--backend=hybrid", "--backend", "hybrid"]).toOption == some .hybrid
#guard !(parseBackendModeFlag ["--backend"]).isOk
#guard !(parseBackendModeFlag ["--backend", "-o"]).isOk
#guard !(parseBackendModeFlag ["--backend=bogus"]).isOk
#guard !(parseBackendModeFlag ["--backend=lnir", "--backend=hybrid"]).isOk

private def allProvedDecls : List BackendDeclSummary := [
  { name := "addU64", proved := true, compiledNative := true },
  { name := "mulU64", proved := true, compiledNative := true }
]

private def mixedDecls : List BackendDeclSummary := [
  { name := "addU64", proved := true, compiledNative := true },
  { name := "rcHelper", proved := false, compiledNative := true },
  { name := "ioMain", proved := false, compiledNative := false, fallbackReason? := some "unsupported_llvm_call:lean_io_println" }
]

-- 2. `lnir` mode: succeeds on fully-supported module, fails closed on mixed module.
#guard (planBackendDispatch .lnir "ModOk" allProvedDecls).toOption == some {
  mode := .lnir
  moduleName := "ModOk"
  provedDecls := ["addU64", "mulU64"]
  compiledDecls := ["addU64", "mulU64"]
  fallbackDecls := []
  fullyProvedClosure := true
}
#guard !(planBackendDispatch .lnir "ModMixed" mixedDecls).isOk

-- 3. `lake-llvm` mode: delegates all declarations cleanly to stock Lake/LLVM.
#guard (planBackendDispatch .lakeLlvm "ModMixed" mixedDecls).toOption == some {
  mode := .lakeLlvm
  moduleName := "ModMixed"
  provedDecls := []
  compiledDecls := []
  fallbackDecls := ["addU64", "rcHelper", "ioMain"]
  fullyProvedClosure := false
}

-- 4. `hybrid` mode: compiles supported decls natively, falls back unsupported decls to Lake/LLVM.
private def hybridMixedReceipt : BackendReceipt :=
  match planBackendDispatch .hybrid "ModMixed" mixedDecls with
  | .ok r => r
  | .error _ => default

#guard hybridMixedReceipt.mode == .hybrid
#guard hybridMixedReceipt.provedDecls == ["addU64"]
#guard hybridMixedReceipt.compiledDecls == ["addU64", "rcHelper"]
#guard hybridMixedReceipt.fallbackDecls == ["ioMain"]
#guard hybridMixedReceipt.fullyProvedClosure == false

-- Hybrid over an all-proved module with zero fallbacks achieves `fully_proved_closure = true`.
#guard (planBackendDispatch .hybrid "ModOk" allProvedDecls).toOption.map (·.fullyProvedClosure) == some true

-- 5. Structured JSON receipt schema check (`proved_decls`, `compiled_decls`, `fallback_decls`, `fully_proved_closure`).
private def hybridJson : String := hybridMixedReceipt.toJson
#guard (hybridJson.splitOn "\"backend\":\"hybrid\"").length > 1
#guard (hybridJson.splitOn "\"proved_decls\":[\"addU64\"]").length > 1
#guard (hybridJson.splitOn "\"compiled_decls\":[\"addU64\",\"rcHelper\"]").length > 1
#guard (hybridJson.splitOn "\"fallback_decls\":[\"ioMain\"]").length > 1
#guard (hybridJson.splitOn "\"fully_proved_closure\":false").length > 1

-- 6. End-to-end module summarization + dispatch over an LNIRModule with scalar + unsupported external call.
private def scalarDecl : LNIRDecl := {
  name := "inc_u64"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.scalar (.binOp .add (.var 0) (.constU64 1))) (.ret 1)
  assurance := .verifiedKernelProof
}

private def externalFallbackDecl : LNIRDecl := {
  name := "call_ext"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "unmodeled_ffi_hook" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def sampleHybridMod : LNIRModule := {
  moduleName := "BackendModeFixture"
  decls := [scalarDecl, externalFallbackDecl]
}

private def modSummaries : List BackendDeclSummary :=
  summarizeModuleForBackend sampleHybridMod sampleHybridMod .x86_64 false

#guard !(planBackendDispatch .lnir sampleHybridMod.moduleName modSummaries).isOk
#guard (planBackendDispatch .lakeLlvm sampleHybridMod.moduleName modSummaries).toOption.map (·.fallbackDecls) ==
  some ["inc_u64", "call_ext"]
#guard (planBackendDispatch .hybrid sampleHybridMod.moduleName modSummaries).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64"], ["call_ext"], false)

-- 7. Anti-laundering: A_L1 (`unverifiedFallback`) & A_TEST (`tested`) declarations are rejected
--    fail-closed by `--backend=lnir` and routed to `fallback_decls` (`fully_proved_closure = false`)
--    by `--backend=hybrid`, even if `optMod` attempts to launder the assurance tag to `.verifiedKernelProof`.
private def assumedDecl : LNIRDecl := {
  scalarDecl with
  name := "assumed_l1"
  assurance := .unverifiedFallback
}

private def testedDecl : LNIRDecl := {
  scalarDecl with
  name := "tested_decl"
  assurance := .tested
}

private def launderedOptDecl : LNIRDecl := {
  assumedDecl with
  assurance := .verifiedKernelProof
}

private def rawAssuranceMod : LNIRModule := {
  moduleName := "AssuranceFixture"
  decls := [scalarDecl, assumedDecl, testedDecl]
}

private def optLaunderedMod : LNIRModule := {
  moduleName := "AssuranceFixture"
  decls := [scalarDecl, launderedOptDecl, testedDecl]
}

private def assuranceSummaries : List BackendDeclSummary :=
  summarizeModuleForBackend rawAssuranceMod optLaunderedMod .x86_64 false

#guard !(planBackendDispatch .lnir "AssuranceFixture" assuranceSummaries).isOk
#guard (planBackendDispatch .hybrid "AssuranceFixture" assuranceSummaries).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64"], ["assumed_l1", "tested_decl"], false)

-- 8. Intra-module sibling calls: `[f, g]` where `g` calls `f` passes `--backend=lnir`
--    with `proved_count = 2`, `fallback_count = 0`, `fully_proved_closure = true`.
private def siblingCallerDecl : LNIRDecl := {
  name := "call_inc_u64"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "inc_u64" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def siblingMod : LNIRModule := {
  moduleName := "SiblingCallFixture"
  decls := [scalarDecl, siblingCallerDecl]
}

private def siblingSummaries : List BackendDeclSummary :=
  summarizeModuleForBackend siblingMod siblingMod .x86_64 false

#guard (planBackendDispatch .lnir "SiblingCallFixture" siblingSummaries).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64", "call_inc_u64"], ["inc_u64", "call_inc_u64"], [], true)

end LeanNative.Tests.BackendModeTests
