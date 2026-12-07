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

-- 9. Monotone callee-closure fixed point in `--backend=hybrid`:
--    When `f` falls back (e.g., `.tested` or unsupported external call), any proved caller `g` of `f`
--    (and transitive caller `k` of `g`) MUST also fall back so `emitLLVMOptimized` over the compiled
--    subset emits zero `call void @llvm.trap()` instructions.
private def callTestedDecl : LNIRDecl := {
  name := "call_tested_decl"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "tested_decl" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def callTransitiveDecl : LNIRDecl := {
  name := "call_transitive_decl"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "call_tested_decl" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def testedCalleePairMod : LNIRModule := {
  moduleName := "TestedCalleePair"
  decls := [testedDecl, callTestedDecl]
}

private def testedCalleePairSummaries : List BackendDeclSummary :=
  summarizeModuleForBackend testedCalleePairMod testedCalleePairMod .x86_64 false

#guard (planBackendDispatch .hybrid "TestedCalleePair" testedCalleePairSummaries).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some ([], [], ["tested_decl", "call_tested_decl"], false)

private def transitiveFallbackMod : LNIRModule := {
  moduleName := "TransitiveFallbackFixture"
  decls := [scalarDecl, testedDecl, callTestedDecl, callTransitiveDecl]
}

private def transitiveFallbackSummaries : List BackendDeclSummary :=
  summarizeModuleForBackend transitiveFallbackMod transitiveFallbackMod .x86_64 false

private def transitiveHybridReceipt : BackendReceipt :=
  match planBackendDispatch .hybrid "TransitiveFallbackFixture" transitiveFallbackSummaries with
  | .ok r => r
  | .error _ => default

#guard transitiveHybridReceipt.provedDecls == ["inc_u64"]
#guard transitiveHybridReceipt.compiledDecls == ["inc_u64"]
#guard transitiveHybridReceipt.fallbackDecls == ["tested_decl", "call_tested_decl", "call_transitive_decl"]
#guard transitiveHybridReceipt.fullyProvedClosure == false

private def transitiveNativeOptMod : LNIRModule :=
  { transitiveFallbackMod with
    decls := transitiveFallbackMod.decls.filter fun d => transitiveHybridReceipt.compiledDecls.contains d.name }

#guard (LeanNative.Backend.LLVM.findUnsupportedLLVMCallWith? false transitiveNativeOptMod .x86_64).isNone
private def transitiveNativeSigs : List (String × List LNIRType × LNIRType) :=
  LeanNative.Backend.LLVM.localScalarSigsOfModule transitiveNativeOptMod
#guard transitiveNativeOptMod.decls.all fun d =>
  ((LeanNative.Backend.LLVM.emitDeclLLVM true d .x86_64 transitiveNativeSigs).splitOn "call void @llvm.trap()").length == 1
private def transitiveNativeIr : String :=
  LeanNative.Backend.LLVM.emitLLVMOptimized transitiveNativeOptMod .x86_64
#guard (transitiveNativeIr.splitOn "@inc_u64(").length > 1
#guard (transitiveNativeIr.splitOn "@call_tested_decl(").length == 1
#guard (transitiveNativeIr.splitOn "@call_transitive_decl(").length == 1

-- Caller of an unsupported-extern declaration also cascades to `fallback_decls`.
private def callExtCallerDecl : LNIRDecl := {
  name := "call_ext_caller"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "call_ext" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def extCascadeMod : LNIRModule := {
  moduleName := "ExtCascadeFixture"
  decls := [scalarDecl, externalFallbackDecl, callExtCallerDecl]
}

private def extCascadeSummaries : List BackendDeclSummary :=
  summarizeModuleForBackend extCascadeMod extCascadeMod .x86_64 false

#guard (planBackendDispatch .hybrid "ExtCascadeFixture" extCascadeSummaries).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64"], ["call_ext", "call_ext_caller"], false)

-- 10. Separate `isProved` from `isCompilableNative`:
--     `A_L2` (`translationValidated`) fails closed under `--backend=lnir`, while `--backend=hybrid`
--     compiles it natively (`compiledDecls`) WITHOUT claiming `proved` (`fullyProvedClosure = false`).
private def tvL2Decl : LNIRDecl := {
  scalarDecl with
  name := "tv_l2_decl"
  assurance := .translationValidated
}

private def mixedL3L2Mod : LNIRModule := {
  moduleName := "MixedL3L2Fixture"
  decls := [scalarDecl, tvL2Decl]
}

#guard !(planBackendDispatch .lnir "MixedL3L2Fixture"
  (summarizeModuleForBackend mixedL3L2Mod mixedL3L2Mod .x86_64 false .lnir)).isOk
#guard (planBackendDispatch .hybrid "MixedL3L2Fixture"
  (summarizeModuleForBackend mixedL3L2Mod mixedL3L2Mod .x86_64 false .hybrid)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64", "tv_l2_decl"], [], false)

-- 11. `HybridFallback` ABI/layout guards under `--backend=hybrid`:
--     `initialize_*` symbols and ctor-scalar-layout RC-ADT decls route cleanly to `fallback_decls`.
private def initSymDecl : LNIRDecl := {
  scalarDecl with
  name := "initialize_Demo"
}

private def ctorScalarDecl : LNIRDecl := {
  name := "ctor_with_scalar"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .objPtr
  body := .letBind 1 .objPtr (.allocCtor 0 [] [0]) (.ret 1)
  assurance := .tested
}

private def hybridAbiGuardMod : LNIRModule := {
  moduleName := "HybridAbiGuardFixture"
  decls := [scalarDecl, initSymDecl, ctorScalarDecl]
}

#guard (planBackendDispatch .hybrid "HybridAbiGuardFixture"
  (summarizeModuleForBackend hybridAbiGuardMod hybridAbiGuardMod .x86_64 true .hybrid true)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64"], ["initialize_Demo", "ctor_with_scalar"], false)

-- 12. Bug A: `classifyIngestedStage1BModule` requires an EXACT direct uncompressed
--     `RealLCNFBridge.lowerRealLCNFDecl` witness:
--     - Untouched pure Stage 1B `addOne` matching its witness IS stamped `.verifiedKernelProof`.
--     - TV-compressed (`compressScalarCode`) decl whose body diverges from its witness stays `.tested`.
--     - `JpOutline`-outlined decl (missing witness / modified body) and synthesized `JpOutline` helper
--       (`addOne__jp_0`, absent from `directWitnesses`) BOTH stay `.tested` (never in `proved_decls`).
private def rawAddOneWitness : LNIRDecl := {
  name := "l_addOne"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.scalar (.constU64 1))
    (.letBind 2 .i64 (.scalar (.binOp .add (.var 0) (.var 1))) (.ret 2))
  assurance := .tested
}

private def tvCompressedDecl : LNIRDecl := {
  name := "l_compressed"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 2 .i64 (.scalar (.binOp .add (.var 0) (.constU64 1))) (.ret 2)
  assurance := .tested
}

private def tvCompressedWitness : LNIRDecl := {
  tvCompressedDecl with
  body := .letBind 1 .i64 (.scalar (.constU64 1))
    (.letBind 2 .i64 (.scalar (.binOp .add (.var 0) (.var 1))) (.ret 2))
}

private def jpOutlinedMainDecl : LNIRDecl := {
  name := "l_jpMain"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "l_jpMain__jp_0" [0] .i64) (.ret 1)
  assurance := .tested
}

private def jpOutlinedHelperDecl : LNIRDecl := {
  name := "l_jpMain__jp_0"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.scalar (.binOp .add (.var 0) (.constU64 1))) (.ret 1)
  assurance := .tested
}

private def stage1BClassifyMod : LNIRModule := {
  moduleName := "Stage1BWitnessFixture"
  decls := [rawAddOneWitness, tvCompressedDecl, jpOutlinedMainDecl, jpOutlinedHelperDecl]
}

private def stage1BClassifiedMod : LNIRModule :=
  classifyIngestedStage1BModule false [rawAddOneWitness, tvCompressedWitness] stage1BClassifyMod

#guard (stage1BClassifiedMod.decls.find? (·.name == "l_addOne")).map (·.assurance) == some .verifiedKernelProof
#guard (stage1BClassifiedMod.decls.find? (·.name == "l_compressed")).map (·.assurance) == some .tested
#guard (stage1BClassifiedMod.decls.find? (·.name == "l_jpMain")).map (·.assurance) == some .tested
#guard (stage1BClassifiedMod.decls.find? (·.name == "l_jpMain__jp_0")).map (·.assurance) == some .tested
#guard (planBackendDispatch .hybrid "Stage1BWitnessFixture"
  (summarizeModuleForBackend stage1BClassifiedMod stage1BClassifiedMod .x86_64 false .hybrid)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["l_addOne"], ["l_addOne"], ["l_compressed", "l_jpMain", "l_jpMain__jp_0"], false)

-- 13. Bug B: `proved_decls` must be closed under proved callees via monotone greatest fixed point:
--     - Under `--backend=hybrid`, an `A_L3` caller invoking an `A_L2` native callee compiles natively
--       (`compiled_decls` contains both) while NEITHER appears in `proved_decls`!
--     - Transitive 2-hop callers of `A_L2` are also dropped from `proved_decls`, while independent
--       `inc_u64` stays in `proved_decls`.
--     - Under `--backend=lnir --allow-rc-adt-llvm`, an `A_L3` caller invoking an opted-in `.tested`
--       RC-ADT callee compiles natively (`compiled_decls` contains both) with `proved_decls = []`.
private def callTvL2Decl : LNIRDecl := {
  name := "call_tv_l2"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "tv_l2_decl" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def callTvL2Hop2Decl : LNIRDecl := {
  name := "call_tv_l2_hop2"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "call_tv_l2" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def l3CallsL2PairMod : LNIRModule := {
  moduleName := "L3CallsL2Pair"
  decls := [tvL2Decl, callTvL2Decl]
}

#guard (planBackendDispatch .hybrid "L3CallsL2Pair"
  (summarizeModuleForBackend l3CallsL2PairMod l3CallsL2PairMod .x86_64 false .hybrid)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some ([], ["tv_l2_decl", "call_tv_l2"], [], false)

private def l3CallsL2TransitiveMod : LNIRModule := {
  moduleName := "L3CallsL2Transitive"
  decls := [scalarDecl, tvL2Decl, callTvL2Decl, callTvL2Hop2Decl]
}

#guard (planBackendDispatch .hybrid "L3CallsL2Transitive"
  (summarizeModuleForBackend l3CallsL2TransitiveMod l3CallsL2TransitiveMod .x86_64 false .hybrid)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64", "tv_l2_decl", "call_tv_l2", "call_tv_l2_hop2"], [], false)

private def rcOptInCalleeDecl : LNIRDecl := {
  name := "rc_opt_in_callee"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .objPtr (.allocCtor 0 [] [])
    (.decRef 1 1 (.letBind 2 .i64 (.scalar (.binOp .add (.var 0) (.constU64 1))) (.ret 2)))
  assurance := .tested
}

private def callRcOptInDecl : LNIRDecl := {
  name := "call_rc_opt_in"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "rc_opt_in_callee" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def l3CallsRcOptInMod : LNIRModule := {
  moduleName := "L3CallsRcOptIn"
  decls := [rcOptInCalleeDecl, callRcOptInDecl]
}

#guard (planBackendDispatch .lnir "L3CallsRcOptIn"
  (summarizeModuleForBackend l3CallsRcOptInMod l3CallsRcOptInMod .x86_64 true .lnir)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some ([], ["rc_opt_in_callee", "call_rc_opt_in"], [], false)

-- 14. Exhaustive positive Stage-1B whitelist: even with an identical witness, declarations using
--     `.constU256`, `.parFor`, or `_lean_native_lib_*` names are never stamped `.verifiedKernelProof`.
private def u256ConstDecl : LNIRDecl := {
  name := "l_u256_const"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .u256 (.constU256 UInt256.zero) (.ret 0)
  assurance := .tested
}

private def libCopyDecl : LNIRDecl := {
  rawAddOneWitness with
  name := "_lean_native_lib_addOne"
}

private def parForDecl : LNIRDecl := {
  name := "l_par_for"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .parFor 0 0 [0] .i64 .zipAdd (.ret 0)
  assurance := .tested
}

#guard (classifyIngestedStage1BDecl false [u256ConstDecl] u256ConstDecl).assurance == .tested
#guard (classifyIngestedStage1BDecl false [libCopyDecl] libCopyDecl).assurance == .tested
#guard (classifyIngestedStage1BDecl false [parForDecl] parForDecl).assurance == .tested

-- 15. [P0-1] `WholeModuleClosure.isSafeLocalSym` (Mutant M3) & reserved C/LLVM symbol guards:
--     `lean_*`, `_lean_*`, `leansys_*`, `llvm.*`, init/closed symbols, and libc/entrypoint names
--     (`main`, `malloc`, `free`, `abort`, etc.) are rejected fail-closed in `--backend=lnir` and
--     routed to `fallback_decls` (along with any callers) in `--backend=hybrid`.
#guard isSafeUserNativeSymbol "l_addOne"
#guard !isSafeUserNativeSymbol ""
#guard !isSafeUserNativeSymbol "lean_native_unbox_u64"
#guard !isSafeUserNativeSymbol "lean_native_rt_uint64_mix_hash"
#guard !isSafeUserNativeSymbol "_lean_main"
#guard !isSafeUserNativeSymbol "_lean_native_lib_addOne"
#guard !isSafeUserNativeSymbol "leansys_select_isa"
#guard !isSafeUserNativeSymbol "llvm.trap"
#guard !isSafeUserNativeSymbol "malloc"
#guard !isSafeUserNativeSymbol "main"
#guard !isSafeUserNativeSymbol "initialize_Demo"

private def spoofUnboxDecl : LNIRDecl := {
  scalarDecl with
  name := "lean_native_unbox_u64"
}

private def callSpoofDecl : LNIRDecl := {
  name := "call_spoof"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "lean_native_unbox_u64" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def spoofMod : LNIRModule := {
  moduleName := "SpoofFixture"
  decls := [scalarDecl, spoofUnboxDecl, callSpoofDecl]
}

#guard (checkModuleSymbolsSafeAndDistinct spoofMod).isSome
#guard !(planBackendDispatch .lnir "SpoofFixture"
  (summarizeModuleForBackend spoofMod spoofMod .x86_64 false .lnir)).isOk
#guard (planBackendDispatch .hybrid "SpoofFixture"
  (summarizeModuleForBackend spoofMod spoofMod .x86_64 false .hybrid)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64"], ["lean_native_unbox_u64", "call_spoof"], false)

-- 16. [P0-2] Pairwise-distinct lowered symbols (`HetModuleCallees` `a.sym != b.sym`):
--     Duplicate declaration names are rejected fail-closed in `--backend=lnir` and `checkModuleSymbolsSafeAndDistinct`,
--     never stamped `.verifiedKernelProof`, and routed to `fallback_decls` in `--backend=hybrid`.
private def dupPureF1 : LNIRDecl := {
  scalarDecl with
  name := "dup_f"
}

private def dupPureF2 : LNIRDecl := {
  name := "dup_f"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.scalar (.binOp .add (.var 0) (.constU64 2))) (.ret 1)
  assurance := .verifiedKernelProof
}

private def dupPureMod : LNIRModule := {
  moduleName := "DupPureFixture"
  decls := [scalarDecl, dupPureF1, dupPureF2]
}

#guard duplicateDeclNames dupPureMod.decls == ["dup_f"]
#guard (checkModuleSymbolsSafeAndDistinct dupPureMod).isSome
#guard !(planBackendDispatch .lnir "DupPureFixture"
  (summarizeModuleForBackend dupPureMod dupPureMod .x86_64 false .lnir)).isOk
#guard (planBackendDispatch .hybrid "DupPureFixture"
  (summarizeModuleForBackend dupPureMod dupPureMod .x86_64 false .hybrid)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64"], ["dup_f", "dup_f"], false)

private def dupTestedPairMod : LNIRModule := {
  moduleName := "DupTestedFixture"
  decls := [{ dupPureF1 with assurance := .tested }, { dupPureF2 with assurance := .tested }]
}

#guard (classifyIngestedStage1BModule false [dupPureF1] dupTestedPairMod).decls.all (·.assurance == .tested)

-- 17. [P1-1] `LLVM.sanitizeSymbol` collision detection (`"a.b"` vs `"a_b"`):
--     - Both `"a.b"` and `"a_b"` sanitize to `@a_b`, so `duplicateDeclNames` flags both,
--       `--backend=lnir` and `checkModuleSymbolsSafeAndDistinct` reject fail-closed, and
--       `--backend=hybrid` routes both (plus any caller) to `fallback_decls` (preventing
--       an `A_L3` `"a.b"` from emitting `@a_b` and hijacking an `A_L1` `"a_b"`!).
private def sanDotDecl : LNIRDecl := {
  scalarDecl with
  name := "a.b"
  assurance := .verifiedKernelProof
}

private def sanUnderDecl : LNIRDecl := {
  scalarDecl with
  name := "a_b"
  assurance := .verifiedKernelProof
}

private def sanUnderL1Decl : LNIRDecl := {
  scalarDecl with
  name := "a_b"
  assurance := .unverifiedFallback
}

private def callSanDotDecl : LNIRDecl := {
  name := "call_san_dot"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .letBind 1 .i64 (.call "a.b" [0] .i64) (.ret 1)
  assurance := .verifiedKernelProof
}

private def sanDupMod : LNIRModule := {
  moduleName := "SanDupFixture"
  decls := [sanDotDecl, sanUnderDecl]
}

private def sanLaunderMod : LNIRModule := {
  moduleName := "SanLaunderFixture"
  decls := [scalarDecl, sanDotDecl, sanUnderL1Decl, callSanDotDecl]
}

#guard duplicateDeclNames sanDupMod.decls == ["a.b", "a_b"]
#guard (checkModuleSymbolsSafeAndDistinct sanDupMod).isSome
#guard !(planBackendDispatch .lnir "SanDupFixture"
  (summarizeModuleForBackend sanDupMod sanDupMod .x86_64 false .lnir)).isOk
#guard (planBackendDispatch .hybrid "SanLaunderFixture"
  (summarizeModuleForBackend sanLaunderMod sanLaunderMod .x86_64 false .hybrid)).toOption.map
  (fun r => (r.provedDecls, r.compiledDecls, r.fallbackDecls, r.fullyProvedClosure)) ==
  some (["inc_u64"], ["inc_u64"], ["a.b", "a_b", "call_san_dot"], false)

-- [P1-2] `emitLLVMFreestanding?` fails closed on reserved (`main`) and sanitized-colliding modules.
private def freeMainMod : LNIRModule := {
  moduleName := "FreeMainFixture"
  decls := [{ scalarDecl with name := "main" }]
}
#guard !(LeanNative.Backend.LLVM.emitLLVMFreestanding? freeMainMod .thumbv6m true).isOk
#guard !(LeanNative.Backend.LLVM.emitLLVMFreestanding? sanDupMod .thumbv6m true).isOk

-- User identifiers like `def is_closed_form` (`l_is__closed__form`) stay safe, while Lean's
-- compiler-generated closed terms (`l_foo___closed_0`, `...___closed__0`) remain rejected.
#guard isSafeUserNativeSymbol "l_is__closed__form" == true
#guard isSafeUserNativeSymbol "is_closed_form" == true
#guard isSafeUserNativeSymbol "l_foo___closed_0" == false
#guard isSafeUserNativeSymbol "l_foo___closed__0_value" == false
#guard isSafeUserNativeSymbol "l_foo___closed__0_once" == false
#guard isSafeUserNativeSymbol "l___private_Foo_0__initFn___closed__0_00___x40_Foo_hyg_2_" == false
#guard isSafeUserNativeSymbol "lp_con_x2dleche_ConLeche_Level_rest___closed__0" == false

end LeanNative.Tests.BackendModeTests
