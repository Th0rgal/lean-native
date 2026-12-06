import LeanNative

namespace LeanNative.Driver

open LeanNative.IR
open LeanNative.IR.Codec
open LeanNative.Proofs
open LeanNative.Transform
open LeanNative.Backend.LLVM
open LeanNative.Backend.GPUIR
open LeanNative.Backend.MLIRGPU
open LeanNative.Backend.Metal
open LeanNative.Backend.Hybrid
open LeanNative.Backend.FastCheck
open LeanNative.Driver.CoreCLI

def frontendHook (allowRcAdt : Bool := false) : Option (String → TargetArch → IO LNIRModule) :=
  some (fun path arch => do
    let m ← ingestLeanSourceFile path path arch allowRcAdt
    pure (classifyIngestedStage1BModule allowRcAdt m))

def runBuildExe (args : List String) : IO UInt32 := do
  -- one resolved input (conflicting selectors are a hard error); `--lnir` is not a `.lean` source
  let sel ← resolveInput args
  let inFile := sel.path
  if sel.flag == "--lnir" then throw <| IO.userError "[lean-native] build-exe: --lnir is unsupported; pass a <file.lean> source"
  if inFile.isEmpty then
    IO.eprintln "[lean-native] Error: build-exe requires a <file.lean> input path"
    return 1
  let outBin := findFlagValue args "-o" "a.out"
  let optLevel := findFlagValue args "--opt" "-O3"
  let receiptPath := findFlagValue args "--backend-receipt" ""
  let (optMod, lnirLlPath, receipt) ← buildNativeExecutableWithBackend inFile outBin optLevel args
  if !receiptPath.isEmpty then
    IO.FS.writeFile receiptPath (receipt.toJson ++ "\n")
  if hasFlag args "--json" || receipt.mode == .hybrid then
    IO.println receipt.toJson
  else
    IO.println s!"[lean-native] Built native executable {outBin} from {inFile} (backend={receipt.mode}, native={optMod.decls.length}, fallback={receipt.fallbackDecls.length}, IR={lnirLlPath})"
  return 0

def runAuditAxioms (args : List String) : IO UInt32 := do
  let jsonFlag := hasFlag args "--json"
  let report := verifiedAxiomAuditReport
  if jsonFlag then
    IO.println report.toJson
  else
    IO.println report.formatSummary
  return if report.passed then 0 else 1

def runTurboStatus : IO UInt32 := do
  let ok ← runFastCheckBridgeSelfTest
  IO.println s!"[lean-native] In-Process FastCheck & BLAKE3: {if ok then "PASSED" else "FAILED"}"
  return if ok then 0 else 1

/-- End-to-end executable test for `--backend=lnir|lake-llvm|hybrid` on a real `.lean` file
    containing `def addOne (x : UInt64) : UInt64 := x + 1` and `def main : IO Unit := IO.println "hello"`.
    Spawns the built `lean-native` binary per mode so each invocation tests real CLI flag parsing
    and runs `Lean.Elab.runFrontend` in a clean process. -/
def runBackendModeExeSelfTest : IO Bool := do
  let tmpBase := ((← IO.getEnv "TMPDIR").getD "/tmp")
  let tmpRoot := if tmpBase.isEmpty then "/tmp" else tmpBase
  let nonce ← IO.monoNanosNow
  let workDir := System.FilePath.mk s!"{tmpRoot}/lean-native-backend-selftest-{nonce}"
  let selfBin := (← IO.appPath).toString
  IO.FS.createDirAll workDir
  try
    let srcPath := (workDir / "HelloHybrid.lean").toString
    IO.FS.writeFile srcPath
      "@[noinline] def addOne (x : UInt64) : UInt64 := x + 1\ndef main : IO Unit := IO.println s!\"{addOne 41}\"\n"
    -- 1. `--backend=lnir` must fail closed on `def main : IO Unit`
    let lnirOut ← IO.Process.output {
      cmd := selfBin
      args := #["build-exe", srcPath, "--backend=lnir", "-o", (workDir / "hello_lnir").toString]
    }
    if lnirOut.exitCode == 0 then
      IO.eprintln "[backend-selftest] FAIL: --backend=lnir unexpectedly accepted IO main"
      return false
    -- 2. `--backend=lake-llvm` must compile, execute printing "42\n", and emit honest fallback receipt
    let lakeBin := (workDir / "hello_lake").toString
    let lakeRecPath := (workDir / "lake.json").toString
    let lakeBuild ← IO.Process.output {
      cmd := selfBin
      args := #["build-exe", srcPath, "--backend=lake-llvm", "--backend-receipt", lakeRecPath, "-o", lakeBin]
    }
    if lakeBuild.exitCode != 0 then
      IO.eprintln s!"[backend-selftest] FAIL: --backend=lake-llvm build failed: {lakeBuild.stderr}"
      return false
    let lakeRun ← IO.Process.output { cmd := lakeBin, args := #[] }
    let lakeRecJson ← IO.FS.readFile lakeRecPath
    let lakeOk := lakeRun.exitCode == 0 && lakeRun.stdout == "42\n" &&
      (lakeRecJson.splitOn "\"backend\":\"lake-llvm\"").length > 1 &&
      (lakeRecJson.splitOn "\"proved_decls\":[]").length > 1 &&
      (lakeRecJson.splitOn "\"compiled_decls\":[]").length > 1 &&
      (lakeRecJson.splitOn "\"fully_proved_closure\":false").length > 1 &&
      (lakeRecJson.splitOn "\"main\"").length > 1
    if !lakeOk then
      IO.eprintln s!"[backend-selftest] FAIL: --backend=lake-llvm rc={lakeRun.exitCode} out={lakeRun.stdout.quote} rec={lakeRecJson}"
      return false
    -- 3. `--backend=hybrid` must compile `l_addOne` natively (in both `proved_decls` and `compiled_decls`),
    --    execute printing "42\n", and keep `main` in `fallback_decls`.
    let hybBin := (workDir / "hello_hybrid").toString
    let hybRecPath := (workDir / "hybrid.json").toString
    let hybBuild ← IO.Process.output {
      cmd := selfBin
      args := #["build-exe", srcPath, "--backend=hybrid", "--backend-receipt", hybRecPath, "-o", hybBin]
    }
    if hybBuild.exitCode != 0 then
      IO.eprintln s!"[backend-selftest] FAIL: --backend=hybrid build failed: {hybBuild.stderr}"
      return false
    let hybRun ← IO.Process.output { cmd := hybBin, args := #[] }
    let hybRecJson ← IO.FS.readFile hybRecPath
    let hybOk := hybRun.exitCode == 0 && hybRun.stdout == "42\n" &&
      (hybRecJson.splitOn "\"backend\":\"hybrid\"").length > 1 &&
      (hybRecJson.splitOn "\"proved_decls\":[\"l_addOne\"]").length > 1 &&
      (hybRecJson.splitOn "\"compiled_decls\":[\"l_addOne\"]").length > 1 &&
      (hybRecJson.splitOn "\"main\"").length > 1 &&
      (hybRecJson.splitOn "\"fully_proved_closure\":false").length > 1
    if !hybOk then
      IO.eprintln s!"[backend-selftest] FAIL: --backend=hybrid rc={hybRun.exitCode} out={hybRun.stdout.quote} rec={hybRecJson}"
      return false
    -- 4. `--backend=hybrid` callee-closure fixed point: proved scalar `g` calling an unsupported helper `f`
    --    must also fall back cleanly (zero `@llvm.trap()` miscompile) and run printing expected output.
    let cascadeSrcPath := (workDir / "HybridCalleeCascade.lean").toString
    IO.FS.writeFile cascadeSrcPath
      "@[noinline] def pureAdd (x : UInt64) : UInt64 := x + 1\n@[noinline] def unsupportedStrLen (x : UInt64) : UInt64 := (toString x).length.toUInt64\n@[noinline] def callUnsupported (x : UInt64) : UInt64 := unsupportedStrLen x + pureAdd x\ndef main : IO Unit := IO.println s!\"hybrid={callUnsupported 41}\"\n"
    let cascadeBin := (workDir / "cascade_hybrid").toString
    let cascadeRecPath := (workDir / "cascade_hybrid.json").toString
    let cascadeBuild ← IO.Process.output {
      cmd := selfBin
      args := #["build-exe", cascadeSrcPath, "--backend=hybrid", "--backend-receipt", cascadeRecPath, "-o", cascadeBin]
    }
    if cascadeBuild.exitCode != 0 then
      IO.eprintln s!"[backend-selftest] FAIL: --backend=hybrid cascade build failed: {cascadeBuild.stderr}"
      return false
    let cascadeRun ← IO.Process.output { cmd := cascadeBin, args := #[] }
    let cascadeRecJson ← IO.FS.readFile cascadeRecPath
    let cascadeLlPath := System.FilePath.mk s!"{cascadeBin}.lnir.ll"
    let cascadeLlNoTrap ←
      if (← cascadeLlPath.pathExists) then
        let llText ← IO.FS.readFile cascadeLlPath
        let userDefs := (llText.splitOn "\ndefine ").drop 1 |>.filter fun chunk =>
          (chunk.splitOn "@l_").length > 1
        let noUserTrap := userDefs.all fun chunk => (chunk.splitOn "call void @llvm.trap()").length == 1
        let noTrappedCaller :=
          (llText.splitOn "@l_callUnsupported(").length == 1 &&
          (llText.splitOn "@l_unsupportedStrLen(").length == 1
        pure (noUserTrap && noTrappedCaller)
      else
        pure true
    let cascadeOk := cascadeRun.exitCode == 0 && cascadeRun.stdout == "hybrid=44\n" &&
      cascadeLlNoTrap &&
      (cascadeRecJson.splitOn "\"backend\":\"hybrid\"").length > 1 &&
      (cascadeRecJson.splitOn "\"proved_decls\":[\"l_pureAdd\"]").length > 1 &&
      (cascadeRecJson.splitOn "\"compiled_decls\":[\"l_pureAdd\"]").length > 1 &&
      (cascadeRecJson.splitOn "\"fully_proved_closure\":false").length > 1
    if !cascadeOk then
      IO.eprintln s!"[backend-selftest] FAIL: --backend=hybrid cascade rc={cascadeRun.exitCode} out={cascadeRun.stdout.quote} noTrap={cascadeLlNoTrap} rec={cascadeRecJson}"
      return false
    return true
  finally
    try IO.FS.removeDirAll workDir catch _ => pure ()

/-- Frontend-aware `backend-plan` for `.lean` sources so `--backend=lake-llvm` and `--backend=hybrid`
    inspect arbitrary `IO` / non-scalar `.lean` files without crashing on Stage 1B ingestion. -/
def runFrontendBackendPlan (args : List String) : IO (Option UInt32) := do
  let sel ← resolveInput args
  if !sel.isLeanSource then return none
  if !(← System.FilePath.pathExists sel.path) then
    throw <| IO.userError s!"[lean-native] Input file '{sel.path}' does not exist"
  let mode ← IO.ofExcept (parseBackendModeFlag args .lnir)
  let arch ← parseTargetArchIO (findFlagValue args "--arch" (findFlagValue args "--target" TargetArch.hostName))
  let nativeAllowRcAdt := LeanNative.Backend.LLVM.rcAdtLLVMOptIn args
  match mode with
  | .lnir => return none
  | .lakeLlvm =>
    let (_, declNames) ← emitStockLeanCFromSourceFile sel.path `Main
    let summaries : List BackendDeclSummary :=
      declNames.map fun n =>
        { name := n, proved := false, compiledNative := false, fallbackReason? := some "stock_lake_llvm" }
    let receipt ← IO.ofExcept (planBackendDispatch .lakeLlvm sel.path summaries)
    IO.println receipt.toJson
    return some 0
  | .hybrid =>
    let (_, rawNativeMod0, ingestFallbacks) ← emitLeanCHybridFromSourceFile sel.path `Main arch nativeAllowRcAdt
    let rawNativeMod := classifyIngestedStage1BModule nativeAllowRcAdt rawNativeMod0
    let (optMod, _) := runVerifiedKernelPipeline rawNativeMod
    let nativeSummaries := summarizeModuleForBackend rawNativeMod optMod arch nativeAllowRcAdt .hybrid true
    let fallbackSummaries : List BackendDeclSummary :=
      ingestFallbacks.map fun (n, r) =>
        { name := n, proved := false, compiledNative := false, fallbackReason? := some r }
    let receipt ← IO.ofExcept (planBackendDispatch .hybrid sel.path (nativeSummaries ++ fallbackSummaries))
    IO.println receipt.toJson
    return some 0

def runFullSelfTest : IO UInt32 := do
  let coreRc ← runCoreSelfTest "lean-native"
  let turboOk ← runFastCheckBridgeSelfTest
  let ledgerSmokeOk ← LeanNative.Tests.LedgerEmbedded32Tests.runLedgerEmbeddedClangSmokeSuite
  let backendExeOk ← runBackendModeExeSelfTest
  IO.println s!"15. Turbo Lean Receipt & Fast-Check: {if turboOk then "PASSED" else "FAILED"}"
  IO.println s!"16. Ledger 32-Bit Freestanding ELF : {if ledgerSmokeOk then "PASSED" else "FAILED"} (thumbv6m, thumbv8m.main, riscv32imac)"
  IO.println s!"17. BackendMode IO Exe (lnir/lake/hyb): {if backendExeOk then "PASSED" else "FAILED"}"
  return if coreRc == 0 && turboOk && ledgerSmokeOk && backendExeOk then 0 else 1

def runMain (args : List String) : IO UInt32 := do
  unsafe Lean.enableInitializersExecution
  try
    if let "backend-plan" :: rest := args then
      if let some err := rcAdtLLVMMisuse? args then throw <| IO.userError err
      validateValueTakingFlags args
      if hasFlag args "--signatures-only" then
        throw <| IO.userError "[lean-native] --signatures-only is only supported by lean-native-core emit-cabi-bindings (the full frontend applies the Stage 1D gate)"
      if args.contains "--args" || args.contains "--cases-file" then
        throw <| IO.userError "[lean-native] --args / --cases-file are only supported by eval-lnir"
      if let some rc ← runFrontendBackendPlan rest then
        return rc
    let allowRcAdt :=
      if args.head? == some "backend-plan" then
        LeanNative.Backend.LLVM.rcAdtLLVMOptIn args
      else
        (hasFlag args "--allow-rc-adt" || LeanNative.Backend.LLVM.rcAdtLLVMOptIn args) &&
          rcAdtSupportedCommands.contains (args.headD "")
    if let some rc ← dispatchSharedCommand "lean-native" (frontendHook allowRcAdt) args then
      return rc
    match args with
    | "eval-lcnf" :: rest | "eval-lcnf-diff" :: rest => LeanNative.Driver.EvalLCNFCLI.run rest
    | "llvm-diff-suite" :: rest => LeanNative.Driver.LLVMDiffCLI.run rest
    | "gpu-tpu-diff-suite" :: rest => LeanNative.Driver.GPUDiffCLI.run rest
    | "target-ir-fuzz-suite" :: rest => LeanNative.Driver.TargetIRFuzzCLI.run rest
    | "build-exe" :: rest    => runBuildExe rest
    | "audit-axioms" :: rest => runAuditAxioms rest
    | "turbo-status" :: _    => runTurboStatus
    | "self-test" :: _       => runFullSelfTest
    | "--version" :: _ | "-v" :: _ =>
      IO.println s!"lean-native v{LeanNative.version}"
      return 0
    | "--help" :: _ | "-h" :: _ | [] =>
      printCoreUsage "lean-native" true
      return 0
    | cmd :: _ =>
      IO.eprintln s!"Unknown command: {cmd}"
      printCoreUsage "lean-native" true
      return 1
  catch e =>
    IO.eprintln s!"{e}"
    return 1

end LeanNative.Driver

def main (args : List String) : IO UInt32 :=
  LeanNative.Driver.runMain args
