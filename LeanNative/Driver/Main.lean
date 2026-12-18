import LeanNative
import LeanNative.Driver.Telemetry

namespace LeanNative.Driver

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.FastCheck
open LeanNative.Lint.Runner
open LeanNative.Driver.BuildExe
open LeanNative.Driver.Optimize

def findFlagVal (args : List String) (flag defaultVal : String) : String :=
  match args with
  | [] => defaultVal
  | f :: v :: rest =>
    if f == flag then v else findFlagVal (v :: rest) flag defaultVal
  | tok :: rest =>
    let eqPfx := flag ++ "="
    if tok.startsWith eqPfx then (tok.drop eqPfx.length).toString
    else findFlagVal rest flag defaultVal

def positionalInput? (args : List String) : Option String :=
  let rec go : List String → Option String
    | [] => none
    | "-o" :: _ :: rest | "--backend" :: _ :: rest | "--backend-receipt" :: _ :: rest
    | "--arch" :: _ :: rest | "--lto" :: _ :: rest | "--opt" :: _ :: rest | "--program" :: _ :: rest
    | "--module" :: _ :: rest | "--out-dir" :: _ :: rest | "--runs" :: _ :: rest
    | "--from-olean" :: _ :: rest | "--receipt-out" :: _ :: rest =>
      go rest
    | tok :: rest =>
      if tok.startsWith "-" then go rest else some tok
  go args

def parseFromOleanArg? (args : List String) : Option Lean.Name :=
  let raw := findFlagVal args "--from-olean" ""
  if raw.trimAscii.isEmpty then none
  else
    let m := parseDottedModuleName raw
    if m == .anonymous then none else some m

def computeTargetDigest (srcPath : String) (fromOlean? : Option Lean.Name) : IO String := do
  if !srcPath.isEmpty && (← (System.FilePath.mk srcPath).pathExists) then
    return ArtifactCache.blake3Hex (← IO.FS.readBinFile (System.FilePath.mk srcPath))
  if let some modName := fromOlean? then
    if let some oleanPath ← findFreshOlean? modName none then
      return ArtifactCache.blake3Hex (← IO.FS.readBinFile oleanPath)
  return ArtifactCache.blake3Str (srcPath ++ "|" ++ toString (fromOlean?.getD .anonymous))

def sampleScalarDecl : LNIR0.Decl := {
  name := "lnir0_abs_diff_u64"
  params := [{ id := 0, name := "a", ty := .scalar .i64 }, { id := 1, name := "b", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letOp 2 (.scalar .i1) (.ult .i64) [0, 1]
      (.letOp 3 (.scalar .i64) (.sub .i64) [1, 0]
        (.letOp 4 (.scalar .i64) (.sub .i64) [0, 1]
          (.letOp 5 (.scalar .i64) (.select .i64) [2, 3, 4]
            (.ret 5))))
}

/-- Build each Wave 1 row program with `--backend=hybrid` in `workDir`, run it, and check its output,
    fallbacks and emitted runtime calls against `Wave1Rows`. -/
def runWave1Rows (workDir : System.FilePath) : IO Bool := do
  let mut ok := true
  for row in Wave1Rows.all do
    let src := (workDir / s!"{row.name}.lean").toString
    let bin := (workDir / s!"{row.name}.bin").toString
    IO.FS.writeFile src row.source
    -- Each `importModules` clears the flag, so enable it again before every elaboration.
    unsafe Lean.enableInitializersExecution
    let (mod, recp, stockC) ← classifyAndEmitSource src .hybrid TargetArch.hostDefault "off"
    let (_, llPath, _) ← buildExecutableFromClassified mod recp stockC bin TargetArch.hostDefault "-O2" "off"
    let ll ← IO.FS.readFile llPath
    let out ← IO.Process.output { cmd := bin, args := #[] }
    let badFallbacks := recp.fallbackDecls.filter fun n =>
      n != "_lean_main" && !row.allowedFallbacks.contains n
    let missingCalls := row.requiredCalls.filter fun c => (ll.splitOn s!"@{c}(").length < 2
    if out.exitCode != 0 || out.stdout != row.expected || !badFallbacks.isEmpty || !missingCalls.isEmpty then
      IO.eprintln s!"[self-test] FAIL {row.name} ({row.description}): stdout={out.stdout.quote} fallbacks={badFallbacks} missing calls={missingCalls}"
      ok := false
  return ok

def runSelfTest : IO UInt32 := do
  -- 1. LNIR0 -> LLVMAst lowering & roundtrip check
  let some llMod := lowerDeclChecked sampleScalarDecl .x86_64
    | IO.eprintln "[self-test] FAIL: sampleScalarDecl lowerDeclChecked returned none"; return 1
  let llStr := LeanNative.Backend.LLVMAst.PP.ppModule llMod
  if LeanNative.Backend.LLVMAst.parseModule llStr != some llMod then
    IO.eprintln "[self-test] FAIL: LLVMAst ppModule/parseModule roundtrip mismatch"
    return 1
  -- 2. FastCheck positive & negative refutation check
  let pos := checkBinary64 (fun a b => a + b) (fun a b => b + a) 128
  let neg := checkBinary64 (fun a b => a / (if b == 0 then 1 else b)) (fun a _ => a) 128
  if !pos.passed || neg.passed then
    IO.eprintln "[self-test] FAIL: FastCheck positive/negative self-check failed"
    return 1
  -- 3. End-to-end BackendMode CLI executable test (`lnir` fail-closed on IO, `lake-llvm`, `hybrid`)
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let nonce ← IO.monoNanosNow
  let workDir := System.FilePath.mk s!"{tmpBase}/lean-native-v2-selftest-{nonce}"
  IO.FS.createDirAll workDir
  let ok ← try
    let srcFile := (workDir / "HelloV2.lean").toString
    IO.FS.writeFile srcFile
      ("def leafPure (x : UInt64) : UInt64 := x * 8 + 0\n" ++
       "@[noinline] def callerPure (x : UInt64) : UInt64 := leafPure x + 2\n" ++
       "def leafNat (a b : Nat) : Nat := Nat.add a b\n" ++
       "@[noinline] def callerNat (a b : Nat) : Nat := Nat.add (leafNat a b) 1\n" ++
       "def main : IO Unit := IO.println s!\"{callerPure 5} {callerNat 20 21}\"\n")
    let lnirFailed ← try
      let _ ← classifyAndEmitSource srcFile .lnir .x86_64
      pure false
    catch _ => pure true
    if !lnirFailed then
      IO.eprintln "[self-test] FAIL: --backend=lnir must fail closed when fallback decls exist"
      pure false
    else
      unsafe Lean.enableInitializersExecution
      let hybBin := (workDir / "hello_hyb").toString
      let (hybMod, hybRec, stockC) ← classifyAndEmitSource srcFile .hybrid TargetArch.hostDefault "off"
      let _ ← buildExecutableFromClassified hybMod hybRec stockC hybBin TargetArch.hostDefault "-O2" "off"
      let runOut ← IO.Process.output { cmd := hybBin, args := #[] }
      -- Adversarial sentinel link test: override `l_callerPure` in `lnir.o` to return `777` and verify
      -- `_lean_main` in `stock.o` genuinely dispatches into `lnir.o` rather than inlined stock C!
      let sentinelMod : LNIR0.Module := {
        hybMod with decls := hybMod.decls.map fun d =>
          if d.name == "l_callerPure" then
            { d with body := .letLit 99 (.scalar .i64) (.word .i64 777#64) (.ret 99) }
          else d
      }
      let sentinelBin := (workDir / "hello_sentinel").toString
      let _ ← buildExecutableFromClassified sentinelMod hybRec stockC sentinelBin TargetArch.hostDefault "-O2" "off"
      let sentinelOut ← IO.Process.output { cmd := sentinelBin, args := #[] }
      let passed := runOut.exitCode == 0 && runOut.stdout == "42 42\n" &&
        sentinelOut.exitCode == 0 && sentinelOut.stdout == "777 42\n" &&
        hybRec.provedDecls.contains "l_callerPure" &&
        hybRec.provedDecls.contains "l_callerNat" &&
        hybRec.compiledDecls.contains "l_callerPure" &&
        hybRec.compiledDecls.contains "l_callerNat" &&
        !hybRec.fullyProvedClosure
      if !passed then
        IO.eprintln s!"[self-test] FAIL: hyb={runOut.stdout.quote} sentinel={sentinelOut.stdout.quote} rec={hybRec.toJson}"
      -- Fail-closed ingest validation on the duplicate-binder mutant of `l_callerNat`.
      unsafe Lean.enableInitializersExecution
      let (_, mutRec, _) ← classifyAndEmitSource srcFile .hybrid TargetArch.hostDefault "off"
        (mutate := dupBinderMutant "l_callerNat")
      unsafe Lean.enableInitializersExecution
      let strictRejected ← try
        let _ ← classifyAndEmitSource srcFile .hybrid TargetArch.hostDefault "off"
          (strict := true) (mutate := dupBinderMutant "l_callerNat")
        pure false
      catch e => pure ((toString e).startsWith "[lean-native] fail-closed: ingest validation rejected")
      let mutantOk := strictRejected && mutRec.fallbackDecls.contains "l_callerNat" &&
        !mutRec.provedDecls.contains "l_callerNat" && !mutRec.compiledDecls.contains "l_callerNat"
      if !mutantOk then
        IO.eprintln s!"[self-test] FAIL: duplicate-binder mutant strictRejected={strictRejected} rec={mutRec.toJson}"
      let rowsOk ← runWave1Rows workDir
      pure (passed && mutantOk && rowsOk)
  finally
    try IO.FS.removeDirAll workDir catch _ => pure ()
  if !ok then return 1
  IO.println "[lean-native v2] self-test PASSED (LNIR0 -> LLVMAst roundtrip, FastCheck, BackendMode hybrid ELF link, ingest validation mutant, Wave 1 rows R1-R4)"
  return 0

/-- `ingestGate` on the built-in Wave 1 row program `rowName`, elaborated as `Census.planRowProgram`
    does. An unknown row passes through so `planRowProgram` reports it. -/
def rowIngestGate (rowName : String) : IO Bool := do
  let some row := Wave1Rows.all.find? (·.name == rowName) | return true
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let dir := System.FilePath.mk s!"{tmpBase}/lean-native-gate-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  let src := (dir / s!"{row.name}.lean").toString
  try
    IO.FS.writeFile src row.source
    ingestGate "backend-plan" src none (Census.parseModuleName s!"Wave1.{row.name}") (← ingestMutantFromEnv)
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

def printUsage : IO Unit := do
  IO.println s!"lean-native v{LeanNative.version} — Formally Verified Lean 4 Compiler (LNIR0 / OmniEval / LLVMAst)"
  IO.println "Usage: lean-native <command> [options]"
  IO.println "Commands:"
  IO.println "  build-exe [<file.lean>] [--from-olean <M>] -o <bin> [--backend=lnir|lake-llvm|hybrid] [--backend-receipt <json>] [--receipt-out <json>] [--lto=off|thin]"
  IO.println "  optimize <file.lean> [--out-dir <dir>] [--runs <N>] [--json]"
  IO.println "  backend-plan [<file.lean>] [--from-olean <M>] [--backend=<mode>] [--lto=off|thin] [--module <M>] [--program <R>]"
  IO.println "  emit-llvm [<file.lean>] [--from-olean <M>] [-o <out.ll>] [--arch <target>]"
  IO.println "  ingest-check [<file.lean>] [--from-olean <M>] [--module <M>]   (exit 1 if IngestValidate.validateDecl rejects a declaration)"
  IO.println "  census [<file.lean>] [--from-olean <M>] --module <Mod.Name> [--roundtrip]"
  IO.println "  lint [--fix] [--json]"
  IO.println "  fast-check [--json]"
  IO.println "  self-test"

def runMain (args : List String) : IO UInt32 := do
  unsafe Lean.enableInitializersExecution
  try
    match args with
    | "lint" :: rest =>
      LeanNative.Lint.Runner.runCLI rest
    | "self-test" :: _ =>
      runSelfTest
    | "fast-check" :: rest =>
      let pos := checkBinary64 (fun a b => a ^^^ b) (fun a b => (a ||| b) - (a &&& b)) 256
      if rest.contains "--json" then
        IO.println s!"\{\"passed\":{pos.passed},\"samples\":{pos.samplesTested}}"
      else
        IO.println s!"[fast-check] passed={pos.passed} samples={pos.samplesTested}"
      return if pos.passed then 0 else 1
    | "backend-plan" :: rest =>
      unsafe Lean.enableInitializersExecution
      let mode ← IO.ofExcept (parseBackendModeArgs rest .lnir)
      let lto := findFlagVal rest "--lto" "off"
      let modStr := findFlagVal rest "--module" "Main"
      let fromOlean? := parseFromOleanArg? rest
      match positionalInput? rest, findFlagVal rest "--program" "", fromOlean? with
      | some srcPath, "", _ =>
        unless ← ingestGate "backend-plan" srcPath fromOlean? (Census.parseModuleName modStr) (← ingestMutantFromEnv) do return 1
        unsafe Lean.enableInitializersExecution
        IO.println (← Census.planSourceFile srcPath modStr mode lto fromOlean?).toJson
      | none, "", some oleanMod =>
        unless ← ingestGate "backend-plan" "" (some oleanMod) oleanMod (← ingestMutantFromEnv) do return 1
        IO.println (← Census.planSourceFile "" oleanMod.toString mode lto (some oleanMod)).toJson
      | none, "", none =>
        let summary : BackendDeclSummary := { name := sampleScalarDecl.name, proved := true, compiledNative := true }
        IO.println (← IO.ofExcept (planBackendDispatch mode "LNIR0.Sample" [summary] lto)).toJson
      | none, rowName, _ =>
        unless ← rowIngestGate rowName do return 1
        unsafe Lean.enableInitializersExecution
        IO.println (← Census.planRowProgram rowName mode lto).toJson
      | some _, _, _ => throw <| IO.userError "[lean-native] --program excludes a positional source file"
      return 0
    | "ingest-check" :: rest =>
      let fromOlean? := parseFromOleanArg? rest
      let srcPath := (positionalInput? rest).getD ""
      if srcPath.isEmpty && fromOlean?.isNone then
        IO.eprintln "[lean-native] ingest-check requires a <file.lean> input or --from-olean <Mod>"
        return 1
      let modName := fromOlean?.getD (Census.parseModuleName (findFlagVal rest "--module" "Main"))
      unsafe Lean.enableInitializersExecution
      let (validated, rejected) ← ingestValidateInput srcPath fromOlean? modName (← ingestMutantFromEnv)
      let arr (xs : List String) := "[" ++ ",".intercalate (xs.map (·.quote)) ++ "]"
      IO.println s!"\{\"validated\":{arr validated},\"rejected\":{arr rejected}}"
      return if rejected.isEmpty then 0 else 1
    | "census" :: rest =>
      let fromOlean? := parseFromOleanArg? rest
      let srcPath := (positionalInput? rest).getD ""
      if srcPath.isEmpty && fromOlean?.isNone then
        IO.eprintln "[lean-native] census requires a <file.lean> input or --from-olean <Mod>"
        return 1
      let modStr := findFlagVal rest "--module" "Main"
      let modName := fromOlean?.getD (Census.parseModuleName modStr)
      let roundtrip := rest.contains "--roundtrip"
      unless ← ingestGate "census" srcPath fromOlean? modName (← ingestMutantFromEnv) do return 1
      unsafe Lean.enableInitializersExecution
      IO.println (← LeanNative.Driver.Census.runCensus srcPath modName roundtrip fromOlean?.isSome).compress
      return 0
    | "emit-llvm" :: rest =>
      let archStr := findFlagVal rest "--arch" ""
      let arch := (TargetArch.parse? archStr).getD TargetArch.hostDefault
      let outPath := findFlagVal rest "-o" ""
      let fromOlean? := parseFromOleanArg? rest
      let llText ← match positionalInput? rest, fromOlean? with
        | some srcPath, _ =>
          let (mod, _, _) ← classifyAndEmitSource srcPath .hybrid arch "off" fromOlean? (strict := true)
            (mutate := ← ingestMutantFromEnv)
          let some (txt, _) ← ArtifactCache.emitCachedModuleLLVMExtAttr? mod arch "off"
            | throw <| IO.userError "[lean-native] emit-llvm failed: no declarations lowered"
          pure txt
        | none, some oleanMod =>
          let (mod, _, _) ← classifyAndEmitSource "" .hybrid arch "off" (some oleanMod) (strict := true)
            (mutate := ← ingestMutantFromEnv)
          let some (txt, _) ← ArtifactCache.emitCachedModuleLLVMExtAttr? mod arch "off"
            | throw <| IO.userError "[lean-native] emit-llvm failed: no declarations lowered"
          pure txt
        | none, none =>
          let some txt := emitDeclLLVM? sampleScalarDecl arch
            | throw <| IO.userError "[lean-native] sample emitDeclLLVM? failed"
          pure txt
      if outPath.isEmpty then IO.println llText else IO.FS.writeFile outPath llText
      return 0
    | "build-exe" :: rest =>
      let fromOlean? := parseFromOleanArg? rest
      let srcPath := (positionalInput? rest).getD ""
      if srcPath.isEmpty && fromOlean?.isNone then
        IO.eprintln "[lean-native] build-exe requires a <file.lean> input or --from-olean <Mod>"
        return 1
      let mode ← IO.ofExcept (parseBackendModeArgs rest .lnir)
      let outBin := findFlagVal rest "-o" "a.out"
      let optFlag := findFlagVal rest "--opt" "-O3"
      let ltoMode := findFlagVal rest "--lto" "off"
      let recPath := findFlagVal rest "--backend-receipt" ""
      let stage4Out := findFlagVal rest "--receipt-out" ""
      let arch := TargetArch.hostDefault
      let start ← IO.monoMsNow
      let (nativeMod, recp, stockC) ← classifyAndEmitSource srcPath mode arch ltoMode fromOlean? (strict := true)
        (mutate := ← ingestMutantFromEnv)
      let (preLL?, cacheStats) ←
        if nativeMod.decls.isEmpty then
          pure (none, ({} : ArtifactCache.DeclCacheStats))
        else
          match ← ArtifactCache.emitCachedModuleLLVMExtAttr? nativeMod arch ltoMode with
          | some (txt, st) => pure (some txt, st)
          | none => throw <| IO.userError "[lean-native] verified LLVMLower failed on closed native cone"
      let _ ← buildExecutableFromClassified nativeMod recp stockC outBin arch optFlag ltoMode preLL?
      let targetDigest ← computeTargetDigest srcPath fromOlean?
      let policyDigest := ArtifactCache.computePolicyBlake3 mode arch ltoMode optFlag
      let _ ← ArtifactCache.emitStage4Receipt targetDigest policyDigest recp cacheStats stage4Out
      if !recPath.isEmpty then
        IO.FS.writeFile recPath (recp.toJson ++ "\n")
      IO.println recp.toJson
      Telemetry.emit recp ((← IO.monoMsNow) - start)
      return 0
    | "optimize" :: rest =>
      let some srcPath := positionalInput? rest
        | IO.eprintln "[lean-native] optimize requires a <file.lean> input"; return 1
      unless ← ingestGate "optimize" srcPath none (mutate := ← ingestMutantFromEnv) do return 1
      unsafe Lean.enableInitializersExecution
      let outDirStr := findFlagVal rest "--out-dir" ".lean-native-opt"
      let runsStr := findFlagVal rest "--runs" "11"
      let runs := max 1 (runsStr.toNat?.getD 11)
      let recp ← runOptimizePipeline srcPath (System.FilePath.mk outDirStr) runs
      IO.println (receiptToJson recp)
      return if recp.errorCount == 0 && recp.workUnitsMatched && recp.digestsMatched && recp.certifiedConeCount > 0 then 0 else 1
    | "--version" :: _ | "-v" :: _ =>
      IO.println s!"lean-native v{LeanNative.version}"
      return 0
    | "--help" :: _ | "-h" :: _ | [] =>
      printUsage
      return 0
    | cmd :: _ =>
      IO.eprintln s!"[lean-native] unknown command '{cmd}'"
      printUsage
      return 1
  catch e =>
    IO.eprintln s!"{e}"
    return 1

end LeanNative.Driver

def main (args : List String) : IO UInt32 :=
  LeanNative.Driver.runMain args
