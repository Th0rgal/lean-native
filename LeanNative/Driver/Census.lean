import Lean.Data.Json
import LeanNative.Driver.BuildExe
import LeanNative.Driver.Wave1Rows

/-!
# Hybrid Coverage Census (`LeanNative.Driver.Census`)

`lean-native census <file.lean> --module <Mod.Name>` elaborates one module of an already built
project (run from the project root, so `.lake/build/lib/lean` resolves its imports), ingests it,
and closes the native cone exactly as `build-exe --backend=hybrid` does (`classifyFromIngested`).
It prints one JSON object: the proved declarations, each fallback with its reason and the callees
that did not resolve, and the `@[extern]` C names that have no registered runtime shim.

By default the whole-module acceptance check is `assembleModule` (every declaration passes
`lowerDeclToFn` and every extern resolves), not the parser-backed `verifyModuleRoundtrip`, whose
cost dominates on modules with hundreds of declarations. `--roundtrip` runs `lowerModuleChecked`
exactly as `build-exe` does. The JSON field `acceptance` records which check ran.
-/

namespace LeanNative.Driver.Census

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Transform
open LeanNative.Driver.BuildExe

structure Fallback where
  name       : String
  reason     : String
  unresolved : List String

structure Result where
  module     : String
  roundtrip  : Bool
  proved     : List String
  fallbacks  : List Fallback
  missingShims : List String

/-- Census of the module elaborated or `.olean`-imported in the current `CoreM` environment. -/
def censusCore (moduleName : String) (roundtrip : Bool) (pkgPfx : String := "") : CoreM Result := do
  let (rawMod, initFbs) ← ingestLocalImpureModule moduleName pkgPfx
  let optMod := optimizeModuleCore rawMod
  let moduleOk (m : LNIR0.Module) : Bool :=
    if roundtrip then (LeanNative.Backend.LLVMLower.lowerModuleChecked m .x86_64).isSome
    else (LeanNative.Backend.LLVMLower.assembleModule m .x86_64).isSome
  let (native, fbs) :=
    closeNativeCone .x86_64 optMod.externSigs moduleOk (optMod.decls.length + 1) optMod.decls initFbs
  let nativeNames := native.map (·.name)
  let resolves (c : String) : Bool :=
    (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
    nativeNames.contains c || optMod.externSigs.any (·.1 == c)
  let fallbacks := fbs.map fun (n, r) =>
    let unresolved := match optMod.findDecl? n with
      | some d => (d.body.callees.filter (!resolves ·)).eraseDups
      | none => []
    { name := n, reason := r, unresolved }
  let missing := (optMod.decls.flatMap (·.body.callees)).filter fun c =>
    c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isNone
  return { module := moduleName, roundtrip, proved := nativeNames, fallbacks, missingShims := missing.eraseDups }

def strArr (xs : List String) : Json := .arr (xs.map Json.str).toArray

def Result.toJson (r : Result) : Json :=
  Json.mkObj [
    ("module", .str r.module),
    ("acceptance", .str (if r.roundtrip then "lowerModuleChecked" else "assembleModule+lowerDeclToFn")),
    ("proved_count", .num r.proved.length),
    ("fallback_count", .num r.fallbacks.length),
    ("proved", strArr r.proved),
    ("fallbacks", .arr (r.fallbacks.map fun f => Json.mkObj
      [("name", .str f.name), ("reason", .str f.reason), ("unresolved", strArr f.unresolved)]).toArray),
    ("missing_shims", strArr r.missingShims)
  ]

/-- Elaborate `filePath` (or import fresh `--from-olean <modName>`) and return its census JSON. -/
def runCensus (filePath : String) (modName : Name) (roundtrip : Bool := false)
    (preferOlean : Bool := false) : IO Json := do
  if preferOlean then
    let fresh? ← findFreshOlean? modName (if filePath.isEmpty then none else some filePath)
    if fresh?.isSome then
      try
        let r ← withImportedOlean modName fun pkgPfx _ _ =>
          censusCore modName.toString roundtrip pkgPfx
        return r.toJson
      catch e =>
        if filePath.isEmpty || !(← (System.FilePath.mk filePath).pathExists) then throw e
  let r ← withElaboratedFile filePath modName (censusCore modName.toString roundtrip)
  return r.toJson

/-- `Lean.Name` from a dotted module string, e.g. `"LeanSys.Posix"`. -/
def parseModuleName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c => Name.mkStr n c) Name.anonymous

/-- Local impure declaration symbols whose kernel `ConstantInfo` is marked unsafe. Wave 1 keeps those on
    the stock backend by policy, so the row-4 predicate excludes them by name instead of silently. -/
def unsafePolicySyms (pkgPfx : String := "") : CoreM (List String) := do
  let env ← getEnv
  return ((Lean.Compiler.LCNF.impureExt.getState env).toList.map Prod.snd).filterMap fun d =>
    match env.find? d.name with
    | some ci => if ci.isUnsafe then some (mangleDeclName pkgPfx d.name) else none
    | none => none

/-- Plan `srcPath` (or pre-elaborated `fromOlean?`), exactly as `build-exe` classifies it (`emitC`,
    `ingestLocalImpureModule`, `classifyFromIngested`), then split every fallback into its row-4 policy
    class with the environment-derived `unsafePolicySyms`. -/
def planSourceFile (srcPath modStr : String) (mode : BackendMode) (ltoMode : String := "off")
    (fromOlean? : Option Name := none) : IO BackendReceipt := do
  let modName := match fromOlean? with
    | some m => if m == .anonymous then parseModuleName modStr else m
    | none => parseModuleName modStr
  if fromOlean?.isSome then
    let fresh? ← findFreshOlean? modName (if srcPath.isEmpty then none else some srcPath)
    if fresh?.isSome then
      try
        return ← withImportedOlean modName fun pkgPfx _ _ => do
          let _ ← Lean.Compiler.LCNF.emitC modName
          let unsafeSyms ← unsafePolicySyms pkgPfx
          let (rawMod, initFbs) ← ingestLocalImpureModule modName.toString pkgPfx
          let label := if srcPath.isEmpty then modName.toString else srcPath
          let (_, recp) ← classifyFromIngested label rawMod initFbs mode TargetArch.hostDefault ltoMode
          return { (recp.withPolicy unsafeSyms) with moduleName := modName.toString }
      catch e =>
        if srcPath.isEmpty || !(← (System.FilePath.mk srcPath).pathExists) then throw e
  withElaboratedFile srcPath modName do
    let _ ← Lean.Compiler.LCNF.emitC modName
    let unsafeSyms ← unsafePolicySyms ""
    let (rawMod, initFbs) ← ingestLocalImpureModule modName.toString ""
    let (_, recp) ← classifyFromIngested srcPath rawMod initFbs mode TargetArch.hostDefault ltoMode
    return { (recp.withPolicy unsafeSyms) with moduleName := modName.toString }

/-- Plan the built-in Wave 1 row program `rowName` (`R1`..`R4`), elaborated as module `Wave1.<rowName>`. -/
def planRowProgram (rowName : String) (mode : BackendMode) (ltoMode : String := "off") :
    IO BackendReceipt := do
  let some row := Wave1Rows.all.find? (·.name == rowName)
    | throw <| IO.userError
        s!"[lean-native] unknown --program '{rowName}' (expected one of {Wave1Rows.all.map (·.name)})"
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let dir := System.FilePath.mk s!"{tmpBase}/lean-native-plan-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  let src := (dir / s!"{row.name}.lean").toString
  try
    IO.FS.writeFile src row.source
    planSourceFile src s!"Wave1.{row.name}" mode ltoMode
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end LeanNative.Driver.Census
