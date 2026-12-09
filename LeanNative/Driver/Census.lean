import Lean.Data.Json
import LeanNative.Driver.BuildExe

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

/-- Census of the module elaborated in the current `CoreM` environment. -/
def censusCore (moduleName : String) (roundtrip : Bool) : CoreM Result := do
  let (rawMod, initFbs) ← ingestLocalImpureModule moduleName ""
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

/-- Elaborate `filePath` as module `modName` and return its census JSON. -/
def runCensus (filePath : String) (modName : Name) (roundtrip : Bool := false) : IO Json := do
  let r ← withElaboratedFile filePath modName (censusCore modName.toString roundtrip)
  return r.toJson

end LeanNative.Driver.Census
