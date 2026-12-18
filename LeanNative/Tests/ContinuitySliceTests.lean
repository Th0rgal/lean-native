import LeanNative
import LeanNative.Driver.BuildExe
import LeanNative.Proofs.Ingest.IngestCert
import LeanNative.Proofs.Continuity.SipRoundSlice
import LeanNative.Tests.IngestCliGateTests

/-!
# Live Frontend & Hybrid Slice Continuity Regression (`LeanNative.Tests.ContinuitySliceTests`)

Elaboration-time (`run_cmd`) verification connecting the pure-kernel `sipRoundRawModule`
specification in `LeanNative.Proofs.Continuity.SipRoundSlice` to live frontend elaboration,
`LCNFIngest.ingestLocalImpureModule`, `IngestCert.validateDecl`, and `BuildExe.classifyFromIngested`.
This module declares nothing `unsafe`, but the driver route it runs does: `withElaboratedFile`
calls `unsafe Lean.enableInitializersExecution` before the frontend. The checks below are executed
by `run_cmd` and are regression evidence outside the kernel boundary, unlike the kernel-checked
theorems of `SipRoundSlice` and `IngestCert`:

1. **Exact `SipRound.lean` ingest & syntactic certificate check:**
   Elaborates `verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean` on the
   clean post-import environment, asserts zero fallbacks, asserts injective structural equality
   (`IngestEnc.encCode` + declaration headers, `externSigs`, `constReads`) between live
   `ingestLocalImpureModule` output and `sipRoundRawModule`, and verifies
   `IngestCert.validateDecl = true` on all 8 `.impure` LCNF declarations.
2. **Exact `SipMain.lean` (`slice.py` stdin harness) hybrid classification & emission check:**
   Elaborates `SipRound.lean ++ HARNESS` (matching `verification/continuity/report.py`), asserts:
   - production strict `BuildExe.ingestValidatedForMode` admits all 13 ingested declarations
     unchanged (with `_lean_main` as the sole ingest fallback) before `classifyFromIngested` or
     `pipeEmitFnOK` sees the module, and every one passes `IngestCert.validateDecl = true`,
   - corrupting any of the 5 harness-only declarations (including `l_main___boxed`) makes strict
     ingest throw before classification is reached,
   - all 8 `SipRound` declarations in the validated module are identical to `sipRoundRawModule`,
   - `classifyFromIngested` (`.hybrid`, `.x86_64`, `"off"`) retains all 13 non-entry declarations
     with `_lean_main` as the sole `stock_entry` fallback,
   - `selected` on `SipMain.lean` produces identical optimized `l_rotl64Sip`, `l_sipRoundV0`,
     `l_sipRoundV1`, and `l_rotl32Chacha` declarations to `selected` on `sipRoundRawModule`,
   - `pipeEmitFnOK = true` holds directly on the full `SipMain.lean` ingested module for
     `"l_rotl64Sip"` and `"l_sipRoundV1"`, while dropping `"l_rotl64Sip"` from `decls` into
     `externSigs`-only fallback flips `pipeEmitFnOK` to `false`.
3. **Fail-closed CLI ingest validation** (`IngestCliGateTests`, imported): the duplicate-binder
   mutant is rejected and never enters `proved_decls`; bypassing `validateDecl` fails the gate;
   `census` / `backend-plan` / `optimize` validate and lower one input in one pass.

Sections 1 and 2 elaborate each source on a fresh `Init`-only environment (`withElaboratedFile`),
as the standalone harness does.
-/

namespace LeanNative.Tests.ContinuitySlice

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Driver.BuildExe
open LeanNative.Proofs.Ingest
open LeanNative.Proofs.Continuity

-- Each source is elaborated by `withElaboratedFile` on a fresh environment that imports only `Init`
-- (what the standalone `report.py` harness sees), so its `impureExt` state holds only the source's
-- declarations and the harness `main` cannot clash with the root `main` that the imported
-- `IngestCliGateTests` brings in through `LeanNative.Driver.Main`.
run_cmd do
  let sipMainHarness : String :=
    "\ndef main : IO Unit := do\n" ++
    "  let input ← IO.getStdin\n" ++
    "  let some x := (← input.getLine).trimAscii.toString.toNat?\n" ++
    "    | throw (IO.userError \"expected x\")\n" ++
    "  let some y := (← input.getLine).trimAscii.toString.toNat?\n" ++
    "    | throw (IO.userError \"expected y\")\n" ++
    "  if x ≥ 2^64 ∨ y ≥ 2^64 then throw (IO.userError \"out of range\")\n" ++
    "  IO.println (sipRoundV1 x.toUInt64 y.toUInt64)\n"
  let declExactEq (a b : LNIR0.Decl) : Bool :=
    a.name == b.name &&
    decide (a.params = b.params) &&
    decide (a.retTy = b.retTy) &&
    a.recursive == b.recursive &&
    decide (encCode a.body = encCode b.body)
  let moduleExactEq (a b : LNIR0.Module) : Bool :=
    a.moduleName == b.moduleName &&
    a.decls.length == b.decls.length &&
    (a.decls.zip b.decls).all (fun (x, y) => declExactEq x y) &&
    decide (a.externSigs = b.externSigs) &&
    a.constReads == b.constReads
  let collectImpureAndCallees :
      CoreM (List (Compiler.LCNF.Decl .impure) × List (Name × CalleeInfo)) := do
    let env ← getEnv
    let impureDecls := (Compiler.LCNF.impureExt.getState env).toList.map Prod.snd
    let localNames := impureDecls.map (·.name)
    let mut calleeNames : List Name := []
    for d in impureDecls do
      if let .code code := d.value then
        for n in collectCalleeNames 16384 code do
          if !calleeNames.contains n && (matchScalarPrimOp? n).isNone then
            calleeNames := calleeNames ++ [n]
    let mut callees : List (Name × CalleeInfo) := []
    for n in calleeNames do
      if let some info ← calleeInfo? "" localNames n then
        callees := callees ++ [(n, info)]
    return (impureDecls, callees)
  let runOnSource {α : Type} (fileName : String) (src : String) (act : CoreM α) : IO α := do
    let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
    let dir := System.FilePath.mk s!"{tmpBase}/lean-native-continuity-{← IO.monoNanosNow}"
    IO.FS.createDirAll dir
    try
      let path := dir / ((System.FilePath.mk fileName).fileName.getD "Input.lean")
      IO.FS.writeFile path src
      withElaboratedFile path.toString `Main act
    finally
      try IO.FS.removeDirAll dir catch _ => pure ()

  let sipSrc ← IO.FS.readFile sipRoundPath
  -- 1. Live elaboration & ingest of standalone `SipRound.lean`
  let (rawSip, fbSip, impureSip, calleesSip) ← Lean.Elab.Command.liftTermElabM <|
    (runOnSource sipRoundPath sipSrc do
      let (m, fbs) ← ingestLocalImpureModule sipRoundPath ""
      let (imp, cs) ← collectImpureAndCallees
      return (m, fbs, imp, cs) : IO _)
  unless fbSip.isEmpty do
    throwError s!"SipRound.lean unexpected ingest fallbacks: {fbSip}"
  unless moduleExactEq rawSip sipRoundRawModule do
    throwError s!"SipRound.lean ingested module diverged from certified sipRoundRawModule"
  unless impureSip.length == 8 do
    throwError s!"SipRound.lean expected 8 impure declarations, got {impureSip.length}"
  for srcDecl in impureSip do
    let sym := mangleDeclName "" srcDecl.name
    let some lnDecl := rawSip.findDecl? sym
      | throwError s!"SipRound.lean missing ingested declaration {sym}"
    unless validateDecl srcDecl lnDecl "" 16384 calleesSip do
      throwError s!"IngestCert.validateDecl failed on {sym}"

  -- 2. Live elaboration, strict validated ingest, hybrid cone selection & `pipeEmitFnOK` on
  --    `SipMain.lean`. Every declaration (SipRound and harness) passes the production strict
  --    `ingestValidatedForMode` before `classifyFromIngested` or `pipeEmitFnOK` sees the module.
  let mainSrc := sipSrc ++ sipMainHarness
  let mainLabel := "SipMain.lean"
  let corruptDecl (sym : String) (m : LNIR0.Module) : LNIR0.Module :=
    { m with decls := m.decls.map fun d => if d.name == sym then { d with recursive := !d.recursive } else d }
  let (rawUnchecked, fbUnchecked, rawMain, fbMain, closedMain, recMain, impureMain, calleesMain,
      harnessSyms, harnessRejects) ←
    Lean.Elab.Command.liftTermElabM <|
      (runOnSource mainLabel mainSrc do
        let (u, ufbs) ← ingestLocalImpureModule mainLabel ""
        let (m, fbs) ← ingestValidatedForMode mainLabel .hybrid (strict := true)
        let (closed, recp) ← classifyFromIngested mainLabel m fbs .hybrid .x86_64 "off"
        let (imp, cs) ← collectImpureAndCallees
        -- Harness-only corruption: strict ingest must throw before classification is reached
        let certNames := sipRoundRawModule.decls.map (·.name)
        let hSyms := (u.decls.map (·.name)).filter (!certNames.contains ·)
        let mut rejects : List (String × Bool) := []
        for sym in hSyms do
          let classified ← IO.mkRef false
          let rejectedFirst ← try
              let (cm, cfbs) ← ingestValidatedForMode mainLabel .hybrid (strict := true) (mutate := corruptDecl sym)
              classified.set true
              discard <| classifyFromIngested mainLabel cm cfbs .hybrid .x86_64 "off"
              pure false
            catch e =>
              pure ((← e.toMessageData.toString) ==
                s!"[lean-native] fail-closed: ingest validation rejected {[sym]}")
          rejects := rejects ++ [(sym, rejectedFirst && !(← classified.get))]
        return (u, ufbs, m, fbs, closed, recp, imp, cs, hSyms, rejects) : IO _)
  -- Strict validation admitted the whole module unchanged: no declaration was dropped or rejected
  unless fbMain == fbUnchecked && moduleExactEq rawMain rawUnchecked do
    throwError s!"SipMain.lean strict validated ingest diverged from raw ingest: fallbacks={fbMain}"
  -- `_lean_main` is an ingest fallback, never an ingested declaration, so 13 declarations validate
  unless rawMain.decls.length == 13 && fbMain.map (·.1) == ["_lean_main"] do
    throwError s!"SipMain.lean expected 13 validated declarations and the _lean_main ingest fallback, got {rawMain.decls.map (·.name)} fallbacks={fbMain}"
  unless harnessSyms.length == 5 && harnessSyms.contains "l_main___boxed" do
    throwError s!"SipMain.lean expected 5 harness-only declarations including l_main___boxed, got {harnessSyms}"
  for (sym, ok) in harnessRejects do
    unless ok do
      throwError s!"SipMain.lean harness corruption of {sym} was not rejected before classification"
  unless recMain.fallbackDecls == ["_lean_main"] do
    throwError s!"SipMain.lean expected sole _lean_main fallback, got {recMain.fallbackDecls}"
  unless recMain.unexplainedFallbacks.isEmpty do
    throwError s!"SipMain.lean unexpected unexplained fallbacks: {recMain.unexplainedFallbacks}"
  -- Every declaration in SipMain.lean validates; every SipRound declaration matches sipRoundRawModule
  for mainDecl in rawMain.decls do
    let some srcDecl := impureMain.find? (fun d => mangleDeclName "" d.name == mainDecl.name)
      | throwError s!"SipMain.lean missing impure LCNF declaration for {mainDecl.name}"
    unless validateDecl srcDecl mainDecl "" 16384 calleesMain do
      throwError s!"SipMain.lean IngestCert.validateDecl failed on {mainDecl.name}"
  for certDecl in sipRoundRawModule.decls do
    let some mainDecl := rawMain.findDecl? certDecl.name
      | throwError s!"SipMain.lean missing {certDecl.name} in validated ingested module"
    unless declExactEq mainDecl certDecl do
      throwError s!"SipMain.lean validated declaration {certDecl.name} diverged from SipRoundSlice"
  -- Optimized selected scalar declarations in SipMain.lean match SipRound.lean's selected module
  let selSip := selected sipRoundPath sipRoundRawModule [] .x86_64
  for fnName in sipRoundScalarNames do
    let some dMain := closedMain.findDecl? fnName
      | throwError s!"SipMain.lean hybrid cone dropped {fnName}"
    let some dSip := selSip.findDecl? fnName
      | throwError s!"SipRound.lean hybrid cone dropped {fnName}"
    unless declExactEq dMain dSip do
      throwError s!"SipMain.lean selected declaration {fnName} diverged from SipRound.lean"
  -- Full `pipeEmitFnOK` holds directly on the live 14-declaration `SipMain.lean` module
  unless pipeEmitFnOK emptyExtSig mainLabel rawMain fbMain sipRoundScalarNames "l_rotl64Sip" .x86_64 do
    throwError "SipMain.lean pipeEmitFnOK failed for l_rotl64Sip"
  unless pipeEmitFnOK emptyExtSig mainLabel rawMain fbMain sipRoundScalarNames "l_sipRoundV1" .x86_64 do
    throwError "SipMain.lean pipeEmitFnOK failed for l_sipRoundV1"
  -- Negative control: dropping `l_rotl64Sip` from `rawMain.decls` flips `pipeEmitFnOK` to `false`
  let brokenMain : LNIR0.Module :=
    { rawMain with decls := rawMain.decls.filter (·.name != "l_rotl64Sip") }
  if pipeEmitFnOK emptyExtSig mainLabel brokenMain fbMain ["l_sipRoundV1"] "l_sipRoundV1" .x86_64 then
    throwError "SipMain.lean broken helper mutant must be rejected by pipeEmitFnOK"

end LeanNative.Tests.ContinuitySlice
