import LeanNative
import LeanNative.Driver.BuildExe
import LeanNative.Driver.Main
import LeanNative.Proofs.Ingest.IngestCert
import LeanNative.Proofs.Continuity.SipRoundSlice

/-!
# Fail-closed CLI ingest validation gate (`LeanNative.Tests.IngestCliGateTests`)

Elaboration-time checks of `IngestValidate.ingestValidatedModule` and
`BuildExe.ingestValidatedForMode` (the path `build-exe`, `emit-llvm` and `ingest-check` take) on the
live `SipRound.lean` ingest:

1. all 8 `SipRound.lean` declarations validate, with 0 rejections and 0 fallbacks;
2. the duplicate-binder mutant of `l_sipRoundV1` is rejected by the validator, fails
   `--backend=lnir` and strict ingest closed;
3. under `--backend=hybrid` the rejected mutant is an `ingest_validate_rejected` fallback and never
   enters `proved_decls` or `compiled_decls`;
4. bypassing `validateDecl` (raw `ingestLocalImpureModule` + mutant) puts the mutant in
   `proved_decls`, so the gate of (3) fails on the bypass;
5. CLI entry points, positive: `ingestValidateInput` (what `ingest-check` prints) validates all 8
   declarations, and the single-pass `census` / `backend-plan` adapters (`censusValidated`,
   `planValidated`, `planRowValidated`) report exactly the validated declarations;
6. CLI entry points, corrupted: with the built-in duplicate-binder mutant the single-pass adapters
   refuse `census` / `backend-plan` / `backend-plan --program`, and the strict `classifyAndEmitSource`
   that `build-exe` and `emit-llvm` run throws for both `hybrid` and `lnir`;
6b. real CLI dispatch: a child `lean --run` of `LeanNative.Driver.Main`'s `main` (no prebuilt
   executable) runs `ingest-check` on `SipRound.lean`, exits 0 validating all 8 declarations, and
   exits non-zero rejecting `l_sipRoundV1` under `LEAN_NATIVE_INGEST_MUTANT=l_sipRoundV1`;
7. one input per command: with a `--from-olean` module whose `.olean` and source diverge, census and
   plan lower the module that was validated (the fresh `.olean`, or the source when the `.olean` is
   stale), a mutant on the other copy's declaration changes nothing, and a corrupted `.olean` falls
   back to the source before validation; through the shared `withIngestInput` choice (used by
   `classifyAndEmitSource`, `ingestValidateInput` and `withValidatedIngest`), a fresh `.olean` that
   fails before validation starts falls back to the source, while an exception after validation
   starts propagates and the source is never tried;
8. `optimize` (`optimizeValidated` = `Optimize.runOptimizeWith` + validated ingest): a rejection
   leaves none of the pre-existing receipt and certificate artifacts and never benchmarks; the
   unmutated run completes and writes a fresh `receipts.json`; cleanup removes only the current
   stem's `optimizeArtifactPaths`, so other stems' artifacts, unrelated files and an existing
   `outDir/.bench_bins` survive, and `bench` runs in a private directory that is removed afterwards;
9. production `unreach` (`⊥`, e.g. `Fin.elim0` after `_redArg`): the elaborated `fin0._redArg` LCNF
   body is exactly `unreach` and its ingest is exactly a unit binding followed by `unreachable`; it
   validates and passes the strict `build-exe` route; synthetic impure `reset` / `reuse` declarations
   (Lean 4.36 expands them before `saveImpure` unless `compiler.reuse` changes, but `LCNFIngest`
   lowers them) validate, including
   reuse with scalar padding, a reset inside a `cases` branch next to `unreach`, and reuse of a
   non-reset slot; a wrong reuse slot, reuse replaced by alloc, `unreachable` replaced by a return and
   a reuse of an out-of-scope reset slot are rejected.
-/

namespace LeanNative.Tests.IngestCliGate

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Driver
open LeanNative.Driver.BuildExe
open LeanNative.Proofs.Continuity

-- Run before any local `def` so `impureExt.getState baseEnv` is empty.
run_cmd do
  let baseEnv ← getEnv
  let sipSrc ← IO.FS.readFile sipRoundPath
  let mutantSym := "l_sipRoundV1"
  let dupBinder (m : LNIR0.Module) : LNIR0.Module :=
    { m with decls := m.decls.map fun d =>
        match d.params with
        | p :: _ :: _ =>
          if d.name == mutantSym then { d with params := d.params.dropLast ++ [{ d.params.getLast! with name := p.name }] }
          else d
        | _ => d }
  let gateHolds (r : BackendReceipt) : Bool :=
    !r.provedDecls.contains mutantSym && !r.compiledDecls.contains mutantSym
  let onSip {α : Type} (act : CoreM α) : Elab.Command.CommandElabM α :=
    Elab.Command.liftTermElabM <| (do
      let opts : Options := {}
      let (env, msgs) ← Elab.process sipSrc baseEnv opts (some sipRoundPath)
      if msgs.hasErrors then throw <| IO.userError s!"Elab.process failed on {sipRoundPath}"
      let ctx : Core.Context := { fileName := sipRoundPath, fileMap := sipSrc.toFileMap, options := opts }
      Prod.fst <$> act.toIO ctx { env := env } : IO α)
  let throws (act : CoreM Unit) : CoreM Bool := try act; pure false catch _ => pure true

  -- 1. All 8 SipRound declarations validate
  let (okMod, okFbs, okRej) ← onSip (IngestValidate.ingestValidatedModule sipRoundPath "")
  unless okRej.isEmpty && okFbs.isEmpty && okMod.decls.length == 8 do
    throwError s!"SipRound.lean: expected 8 validated decls, got {okMod.decls.map (·.name)} rejected={okRej}"

  -- 2. Duplicate binder names: rejected by the validator and fail-closed in `lnir` / strict ingest
  let (_, _, mutRej) ← onSip (IngestValidate.ingestValidatedModule sipRoundPath "" dupBinder)
  unless mutRej == [mutantSym] do
    throwError s!"duplicate-binder mutant: expected rejection of {mutantSym}, got {mutRej}"
  let (lnirThrows, strictThrows) ← onSip do
    let l ← throws (discard <| ingestValidatedForMode sipRoundPath .lnir (mutate := dupBinder))
    let s ← throws (discard <| ingestValidatedForMode sipRoundPath .hybrid true dupBinder)
    return (l, s)
  unless lnirThrows && strictThrows do
    throwError s!"duplicate-binder mutant must fail closed: lnir={lnirThrows} strict={strictThrows}"

  -- 3. Under `hybrid` the rejected mutant never enters `proved_decls` / `compiled_decls`
  let gatedRec ← onSip do
    let (m, fbs) ← ingestValidatedForMode sipRoundPath .hybrid (mutate := dupBinder)
    return (← classifyFromIngested sipRoundPath m fbs .hybrid .x86_64 "off").2
  unless gateHolds gatedRec && gatedRec.fallbackDecls.contains mutantSym do
    throwError s!"hybrid receipt admitted the rejected mutant: {gatedRec.toJson}"

  -- 4. Bypassing `validateDecl` fails the gate
  let bypassRec ← onSip do
    let (raw, fbs) ← ingestLocalImpureModule sipRoundPath ""
    return (← classifyFromIngested sipRoundPath (dupBinder raw) fbs .hybrid .x86_64 "off").2
  if gateHolds bypassRec then
    throwError s!"bypass mutant must reach proved_decls and fail the gate: {bypassRec.toJson}"

-- 5./6. CLI entry points on the real `withElaboratedFile` route
run_cmd do
  let mutant := dupBinderMutant "l_sipRoundV1"
  let isRej {α : Type} (r : Except (List String) α) (sym : String) : Bool :=
    match r with | .error rej => rej == [sym] | .ok _ => false
  let r ← (do
    let (okNames, okRej) ← ingestValidateInput sipRoundPath none `Main
    let (_, mutRej) ← ingestValidateInput sipRoundPath none `Main mutant
    let census ← censusValidated sipRoundPath none `Main false
    let plan ← planValidated sipRoundPath none `Main .hybrid
    let censusMut ← censusValidated sipRoundPath none `Main false mutant
    let planMut ← planValidated sipRoundPath none `Main .hybrid "off" mutant
    let row ← planRowValidated "R1" .hybrid
    let rowMut ← planRowValidated "R1" .hybrid "off" (dupBinderMutant "l_mix3")
    let strictThrows (mode : BackendMode) : IO Bool := do
      try
        discard <| classifyAndEmitSource sipRoundPath mode .x86_64 "off" (strict := true) (mutate := mutant)
        pure false
      catch e => pure ((toString e).startsWith "[lean-native] fail-closed: ingest validation rejected")
    return (okNames, okRej, mutRej, census, plan, isRej censusMut "l_sipRoundV1",
      isRej planMut "l_sipRoundV1", row, isRej rowMut "l_mix3", ← strictThrows .hybrid,
      ← strictThrows .lnir) : IO _)
  let (okNames, okRej, mutRej, census, plan, censusRej, planRej, row, rowRej, hybThrows, lnirThrows) := r
  unless okNames.length == 8 && okRej.isEmpty do
    throwError s!"CLI positive: validated={okNames} rejected={okRej}"
  let .ok censusJson := census | throwError "CLI positive: census refused the unmutated input"
  let .ok planRec := plan | throwError "CLI positive: backend-plan refused the unmutated input"
  let .ok rowRec := row | throwError "CLI positive: backend-plan --program R1 refused the unmutated row"
  let some proved := (censusJson.getObjValAs? (List String) "proved").toOption
    | throwError s!"CLI positive: census JSON without `proved`: {censusJson.compress}"
  unless proved.all okNames.contains && planRec.provedDecls.all okNames.contains && !planRec.provedDecls.isEmpty do
    throwError s!"CLI positive: census/plan lowered declarations outside the validated set: census={proved} plan={planRec.provedDecls}"
  unless rowRec.provedDecls.contains "l_mix3" do
    throwError s!"CLI positive: --program R1 plan: {rowRec.toJson}"
  unless mutRej == ["l_sipRoundV1"] && censusRej && planRej && rowRej do
    throwError s!"CLI corrupted: rejected={mutRej} census={censusRej} plan={planRej} program={rowRej} (all must refuse)"
  unless hybThrows && lnirThrows do
    throwError s!"CLI corrupted: strict build-exe/emit-llvm route must fail closed: hybrid={hybThrows} lnir={lnirThrows}"

-- 6b. Real CLI dispatch and process exit status (not the library adapters of 5./6.): a child
--     `lean --run` of a stub that only imports `LeanNative.Driver.Main` executes that module's
--     top-level `main` (= `runMain`, the `lean-native` executable's entry point) from the `.olean`s
--     this test module was just built against, so the check needs no prebuilt
--     `.lake/build/bin/lean-native` and can never run a stale one. `ingest-check SipRound.lean` must
--     exit 0 validating all 8 declarations; with `LEAN_NATIVE_INGEST_MUTANT=l_sipRoundV1` it must
--     exit non-zero rejecting exactly that declaration.
run_cmd do
  let r ← (do
    let (expected, _) ← ingestValidateInput sipRoundPath none `Main
    let nonce ← IO.monoNanosNow
    let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
    let dir := System.FilePath.mk s!"{tmpBase}/lean-native-cli-dispatch-{nonce}"
    IO.FS.createDirAll dir
    let stub := dir / "CliDispatch.lean"
    let lean := ((← resolveLeanSysroot) / "bin" / "lean").toString
    let runCli (mutant : Option String) : IO IO.Process.Output :=
      IO.Process.output { cmd := lean, args := #["--run", stub.toString, "ingest-check", sipRoundPath],
                          env := #[("LEAN_NATIVE_INGEST_MUTANT", mutant)] }
    try
      IO.FS.writeFile stub "import LeanNative.Driver.Main\n"
      return (expected, ← runCli none, ← runCli (some "l_sipRoundV1"))
    finally
      try IO.FS.removeDirAll dir catch _ => pure ()
    : IO _)
  let (expected, pos, neg) := r
  let fields (out : IO.Process.Output) : Option (List String × List String) := do
    let j ← (Json.parse out.stdout.trimAscii.toString).toOption
    return (← (j.getObjValAs? (List String) "validated").toOption, ← (j.getObjValAs? (List String) "rejected").toOption)
  let describe (out : IO.Process.Output) := s!"exit={out.exitCode} stdout={out.stdout} stderr={out.stderr}"
  let some (posOk, posRej) := fields pos | throwError s!"CLI dispatch positive: no ingest-check JSON: {describe pos}"
  unless pos.exitCode == 0 && posRej.isEmpty && posOk.length == 8 && posOk == expected do
    throwError s!"CLI dispatch positive: expected exit 0 with all 8 of {expected} validated: {describe pos}"
  let some (negOk, negRej) := fields neg | throwError s!"CLI dispatch mutant: no ingest-check JSON: {describe neg}"
  unless neg.exitCode != 0 && negRej == ["l_sipRoundV1"] && negOk == expected.erase "l_sipRoundV1" do
    throwError s!"CLI dispatch mutant: LEAN_NATIVE_INGEST_MUTANT=l_sipRoundV1 must exit non-zero rejecting it: {describe neg}"

-- 7. Divergent `.olean` and source for one `--from-olean` module: census and plan lower exactly the
--    validated copy. The `.olean` goes to `.lake/build/lib/lean` (an `oleanSearchDirs` entry) and is
--    removed afterwards.
run_cmd do
  let r ← (do
    let nonce ← IO.monoNanosNow
    let modName := Name.mkStr (Name.mkStr .anonymous "LeanNativeIngestFixture") s!"Div{nonce}"
    let oleanDir := System.FilePath.mk ".lake/build/lib/lean/LeanNativeIngestFixture"
    let olean := oleanDir / s!"Div{nonce}.olean"
    let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
    let dir := System.FilePath.mk s!"{tmpBase}/lean-native-ingest-fixture-{nonce}"
    IO.FS.createDirAll dir
    IO.FS.createDirAll oleanDir
    let srcA := (dir / "A.lean").toString
    let src := (dir / s!"Div{nonce}.lean").toString
    let alphaSrc := "@[noinline] def alpha (a b : UInt64) : UInt64 := a * 3 + b\ndef main : IO Unit := IO.println (alpha 1 2)\n"
    let betaSrc := "@[noinline] def beta (x y : UInt64) : UInt64 := x ^^^ y\ndef main : IO Unit := IO.println (beta 1 2)\n"
    let compileAlpha : IO Unit := do
      let out ← IO.Process.output
        { cmd := ((← resolveLeanSysroot) / "bin" / "lean").toString, args := #[s!"--root={dir}", "-o", olean.toString, srcA] }
      if out.exitCode != 0 then throw <| IO.userError s!"lean -o failed: {out.stderr}"
    let proved (r : Except (List String) Json) : List String :=
      match r with
      | .ok j => ((j.getObjValAs? (List String) "proved").toOption).getD []
      | .error _ => []
    let planned (r : Except (List String) BackendReceipt) : List String :=
      match r with | .ok p => p.provedDecls | .error _ => []
    let rejects {α : Type} (r : Except (List String) α) (sym : String) : Bool :=
      match r with | .error rej => rej == [sym] | .ok _ => false
    let census (m : LNIR0.Module → LNIR0.Module) := censusValidated src (some modName) modName false m
    let plan (m : LNIR0.Module → LNIR0.Module) := planValidated src (some modName) modName .hybrid "off" m
    try
      IO.FS.writeFile srcA alphaSrc
      -- (a) fresh `.olean` (alpha) newer than a divergent source (beta): the `.olean` is the input.
      IO.FS.writeFile src betaSrc
      IO.sleep 50
      compileAlpha
      let freshCensus := proved (← census id)
      let freshPlan := planned (← plan id)
      let freshRejAlpha := rejects (← census (dupBinderMutant "l_alpha")) "l_alpha" &&
        rejects (← plan (dupBinderMutant "l_alpha")) "l_alpha"
      let freshIgnoresBeta := (proved (← census (dupBinderMutant "l_beta"))).contains "l_alpha"
      -- Shared input choice: failure before validation falls back, failure after it propagates.
      let sourceTried ← IO.mkRef false
      let onSource (_ : String) : IO String := do sourceTried.set true; pure "source"
      let preFallback ← withIngestInput src (some modName)
        (fun _ _ _ => throw <| IO.userError "import failed before validation") onSource
      let preSourceTried ← sourceTried.get
      sourceTried.set false
      let postOutcome ← try
          withIngestInput src (some modName)
            (fun started _ _ => do started.set true; throw <| IO.userError "failed after validation started")
            onSource
        catch e => pure s!"threw: {e}"
      let postSourceTried ← sourceTried.get
      let helperOk := preFallback == "source" && preSourceTried &&
        postOutcome == "threw: failed after validation started" && !postSourceTried
      -- (b) stale `.olean` (alpha) older than the rewritten source (beta): the source is the input.
      IO.sleep 50
      IO.FS.writeFile src betaSrc
      let staleCensus := proved (← census id)
      let stalePlan := planned (← plan id)
      let staleRejBeta := rejects (← census (dupBinderMutant "l_beta")) "l_beta" &&
        rejects (← plan (dupBinderMutant "l_beta")) "l_beta"
      let staleIgnoresAlpha := (planned (← plan (dupBinderMutant "l_alpha"))).contains "l_beta"
      -- (c) corrupted `.olean` (magic header, garbage body) newer than the source: the import fails
      --     before validation, so the source is validated and lowered.
      IO.FS.writeFile olean "olean-corrupted-body"
      let corruptCensus := proved (← census id)
      let corruptRejBeta := rejects (← census (dupBinderMutant "l_beta")) "l_beta"
      return (freshCensus, freshPlan, freshRejAlpha, freshIgnoresBeta, staleCensus, stalePlan,
        staleRejBeta, staleIgnoresAlpha, corruptCensus, corruptRejBeta, helperOk)
    finally
      try IO.FS.removeFile olean catch _ => pure ()
      try IO.FS.removeDirAll dir catch _ => pure ()
      try IO.FS.removeDir oleanDir catch _ => pure ()
    : IO _)
  let (freshCensus, freshPlan, freshRejAlpha, freshIgnoresBeta, staleCensus, stalePlan, staleRejBeta,
    staleIgnoresAlpha, corruptCensus, corruptRejBeta, helperOk) := r
  unless helperOk do
    throwError "withIngestInput: a pre-validation failure must fall back to the source and a post-validation failure must propagate without trying the source"
  let only (xs : List String) (yes no : String) : Bool := xs.contains yes && !xs.any (·.startsWith no)
  unless only freshCensus "l_alpha" "l_beta" && only freshPlan "l_alpha" "l_beta" && freshRejAlpha && freshIgnoresBeta do
    throwError s!"fresh divergent .olean: census={freshCensus} plan={freshPlan} rejAlpha={freshRejAlpha} ignoresBeta={freshIgnoresBeta}"
  unless only staleCensus "l_beta" "l_alpha" && only stalePlan "l_beta" "l_alpha" && staleRejBeta && staleIgnoresAlpha do
    throwError s!"stale divergent .olean: census={staleCensus} plan={stalePlan} rejBeta={staleRejBeta} ignoresAlpha={staleIgnoresAlpha}"
  unless only corruptCensus "l_beta" "l_alpha" && corruptRejBeta do
    throwError s!"corrupted .olean: census={corruptCensus} rejBeta={corruptRejBeta}"

-- 8. `optimize`: stale artifacts are cleared before the validated ingest, a rejection never benchmarks
--    and leaves no artifact; the unmutated run completes and writes a fresh receipt. Cleanup is scoped
--    to the current stem's manifest and the benchmark never touches `outDir/.bench_bins`.
run_cmd do
  let r ← (do
    let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
    let outDir := System.FilePath.mk s!"{tmpBase}/lean-native-opt-gate-{← IO.monoNanosNow}"
    let stem := Optimize.optimizeSourceStem sipRoundPath
    let rawSipModule := LeanNative.Proofs.Continuity.sipRoundRawModule
    let benchRan ← IO.mkRef false
    let benchDirs ← IO.mkRef ([] : List System.FilePath)
    -- Same `.bench_bins` create/remove as `realOptimizeBench`, on the directory it is handed.
    let fakeBench : System.FilePath → LNIR0.Module → List (String × String) → String → Nat →
        IO Optimize.BenchOutcome :=
      fun dir _ _ _ _ => do
        benchRan.set true
        benchDirs.modify (· ++ [dir])
        IO.FS.createDirAll (dir / ".bench_bins")
        IO.FS.writeFile (dir / ".bench_bins" / "ref_bin") "bin"
        IO.FS.removeDirAll (dir / ".bench_bins")
        pure ([], 0, [])
    let unrelated : List System.FilePath :=
      [outDir / ".bench_bins" / "user.bin", outDir / "notes.txt", outDir / "certs" / "keep.txt",
       outDir / "OtherOptimized.lean", outDir / "certs" / "Certs" / "OtherCert.lean"]
    let plantUnrelated : IO Unit := do
      for p in unrelated do
        if let some d := p.parent then IO.FS.createDirAll d
        IO.FS.writeFile p "unrelated\n"
    let unrelatedMissing : IO (List String) := do
      let mut missing : List String := []
      for p in unrelated do
        unless (← p.pathExists) && (← IO.FS.readFile p) == "unrelated\n" do missing := missing ++ [p.toString]
      return missing
    let plant : IO Unit := do
      for p in Optimize.optimizeArtifactPaths outDir stem do
        if let some d := p.parent then IO.FS.createDirAll d
        IO.FS.writeFile p "stale artifact from a previous run\n"
    try
      unless !(Optimize.optimizeArtifactPaths outDir stem).any (unrelated.contains ·) do
        throw <| IO.userError "unrelated fixture overlaps the optimize manifest"
      plantUnrelated
      plant
      let rejected ← try
        discard <| optimizeValidated sipRoundPath outDir 11 (dupBinderMutant "l_sipRoundV1") fakeBench
        pure false
      catch e => pure ((toString e).startsWith "[lean-native] optimize: fail-closed: ingest validation rejected")
      let mut leftovers : List String := []
      for p in Optimize.optimizeArtifactPaths outDir stem do
        if ← p.pathExists then leftovers := leftovers ++ [p.toString]
      let rejBenchRan ← benchRan.get
      plant
      let recp ← optimizeValidated sipRoundPath outDir 11 id fakeBench
      let receipt ← IO.FS.readFile (outDir / "certs" / "receipts.json")
      let staleSurvived ← (outDir / s!"{stem}Optimized.lean").pathExists
      let missing ← unrelatedMissing
      -- The SipRound gate does not benchmark, so drive the bench wrapper `optimizeValidated` uses directly.
      discard <| withPrivateBenchDir fakeBench rawSipModule [] "" 11
      let missingAfterBench ← unrelatedMissing
      let dirs ← benchDirs.get
      let mut privateBench := dirs.length == 1 && missingAfterBench.isEmpty
      for d in dirs do
        privateBench := privateBench && d != outDir && !(← d.pathExists)
      return (rejected, leftovers, rejBenchRan, recp.sourceFile, receipt, staleSurvived, missing,
        privateBench)
    finally
      try IO.FS.removeDirAll outDir catch _ => pure ()
    : IO _)
  let (rejected, leftovers, rejBenchRan, srcFile, receipt, staleSurvived, missing, privateBench) := r
  unless missing.isEmpty do
    throwError s!"optimize cleanup removed or changed files outside the current stem manifest: {missing}"
  unless rejected && leftovers.isEmpty && !rejBenchRan do
    throwError s!"optimize corrupted: rejected={rejected} leftovers={leftovers} benchRan={rejBenchRan}"
  unless srcFile == sipRoundPath && !(receipt.startsWith "stale") && !staleSurvived do
    throwError s!"optimize positive: source={srcFile} receipt={receipt.take 80} staleOptimized={staleSurvived}"
  unless privateBench do
    throwError "optimize bench must run once in a fresh private directory (never outDir) that is removed afterwards, leaving outDir/.bench_bins intact"

-- 9. `unreach` and `reset` / `reuse`
run_cmd do
  -- (a) production `unreach`: `fin0._redArg` is `⊥` after Lean 4.36's impure pipeline.
  let r ← (do
    let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
    let dir := System.FilePath.mk s!"{tmpBase}/lean-native-unreach-{← IO.monoNanosNow}"
    IO.FS.createDirAll dir
    let src := (dir / "Unreach.lean").toString
    try
      IO.FS.writeFile src ("@[noinline] def fin0 (n : Fin 0) : UInt64 := n.elim0\n" ++
        "def main : IO Unit := IO.println \"ok\"\n")
      let (names, rejected) ← ingestValidateInput src none `Main
      let (_, recp, _) ← classifyAndEmitSource src .hybrid .x86_64 "off" (strict := true)
      -- The fixture really exercises `unreach`: the LCNF body is `unreach` and the ingest is
      -- `unreachable` after the unit binding of the erased `Fin 0` argument.
      let exercised ← withElaboratedFile src `Main do
        let (m, _, _) ← IngestValidate.ingestValidatedModule src ""
        let (srcs, _) ← IngestValidate.localImpureSources ""
        let srcUnreach := srcs.any fun d =>
          d.name == `fin0._redArg && match d.value with | .code (.unreach _) => true | _ => false
        let lnUnreach := match m.findDecl? "l_fin0___redArg" with
          | some d => match d.body with | .letLit _ .unit .unit .unreachable => true | _ => false
          | none => false
        return srcUnreach && lnUnreach
      return (names, rejected, recp.provedDecls, exercised)
    finally
      try IO.FS.removeDirAll dir catch _ => pure ()
    : IO _)
  let (names, rejected, proved, exercised) := r
  unless exercised do
    throwError "unreach: fin0._redArg is not `unreach` in LCNF and `unreachable` after ingest; the fixture does not exercise unreach"
  unless rejected.isEmpty && names.contains "l_fin0___redArg" && proved.contains "l_fin0___redArg" do
    throwError s!"unreach: validated={names} rejected={rejected} proved={proved}"

  -- (b) synthetic impure declarations.
  let obj : Expr := .const `obj []
  let fv (n : String) : FVarId := ⟨Name.mkSimple n⟩
  let param (n : String) : Compiler.LCNF.Param .impure :=
    { fvarId := fv n, binderName := Name.mkSimple n, type := obj, borrow := false }
  let letD (n : String) (v : Compiler.LCNF.LetValue .impure) : Compiler.LCNF.LetDecl .impure :=
    { fvarId := fv n, binderName := Name.mkSimple n, type := obj, value := v }
  let mkDecl (nm : String) (ps : List String) (body : Compiler.LCNF.Code .impure) : Compiler.LCNF.Decl .impure :=
    { name := Name.mkSimple nm, levelParams := [], params := (ps.map param).toArray,
      type := ps.foldr (fun _ t => .forallE `x obj t .default) obj, value := .code body,
      inlineAttr? := none }
  let prodMk : Compiler.LCNF.CtorInfo := { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }
  let boxMk : Compiler.LCNF.CtorInfo := { name := `Boxed.mk, cidx := 0, size := 1, usize := 0, ssize := 8 }
  let consInfo : Compiler.LCNF.CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
  let nilInfo : Compiler.LCNF.CtorInfo := { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }
  let projs (k : Compiler.LCNF.Code .impure) : Compiler.LCNF.Code .impure :=
    .let (letD "a" (.oproj 0 (fv "p"))) <| .let (letD "b" (.oproj 1 (fv "p"))) <|
      .inc (fv "a") 1 true false <| .inc (fv "b") 1 true false k
  let resetReuse (slot : String) (info : Compiler.LCNF.CtorInfo) (args : Array (Compiler.LCNF.Arg .impure)) :
      Compiler.LCNF.Code .impure :=
    .let (letD "r" (.reset 2 (fv "p"))) <| .let (letD "y" (.reuse (fv slot) info false args)) <| .return (fv "y")
  let swap := mkDecl "rrSwap" ["p"] (projs (resetReuse "r" prodMk #[.fvar (fv "b"), .fvar (fv "a")]))
  let padded := mkDecl "rrPadded" ["p"] (projs (resetReuse "r" boxMk #[.fvar (fv "a")]))
  let branch := mkDecl "rrBranch" ["p"] <| .cases ⟨``List, obj, fv "p", #[
      .ctorAlt nilInfo (.unreach obj),
      .ctorAlt consInfo (projs (resetReuse "r" consInfo #[.fvar (fv "b"), .fvar (fv "a")]))]⟩
  let direct := mkDecl "rrDirect" ["p"] (projs
    (.let (letD "y" (.reuse (fv "p") prodMk false #[.fvar (fv "b"), .fvar (fv "a")])) (.return (fv "y"))))
  -- The reset lives in the `nil` branch; the `cons` branch reuses its (out-of-scope) slot.
  let escaped := mkDecl "rrEscaped" ["p"] <| .cases ⟨``List, obj, fv "p", #[
      .ctorAlt nilInfo (.let (letD "r" (.reset 2 (fv "p"))) (.return (fv "r"))),
      .ctorAlt consInfo (projs (.let (letD "y" (.reuse (fv "r") prodMk false #[.fvar (fv "b"), .fvar (fv "a")]))
        (.return (fv "y"))))]⟩
  let ingest (d : Compiler.LCNF.Decl .impure) : Option LNIR0.Decl := (lowerImpureDecl d).toOption
  let valid (src : Compiler.LCNF.Decl .impure) (d : LNIR0.Decl) : Bool := IngestValidate.validateDecl src d
  for src in [swap, padded, branch, direct] do
    let some d := ingest src | throwError s!"ingest refused synthetic {src.name}: {(lowerImpureDecl src).toOption.isSome}"
    unless valid src d do throwError s!"validator rejects the ingest of valid {src.name}"
  -- Corruptions of a validated reset/reuse ingest stay rejected.
  let rec mapCode (f : LNIR0.Code → Option LNIR0.Code) : Nat → LNIR0.Code → LNIR0.Code
    | 0, c => c
    | n + 1, c => match f c with
      | some c' => c'
      | none => match c with
        | .letLit d t l k => .letLit d t l (mapCode f n k)
        | .letOp d t o a k => .letOp d t o a (mapCode f n k)
        | .rcInc s k' k => .rcInc s k' (mapCode f n k)
        | .alloc d t o s k => .alloc d t o s (mapCode f n k)
        | .cases s as df => .cases s (as.map fun
            | .ctorAlt t ob sb b => .ctorAlt t ob sb (mapCode f n b)
            | .litAlt l b => .litAlt l (mapCode f n b)) (df.map (mapCode f n))
        | c => c
  let some dSwap := ingest swap | throwError "rrSwap ingest"
  let some dBranch := ingest branch | throwError "rrBranch ingest"
  let wrongSlot := { dSwap with body := mapCode (fun
      | .reuse d slot tag os ss k => some (.reuse d (slot + 1) tag os ss k) | _ => none) 64 dSwap.body }
  let toAlloc := { dSwap with body := mapCode (fun
      | .reuse d _ tag os ss k => some (.alloc d tag os ss k) | _ => none) 64 dSwap.body }
  let noUnreach := { dBranch with body := mapCode (fun
      | .unreachable => some (.ret 0) | _ => none) 64 dBranch.body }
  unless wrongSlot.body != dSwap.body && toAlloc.body != dSwap.body && noUnreach.body != dBranch.body do
    throwError "reset/reuse corruption fixtures did not change the ingest output"
  if valid swap wrongSlot || valid swap toAlloc || valid branch noUnreach then
    throwError s!"corrupted reset/reuse/unreach admitted: slot={valid swap wrongSlot} alloc={valid swap toAlloc} unreach={valid branch noUnreach}"
  -- An out-of-scope reset slot has no normal form, so no declaration validates against it.
  if (IngestValidate.normDecl escaped "" 16384 []).isSome || (ingest escaped).isSome then
    throwError "reuse of an out-of-scope reset slot must be refused by ingest and validator"
  if valid escaped dSwap then throwError "out-of-scope reset slot: validator admitted a declaration"

/-- info: 'LeanNative.Proofs.Ingest.ingest_validated_unique_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanNative.Proofs.Ingest.ingest_validated_unique_core

end LeanNative.Tests.IngestCliGate
