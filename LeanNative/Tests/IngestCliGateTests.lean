import LeanNative
import LeanNative.Driver.BuildExe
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
   declarations and `ingestGate` (run before `census` / `backend-plan` / `optimize`) admits them;
6. CLI entry points, corrupted: with the built-in duplicate-binder mutant `ingestGate` refuses
   `census` / `backend-plan` / `optimize`, and the strict `classifyAndEmitSource` that `build-exe` and
   `emit-llvm` run throws for both `hybrid` and `lnir`.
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
  let r ← (do
    let (okNames, okRej) ← ingestValidateInput sipRoundPath none `Main
    let gateOk ← ingestGate "census" sipRoundPath none `Main
    let (_, mutRej) ← ingestValidateInput sipRoundPath none `Main mutant
    let gateMut ← ingestGate "census" sipRoundPath none `Main mutant
    let strictThrows (mode : BackendMode) : IO Bool := do
      try
        discard <| classifyAndEmitSource sipRoundPath mode .x86_64 "off" (strict := true) (mutate := mutant)
        pure false
      catch e => pure ((toString e).startsWith "[lean-native] fail-closed: ingest validation rejected")
    return (okNames.length, okRej, gateOk, mutRej, gateMut, ← strictThrows .hybrid, ← strictThrows .lnir) : IO _)
  let (nOk, okRej, gateOk, mutRej, gateMut, hybThrows, lnirThrows) := r
  unless nOk == 8 && okRej.isEmpty && gateOk do
    throwError s!"CLI positive: validated={nOk} rejected={okRej} gate={gateOk}"
  unless mutRej == ["l_sipRoundV1"] && !gateMut do
    throwError s!"CLI corrupted: rejected={mutRej} gate={gateMut} (gate must refuse)"
  unless hybThrows && lnirThrows do
    throwError s!"CLI corrupted: strict build-exe/emit-llvm route must fail closed: hybrid={hybThrows} lnir={lnirThrows}"

/-- info: 'LeanNative.Proofs.Ingest.ingest_validated_unique_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanNative.Proofs.Ingest.ingest_validated_unique_core

end LeanNative.Tests.IngestCliGate
