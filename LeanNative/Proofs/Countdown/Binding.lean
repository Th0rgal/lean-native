import LeanNative.Driver.CountdownBeforeLowering
import LeanNative.Driver.CountdownStepSyntax
import LeanNative.Proofs.AxiomCone
import LeanNative.Driver.CountdownAttributes
import LeanNative.IR.IngestValidate
import LeanNative.Transform.DagLand
import LeanNative.Transform.Pipeline
import LeanNative.Backend.CountdownMatch
import LeanNative.Proofs.Countdown.SourceProof

/-!
An inert source proof for a retained countdown declaration. Reconstruct the default
unskipped DAG proposal independently of the benchmark callback. A different proposal
that changes the selected declaration must fail closed. This checks one declaration,
not module closure, lowering, linked code, or provenance of the imported environment.
-/

namespace LeanNative.Countdown.Binding

open Lean LeanNative.IR LeanNative.Transform

/-- Only the default proposal, before any FastCheck exclusions. -/
def proposed (raw : LNIR0.Module) : LNIR0.Module :=
  optimizeModuleCore { raw with decls := raw.decls.map fun d =>
    { d with body := DagLand.proposeSubCones DagLand.produce d.body } }

/-- Check against the original compiler environment, before adding any proof imports. -/
def extract (stored : Source.Snapshot) (retained : LNIR0.Module)
    (pkgPfx : String := "") : CoreM (WordExpr × Array Name) := do
  let .ok deps := Attributes.check (← getEnv) stored
    | throwError "countdown: invalid source snapshot"
  unless (StepSyntax.recognize (← getEnv) stored).isSome do
    throwError "countdown: unsupported source step"
  let root := stored.decl
  let sym := LCNFIngest.mangleDeclName pkgPfx root
  let (srcs, callees) ← IngestValidate.localImpureSources pkgPfx
  let [src] := srcs.filter (fun d => LCNFIngest.mangleDeclName pkgPfx d.name == sym)
    | throwError "countdown: missing or ambiguous source"
  unless src.name == root && src.safe && src.recursive &&
      src.params.map (·.borrow) == #[false, false] do
    throwError "countdown: source ownership"
  let [(n, c)] := callees.filter (·.2.sym == sym)
    | throwError "countdown: missing or ambiguous callee"
  let args : List LNIRType := [.obj, .scalar .i64]
  unless n == root && c.arity == 2 && c.keep == [true, true] && c.params == args &&
      c.retTy == .scalar .i64 && !c.isExtern && !c.directExtern && c.constRead?.isNone do
    throwError "countdown: callee identity"
  let (raw, fallback, []) ← IngestValidate.ingestValidatedModule retained.moduleName pkgPfx
    | throwError "countdown: ingest rejection"
  let [d] := raw.decls.filter (·.name == sym)
    | throwError "countdown: missing or ambiguous raw declaration"
  unless !fallback.any (·.1 == sym) && IngestValidate.validateDecl src d pkgPfx 16384 callees do
    throwError "countdown: raw declaration mismatch"
  unless retained.externSigs == raw.externSigs && retained.constReads == raw.constReads &&
      !raw.constReads.any (·.1 == sym) &&
      raw.externSigs.filter (·.1 == sym) == [(sym, args, .scalar .i64)] do
    throwError "countdown: signature mismatch"
  let [expected] := (proposed raw).decls.filter (·.name == sym)
    | throwError "countdown: missing or ambiguous proposal"
  let [actual] := retained.decls.filter (·.name == sym)
    | throwError "countdown: missing or ambiguous retained declaration"
  unless actual.exactEq expected do throwError "countdown: changed declaration"
  let .ok step := Match.recognize actual | throwError "countdown: unsupported shape"
  return (step, deps)

/-- Same-environment replay. The theorem relates the source to the extracted step.
It does not assert correctness of the compiler passes. -/
def replay (thm : Name) (stored : Source.Snapshot) (retained : LNIR0.Module)
    (pkgPfx : String := "") : MetaM Unit := do
  let (step, deps) ← extract stored retained pkgPfx
  SourceProof.addSourceProof thm stored.decl step deps

/-- Use a fresh Core state for the original module. Importing proof support can
change unrelated specialization decisions. The proof environment must independently
agree on the snapshot and dependencies. Both environments require external pinning.
Run in a private proof environment and discard that environment on failure. -/
def replayFrom (original : Environment) (thm : Name) (stored : Source.Snapshot)
    (retained : LNIR0.Module) (pkgPfx : String := "") : MetaM WordExpr := do
  let ((step, deps), _) ← (extract stored retained pkgPfx).toIO
    { fileName := retained.moduleName, fileMap := default } { env := original }
  let .ok current := Attributes.check (← getEnv) stored
    | throwError "countdown: invalid proof snapshot"
  unless current == deps do throwError "countdown: changed proof dependencies"
  SourceProof.addSourceProof thm stored.decl step current
  for ax in ← collectAxioms thm do
    unless LeanNative.Proofs.allowedPureAxioms.contains ax do
      throwError "countdown: unexpected axiom {ax}"
  let violations := LeanNative.Proofs.auditCone (← getEnv) [thm]
  unless violations.isEmpty do
    throwError "countdown: {LeanNative.Proofs.renderConeViolations violations}"
  return step

/-- Diagnostic entry requiring a unique current side-table row for binder zero.
The caller supplies the original module environment and owns both frontend pins. -/
def replayCaptured (original : Environment) (thm root : Name)
    (table : BeforeLowering.Table) (retained : LNIR0.Module) (pkgPfx : String := "") :
    MetaM WordExpr := do
  let some stored := BeforeLowering.lookup original table root 0
    | throwError "countdown: missing or stale observation"
  replayFrom original thm stored retained pkgPfx

end LeanNative.Countdown.Binding
