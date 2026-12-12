import LeanNative.Driver.Census
import LeanNative.Proofs.Ingest.IngestCert

open Lean LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Proofs.Ingest

def runOne (file modStr : String) : IO Unit := do
  let modName := LeanNative.Driver.Census.parseModuleName modStr
  try
    let r ← LeanNative.Driver.BuildExe.withElaboratedFile file modName do
      let env ← getEnv
      let impureDecls := (Lean.Compiler.LCNF.impureExt.getState env).toList.map Prod.snd
      let localNames := impureDecls.map (·.name)
      let mut calleeNames : List Lean.Name := []
      for d in impureDecls do
        if let .code code := d.value then
          for n in collectCalleeNames 16384 code do
            if !calleeNames.contains n && (matchScalarPrimOp? n).isNone then
              calleeNames := calleeNames ++ [n]
      let mut callees : List (Lean.Name × CalleeInfo) := []
      for n in calleeNames do
        if let some info ← calleeInfo? "" localNames n then
          callees := callees ++ [(n, info)]
      let mut ingested := 0
      let mut valid : List String := []
      let mut inSubsetFail : List String := []
      for d in impureDecls do
        if let .extern _ := d.value then continue
        if d.params.isEmpty then continue
        match lowerImpureDecl d "" (callees := callees) with
        | .ok ld =>
          ingested := ingested + 1
          if validateDecl d ld (callees := callees) then valid := valid ++ [ld.name]
          else if (normDecl d "" 16384 callees).isSome then inSubsetFail := inSubsetFail ++ [ld.name]
        | .error _ => pure ()
      return (ingested, valid, inSubsetFail)
    let (ing, valid, bad) := r
    IO.println s!"{modStr}: ingestedDecls={ing} validated={valid.length} normalizerAcceptsButMismatch={bad.length} {bad} validNames={valid}"
  catch e => IO.println s!"{modStr}: ERROR {e}"

unsafe def main (args : List String) : IO Unit := do
  Lean.enableInitializersExecution
  match args with
  | [f, m] => runOne f m
  | _ => IO.println "usage"
