import LeanNative.IR.RealLCNFSemantics
import LeanNative.IR.RealLCNFCallSemantics
import LeanNative.IR.RealLCNFRecSemantics
import LeanNative.Semantics.EvalCalls
import LeanNative.Semantics.EvalRec

/-!
# H1.1 Separation Pin: `RealLCNF*Semantics` & `Eval*` must not (transitively) import the lowerer

This module imports ONLY the semantics modules (`RealLCNFSemantics`, `RealLCNFCallSemantics`,
`RealLCNFRecSemantics`, `EvalCalls`, `EvalRec`) and asserts, against the elaboration environment,
that the lowerer module `LeanNative.IR.RealLCNFBridge` is not among the transitively imported
modules, while `LeanNative.IR.RealLCNFShared` and all five semantics modules are (the positive
controls proving the module-index lookup works). An edit that re-introduces
`import LeanNative.IR.RealLCNFBridge` anywhere in the semantics' import closure turns this module
red at build time.
-/

namespace LeanNative.Tests.RealLCNFSeparationPin

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for expected in [
    `LeanNative.IR.RealLCNFShared,
    `LeanNative.IR.RealLCNFSemantics,
    `LeanNative.IR.RealLCNFCallSemantics,
    `LeanNative.IR.RealLCNFRecSemantics,
    `LeanNative.Semantics.EvalCalls,
    `LeanNative.Semantics.EvalRec
  ] do
    if (env.getModuleIdx? expected).isNone then
      throwError s!"separation pin: positive control failed — {expected} is not an imported module (the module-index lookup itself is broken)"
  if (env.getModuleIdx? `LeanNative.IR.RealLCNFBridge).isSome then
    throwError "separation pin: semantics closure transitively imports the lowerer module LeanNative.IR.RealLCNFBridge (H1.1 separation regressed)"
  IO.println "[real-lcnf-separation-pin] OK: RealLCNF*Semantics + EvalCalls/EvalRec import RealLCNFShared and not RealLCNFBridge"

end LeanNative.Tests.RealLCNFSeparationPin
