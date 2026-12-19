import LeanNative.Proofs.Countdown.Binding

namespace LeanNative.Countdown.Binding.Tests

open Lean Elab Command LeanNative.IR

def mix (x k : UInt64) := (((x * 8 + 0) ^^^ k) ^^^ k)

@[noinline] def advance (x k : UInt64) := mix x k * 4 + (x - x)

def loop : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => loop n (a ^^^ advance (a + n.toUInt64) 17)

def withDeadOp (x : UInt64) : UInt64 :=
  let _ignored := x / x
  x

def unsupported : Nat → UInt64 → UInt64
  | 0, a => a
  | n+1, a => unsupported n (withDeadOp a + n.toUInt64)

run_cmd liftTermElabM do
  let stored := Source.observe (← getEnv) ``loop
  let (raw, _, []) ← IngestValidate.ingestValidatedModule "test" | throwError "ingest"
  let opt := proposed raw
  let sym := LCNFIngest.mangleDeclName "" stored.decl
  let some d := opt.findDecl? sym | throwError "missing loop"
  let refuse := fun (snapshot : Source.Snapshot) (reason : String) (m : LNIR0.Module) => do
    try
      replay `unexpected snapshot m
    catch ex =>
      if (← ex.toMessageData.toString) == "countdown: " ++ reason then return
      throw ex
    throwError "accepted {reason}"
  refuse (Source.observe (← getEnv) ``unsupported) "unsupported source step" opt
  let changed := stored.deps.map fun dep =>
    if dep.name == ``mix then { dep with body? := some (mkConst ``advance) } else dep
  refuse { stored with deps := changed } "invalid source snapshot" opt
  refuse stored "signature mismatch" { opt with externSigs := [] }
  refuse stored "missing or ambiguous retained declaration" { opt with decls := [] }
  refuse stored "missing or ambiguous retained declaration" { opt with decls := d :: opt.decls }
  refuse stored "changed declaration" { opt with decls := [{ d with body := .ret 1 }] }
  -- Four passes alone retain a cancelling XOR pair in this fixture.
  let other := LeanNative.Transform.optimizeModuleCore raw
  let some alt := other.findDecl? sym | throwError "missing alternative"
  let .ok altStep := Match.recognize alt | throwError "alternative should match"
  let (step, _) ← extract stored opt
  unless step = .xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 2)) do
    throwError "unexpected DAG step"
  if altStep = step then throwError "expected different step syntax"
  refuse stored "changed declaration" other
  for bad in [#[], #[stored, stored], #[{ stored with deps := changed }]] do
    let refused ← try
      discard <| replayCaptured (← getEnv) `badCapture ``loop bad opt
      pure false
    catch ex =>
      if (← ex.toMessageData.toString) != "countdown: missing or stale observation" then throw ex
      pure true
    unless refused do throwError "accepted invalid capture"
  let bound ← replayCaptured (← getEnv) `LeanNative.Countdown.Binding.Tests.verified ``loop #[stored] opt
  unless bound = step do throwError "wrong replay step"

example : ∀ n a, loop n a = srcFold (Bridge.wordStep
    (.xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 2)))) n a := verified

#print axioms verified

def replacement (x k : UInt64) := mix x k

-- Change only the proof environment after capturing a valid original.
run_cmd do
  let original ← getEnv
  let stored := Source.observe original ``loop
  let (raw, _, []) ← liftCoreM <| IngestValidate.ingestValidatedModule "test" | throwError "ingest"
  let opt := proposed raw
  elabCommand (← `(@[local csimp] theorem swapMix : mix = replacement := rfl))
  liftTermElabM do
    try
      discard <| replayFrom original `unexpectedSwap stored opt
    catch ex =>
      if (← ex.toMessageData.toString) == "countdown: invalid proof snapshot" then return
      throw ex
    throwError "accepted changed proof environment"

end LeanNative.Countdown.Binding.Tests
