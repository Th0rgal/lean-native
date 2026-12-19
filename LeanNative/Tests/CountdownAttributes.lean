import LeanNative.Driver.CountdownAttributes

namespace LeanNative.Countdown.Attributes.Tests

open Lean LeanNative.Countdown.Source

@[noinline] def leaf (a : UInt64) := a + 1
def wrap (a : UInt64) := leaf a
def root (_ : Nat) (a : UInt64) := wrap a

private def expect (env : Environment) (s : Snapshot) (reason : Reason) : Elab.Command.CommandElabM Unit := do
  match check env s with
  | .error actual => unless actual == reason do throwError "unexpected refusal {repr actual}"
  | .ok _ => throwError "expected refusal {repr reason}"

run_cmd do
  let env ← getEnv
  let s := observe env ``root
  let .ok names := check env s | throwError "valid noinline dependency rejected"
  unless names == #[``wrap, ``leaf] do throwError "wrong unfolding list {names}"
  expect env { s with deps := #[] } .stale
  expect env { s with binderIndex := 1 } .stale
  expect env (observe env `missingCountdown) (.unsupported .missing)
  expect env { s with decl := `missingCountdown } (.unsupported .missing)
  expect env (observe env ``root { deps := 0 }) (.unsupported .budgetDeps)
  expect env (observe env ``leaf) (.unsupported .typeMismatch)

def replacement (a : UInt64) := a + 1
@[csimp] theorem leaf_eq : leaf = replacement := rfl

run_cmd do
  let env ← getEnv
  expect env (observe env ``root) (.csimp ``leaf)

def alternate (_ : Nat) (a : UInt64) := a
@[implemented_by alternate] def redirected (_ : Nat) (a : UInt64) := a

run_cmd do
  let env ← getEnv
  expect env (observe env ``redirected) (.implementedBy ``redirected)

end LeanNative.Countdown.Attributes.Tests
