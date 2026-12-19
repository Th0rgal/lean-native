import LeanNative.Driver.CountdownAttributes
import LeanNative.Proofs.Countdown.SourceProof

namespace LeanNative.Countdown.SourceProof.Tests

open Lean Elab Command

-- The same valid declaration must replay twice without registering its name.
run_cmd liftTermElabM do
  let valid : TheoremVal := {
    name := `countdownKernelProbe, levelParams := [],
    type := mkConst ``True, value := mkConst ``True.intro }
  checkTheorem valid
  checkTheorem valid
  if (← getEnv).contains valid.name then throwError "kernel probe registered a theorem"
  try
    checkTheorem { valid with type := mkConst ``False }
  catch ex =>
    if (← ex.toMessageData.toString).startsWith "source proof: kernel rejected" then return
    throw ex
  throwError "ill-typed theorem accepted"

def scale (x k : UInt64) := (((x * 8 + 0) ^^^ k) ^^^ k)

@[noinline] def transform (x k : UInt64) := scale x k * 4 + (x - x)

def countdown : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => countdown n (a ^^^ transform (a + n.toUInt64) 17)

def badBase : Nat → UInt64 → UInt64
  | 0, a => a + 1
  | n + 1, a => badBase n (a ^^^ transform (a + n.toUInt64) 17)

def badIndex : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => badIndex n (a ^^^ transform (a + (n + 1).toUInt64) 17)

def candidate : WordExpr := .xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 2))

run_cmd liftTermElabM do
  let env ← getEnv
  let snapshot := Source.observe env ``countdown
  let .ok names := Attributes.check env snapshot | throwError "source observation rejected"
  addSourceProof `LeanNative.Countdown.SourceProof.Tests.verified
    snapshot.decl candidate names

example : ∀ n a, countdown n a = srcFold (Bridge.wordStep candidate) n a := verified

#print axioms verified

private def expectRefusal (reason : String) (f : Name) (e : WordExpr)
    (deps : Array Name) : MetaM Unit := do
  try
    discard <| buildSourceProof f e deps
  catch ex =>
    let msg ← ex.toMessageData.toString
    if msg.startsWith ("source proof: " ++ reason) then return
    throw ex
  throwError "unexpected proof for {f}"

run_cmd liftTermElabM do
  let deps := #[``transform, ``scale]
  let step := "step equality not proved"
  expectRefusal "base case not closed" ``badBase candidate deps
  expectRefusal step ``badIndex candidate deps
  expectRefusal step ``countdown candidate #[``transform]
  expectRefusal step ``countdown (.xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 3))) deps

#guard countdown 1 1 == 33
#guard badBase 0 0 != countdown 0 0
#guard badIndex 1 0 != countdown 1 0

end LeanNative.Countdown.SourceProof.Tests
