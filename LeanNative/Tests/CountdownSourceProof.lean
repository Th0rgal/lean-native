import LeanNative.Proofs.Countdown.SourceProof

namespace LeanNative.Countdown.SourceProof.Tests

open Lean Elab Command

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
  addSourceProof `LeanNative.Countdown.SourceProof.Tests.verified
    ``countdown candidate #[``transform, ``scale]

example : ∀ n a, countdown n a = srcFold (Bridge.wordStep candidate) n a := verified

#print axioms verified

private def expectRefusal (f : Name) (e : WordExpr) (deps : Array Name) : MetaM Unit := do
  let accepted ← observing? (buildSourceProof f e deps)
  if accepted.isSome then throwError "unexpected proof for {f}"

run_cmd liftTermElabM do
  let deps := #[``transform, ``scale]
  expectRefusal ``badBase candidate deps
  expectRefusal ``badIndex candidate deps
  expectRefusal ``countdown candidate #[``transform]
  expectRefusal ``countdown (.xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 3))) deps

#guard countdown 1 1 == 33
#guard badBase 0 0 != countdown 0 0
#guard badIndex 1 0 != countdown 1 0

end LeanNative.Countdown.SourceProof.Tests
