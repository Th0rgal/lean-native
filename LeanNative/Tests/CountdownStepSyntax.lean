import LeanNative.Driver.CountdownStepSyntax

namespace LeanNative.Countdown.StepSyntax.Tests
open Lean

def scale (x k : UInt64) := ((x * 8 + 0) ^^^ k) ^^^ k

@[noinline] def advance (x k : UInt64) := scale x k * 4 + (x - x)

def alpha : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n+1, acc =>
    let next := advance (acc + n.toUInt64) 17
    alpha n (acc ^^^ next)

def shared : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n+1, acc => shared n ((scale acc 1 + scale acc 2) <<< 3)

def badBase : Nat → UInt64 → UInt64
  | 0, acc => acc + 0
  | n+1, acc => badBase n (acc + n.toUInt64)

def badIndex : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n+1, acc => badIndex n (acc + (n+1).toUInt64)

def dead (x : UInt64) : UInt64 :=
  let _ignored := x / x
  x

def viaDead : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n+1, acc => viaDead n (dead acc + n.toUInt64)

def indirect (x : UInt64) := UInt64.div x 2

def viaImport : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n+1, acc => viaImport n (indirect acc + n.toUInt64)

def after : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n+1, acc => after n (acc + n.toUInt64) + 1

section
local instance : HAdd UInt64 UInt64 UInt64 := ⟨UInt64.sub⟩
def custom : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n+1, acc => custom n (acc + n.toUInt64)
end

run_cmd do
  let env ← getEnv
  for root in [``alpha, ``shared] do
    let some hs := recognize env (Source.observe env root) | throwError "refused {root}"
    unless hs.lookup ``scale == some 2 do throwError "missed shared helper"
  for root in [``badBase, ``badIndex, ``viaDead, ``viaImport, ``after, ``custom] do
    let s := Source.observe env root
    unless (Attributes.check env s).isOk do throwError "invalid test snapshot {root}"
    if (recognize env s).isSome then throwError "accepted {root}"

end LeanNative.Countdown.StepSyntax.Tests
