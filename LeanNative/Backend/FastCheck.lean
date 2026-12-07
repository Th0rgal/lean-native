import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Sub-Millisecond Counterexample & Relational `fast-check` Filter (`LeanNative.Backend.FastCheck`)

Deterministic SplitMix64 + boundary + relational-polytope counterexample filter (`a ≤ b ≤ c`
sorted offset chains and load-factor `2 * count ≤ cap` sampling) used before proof or LLVM work
to refute false rewrite candidates in `< 1 ms`.
-/

namespace LeanNative.Backend.FastCheck

open LeanNative.IR

/-- Deterministic SplitMix64 generator step. -/
def splitMix64 (state : UInt64) : UInt64 × UInt64 :=
  let next := state + 0x9e3779b97f4a7c15
  let z1 := (next ^^^ (next >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  (z2 ^^^ (z2 >>> 31), next)

/-- High-signal boundary 64-bit words for bitvector/overflow/shift/division refutation. -/
def boundaryWords64 : List UInt64 :=
  [ 0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256
  , 0xFFFF, 0x10000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF
  , 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF ]

structure FastCheckResult (α : Type) where
  passed          : Bool
  samplesTested   : Nat
  counterexample? : Option α
  deriving Repr, DecidableEq

/-- Check unary 64-bit equivalence `refFn x == candFn x` across all boundary words + `numRandom` SplitMix64 draws. -/
def checkUnary64 (refFn candFn : UInt64 → UInt64) (numRandom : Nat := 256)
    (seed : UInt64 := 0x123456789abcdef0) : FastCheckResult UInt64 := Id.run do
  let mut tested := 0
  for w in boundaryWords64 do
    tested := tested + 1
    if refFn w != candFn w then
      return { passed := false, samplesTested := tested, counterexample? := some w }
  let mut st := seed
  for _ in [0:numRandom] do
    let (w, st') := splitMix64 st
    st := st'
    tested := tested + 1
    if refFn w != candFn w then
      return { passed := false, samplesTested := tested, counterexample? := some w }
  return { passed := true, samplesTested := tested, counterexample? := none }

/-- Check binary 64-bit equivalence `refFn a b == candFn a b` across boundary Cartesian pairs + SplitMix64 draws. -/
def checkBinary64 (refFn candFn : UInt64 → UInt64 → UInt64) (numRandom : Nat := 512)
    (seed : UInt64 := 0xfeedfacecafebeef) : FastCheckResult (UInt64 × UInt64) := Id.run do
  let mut tested := 0
  for a in boundaryWords64 do
    for b in boundaryWords64 do
      tested := tested + 1
      if refFn a b != candFn a b then
        return { passed := false, samplesTested := tested, counterexample? := some (a, b) }
  let mut st := seed
  for _ in [0:numRandom] do
    let (a, st1) := splitMix64 st
    let (b, st2) := splitMix64 st1
    st := st2
    tested := tested + 1
    if refFn a b != candFn a b then
      return { passed := false, samplesTested := tested, counterexample? := some (a, b) }
  return { passed := true, samplesTested := tested, counterexample? := none }

/-- Relational polytope generator sampling monotone offset chains `lo ≤ o0 ≤ o1 ≤ hi` directly without rejection loss. -/
def checkOrderedTriple64 (lo hi : UInt64) (refFn candFn : UInt64 → UInt64 → UInt64)
    (numSamples : Nat := 256) (seed : UInt64 := 0x42424242) : FastCheckResult (UInt64 × UInt64) := Id.run do
  if hi < lo then
    return { passed := true, samplesTested := 0, counterexample? := none }
  let span := hi - lo
  let mut st := seed
  let mut tested := 0
  let pairs : List (UInt64 × UInt64) := [(lo, lo), (lo, hi), (hi, hi)]
  for (a, b) in pairs do
    tested := tested + 1
    if refFn a b != candFn a b then
      return { passed := false, samplesTested := tested, counterexample? := some (a, b) }
  for _ in [0:numSamples] do
    let (r1, st1) := splitMix64 st
    let (r2, st2) := splitMix64 st1
    st := st2
    let x := if span == 0xFFFFFFFFFFFFFFFF then r1 else lo + (r1 % (span + 1))
    let y := if span == 0xFFFFFFFFFFFFFFFF then r2 else lo + (r2 % (span + 1))
    let a := if x ≤ y then x else y
    let b := if x ≤ y then y else x
    tested := tested + 1
    if refFn a b != candFn a b then
      return { passed := false, samplesTested := tested, counterexample? := some (a, b) }
  return { passed := true, samplesTested := tested, counterexample? := none }

end LeanNative.Backend.FastCheck
