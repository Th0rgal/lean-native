import LeanNative.Dataflow.Lower
import LeanNative.Certs.F2Simd

namespace LeanNative.Dataflow

open LeanNative.Backend.SimdChoose LeanNative.Backend.SimdLower
open LeanNative.Certs.F2Simd
open LeanNative.IR.LNIR0

/-- Price a full block of the widest supported i64 shape. The query depends
only on the profile. A proposed width cannot set its own threshold. -/
def chosenWidth (h : HardwareProfile) : Nat :=
  let cap := min h.simdLanes 4
  chooseLanes cap (expectedPayoff cap cap) 1 cap

def lanesAgree (h : HardwareProfile) (requested : Nat) : Bool :=
  let cap := min h.simdLanes 4
  requested == chosenWidth h && expectedPayoff cap requested == expectedPayoff cap cap &&
    requested == 4 && requested ≤ h.simdLanes

def chooseScheduleLanes (h : HardwareProfile) (requested : Nat) : Option Nat :=
  if lanesAgree h requested then some requested else none

def identityRoute := packLanes 2 4 id

/-- Exhaust the two-bit selector domain. Multiplication itself is verified
separately by the LLVM instruction semantics for arbitrary 64-bit inputs. -/
def f2LaneCert (route : Nat) : Bool := checkUniformSimdLanes 2 (getLane 2 route) id

def specialize (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat) : Lowered :=
  let fallback := Lowered.sequential (reify df (some p))
  if checkScheduleLegal p facts s && s == .seq && lanesAgree h requested && f2LaneCert route then
    match p with
    | .fusedMapReduce n z .square .u64Add =>
      .simd (squareBody 0 n z) ⟨n, z, requested, route, lanewiseInstrs .mul .i64 requested⟩
    | _ => fallback
  else fallback

def lowerSimd (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (requested : Nat) : Lowered :=
  specialize df p facts h .seq requested identityRoute

def VectorLoop.block (v : VectorLoop) (xs : List UInt64) : Option (List UInt64) := do
  let args := (List.range v.lanes).map fun i => (xs[getLane 2 v.route i]?.getD 0).toBitVec
  let st ← runSeq (binInitial .i64 args args) v.instrs
  return (← readVec .i64 st).map UInt64.ofBitVec

def VectorLoop.run (v : VectorLoop) : List UInt64 → UInt64 → Option UInt64
  | a :: b :: c :: d :: rest, z => do
    let ys ← v.block [a,b,c,d]
    v.run rest (ys.foldl (· + ·) z)
  | tail, z => some (tail.foldl (fun acc i => acc + i*i) z)

def VectorLoop.eval (v : VectorLoop) : Option UInt64 :=
  v.run ((List.range v.n.toNat).map UInt64.ofNat) v.init

end LeanNative.Dataflow
