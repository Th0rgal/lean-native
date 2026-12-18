import LeanNative.Dataflow.Lower
import LeanNative.Certs.F2Simd

namespace LeanNative.Dataflow

open LeanNative.Backend.SimdChoose LeanNative.Backend.SimdLower
open LeanNative.Certs.F2Simd
open LeanNative.IR.LNIR0

/-- Policy in saved scalar multiplies, independent of the profile and proposal.
Only the square is vectorized. The reduction and incomplete tail stay scalar. -/
def payoffThreshold : Nat := 6

def squareSize : DataflowPlan → Nat
  | .fusedMapReduce n _ .square .u64Add => n.toNat
  | _ => 0

/-- Search full blocks for the first profitable prefix. One past the available
blocks denotes exhaustion, including when there are no complete blocks. -/
def payoffPrefix (n : Nat) : Nat :=
  chooseLanes (n / 4 + 1) payoffThreshold 1 4

/-- The only certified shape is four lanes. Zero declines specialization.
Profile-only calls query the minimum profitable workload (two blocks).
Lowering always supplies the actual plan size. -/
def chosenWidth (h : HardwareProfile) (n : Nat := 8) : Nat :=
  if 4 ≤ h.simdLanes && payoffPrefix n ≤ n / 4 then 4 else 0

def lanesAgree (h : HardwareProfile) (requested : Nat) (n : Nat := 8) : Bool :=
  requested == chosenWidth h n && payoffThreshold ≤ expectedPayoff (n / 4) requested &&
    requested == 4 && requested ≤ h.simdLanes

def chooseScheduleLanes (h : HardwareProfile) (requested : Nat) (n : Nat := 8) : Option Nat :=
  if lanesAgree h requested n then some requested else none

def identityRoute := packLanes 2 4 id

/-- Exhaust the two-bit selector domain. Multiplication itself is verified
separately by the LLVM instruction semantics for arbitrary 64-bit inputs. -/
def f2LaneCert (route : Nat) : Bool := checkUniformSimdLanes 2 (getLane 2 route) id

def specialize (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat) : Lowered :=
  let fallback := Lowered.sequential (reify df (some p))
  if checkScheduleLegal p facts s && s == .seq && lanesAgree h requested (squareSize p) && f2LaneCert route then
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
