import Lean
import LeanNative.Driver.Optimize
import LeanNative.Proofs.Dataflow.LowerProofs

namespace LeanNative.Tests.DataflowLower

open LeanNative.Dataflow LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.SimdLower LeanNative.Driver.Optimize

def plan (n z : UInt64) := DataflowPlan.fusedMapReduce n z .square .u64Add
def wide : HardwareProfile := { cpuCores := 4, simdLanes := 4 }
def scalarOnly : HardwareProfile := { wide with simdLanes := 1 }
def original := litWord 42 17 (.ret 42)

def rejected (out : Lowered) := loweredSeq? out == some original

/-- Executable fragment using the same lexical joins, environment, guard and
primitive semantics as OmniEval. Count multiplies to catch an extra i=0 step. -/
def runCode : Nat → Code → VarEnv → JPEnv → Nat → Option (UInt64 × Nat)
  | 0, _, _, _, _ => none
  | fuel+1, c, env, jps, work => do
    match c with
    | .ret id =>
      let .word .i64 bits ← env.lookup? id | none
      return (UInt64.ofBitVec bits, work)
    | .letLit dst _ lit k => runCode fuel k (env.bind dst (evalLit lit)) jps work
    | .letOp dst _ op args k =>
      let v ← evalPrimOp op (← args.mapM env.lookup?) {}
      runCode fuel k (env.bind dst v) jps (if op == .mul .i64 then work+1 else work)
    | .guard g a b => runCode fuel (if ← evalGuard g env {} then a else b) env jps work
    | .jp id ps body k =>
      runCode fuel k env (.mk id ps env jps body :: jps.filter (·.id != id)) work
    | .jmp id args =>
      let some (.mk _ ps cap outer body) := jps.find? (·.id == id) | none
      let fresh ← bindParamList ps (← args.mapM env.lookup?) cap
      runCode fuel body fresh (.mk id ps cap outer body :: outer.filter (·.id != id)) work
    | _ => none

def runWorkers (ds : List ChunkDesc) (z : UInt64) : Option (UInt64 × Nat) :=
  ds.foldlM (fun (acc,w) d => do
    let (x,k) ← runCode 10000 d.body [] [] 0
    return (acc+x,w+k)) (z,0)

def agrees (n z : UInt64) : Bool := Id.run do
  let p := plan n z
  let .scalar expected := evalPlan p | return false
  let .sequential c := lowerChecked original p {} wide .seq | return false
  let chunks := lowerChecked original p {} wide (.parChunked 4)
  if n < 4 then
    -- Four nonempty chunks cannot cover fewer than four elements.
    if !rejected chunks then return false
  else
    let .multicore base seed ds := chunks | return false
    if c != base || ds.length != 4 || runWorkers ds seed != some (expected,n.toNat) then
      return false
  let out := lowerSimd original p {} wide 4
  let v ← match out with
    | .simd scalar v =>
      if n < 8 || c != scalar then return false
      pure v
    | _ =>
      if n ≥ 8 || !rejected out then return false
      -- Continue checking the interpreter independently on short inputs.
      pure (VectorLoop.mk n z 4 identityRoute (lanewiseInstrs .mul .i64 4))
  return c != original &&
    runCode 10000 c [] [] 0 == some (expected,n.toNat) &&
    v.n == n && v.lanes == 4 && v.eval == some expected

#guard [0,1,2,3,4,5,6,7,8,9,17,65].all fun n => [0,17,0xffffffffffffffff].all (agrees n)
#guard emitsVector (lowerSimd original (plan 9 5) {} wide 4)
-- A width-only mutant proposes four as soon as one block fits.
def widthOnly (n : Nat) : Nat := if 4 ≤ n then 4 else 0

#guard [0,1,2,3].all fun n => rejected (lowerSimd original (plan n 5) {} wide 4)
#guard [4,5,6,7].all fun n =>
  checkScheduleLegal (plan n 5) {} .seq && f2LaneCert identityRoute &&
  widthOnly n.toNat == 4 && chosenWidth wide n.toNat == 0 &&
  chooseScheduleLanes wide (widthOnly n.toNat) n.toNat == none &&
  rejected (lowerSimd original (plan n 5) {} wide (widthOnly n.toNat))
#guard chooseScheduleLanes wide 4 8 == some 4
#guard emitsVector (lowerSimd original (plan 8 5) {} wide 4)
#guard chosenWidth wide == 4
#guard !lanesAgree wide 3 && !lanesAgree wide 5
#guard rejected (lowerSimd original (plan 9 5) {} wide 3)
#guard rejected (lowerSimd original (plan 9 5) {} wide 5)
#guard rejected (lowerSimd original (plan 9 5) {} scalarOnly 4)
#guard rejected (lowerSimd original (plan 9 5) {} {wide with simdLanes := 0} 4)
#guard rejected (specialize original (plan 9 5) {} wide .seq 4 (identityRoute ^^^ 1))
#guard rejected (specialize original (plan 9 5) {} wide (.simd 4) 4 identityRoute)
#guard rejected (specialize original (plan 9 5) {} wide (.parChunked 0) 4 identityRoute)
#guard rejected (lowerChecked original (plan 9 5) {} wide (.simd 4))
#guard rejected (lowerChecked original (plan 9 5) {} wide (.parChunked 0))
#guard rejected (lowerChecked original (plan 9 5) {} wide (.parChunked 5))
#guard rejected (lowerChecked original (plan 9 5) {lookup := fun _ => none} wide (.parChunked 2))
#guard rejected (lowerChecked original (.fusedMapReduce 9 5 .square .u64Sub) {} wide (.parChunked 2))
#guard rejected (lowerChecked original (.fusedMapReduce 9 5 (.squarePlus 1) .u64Add) {} wide .seq)
#guard rejected (lowerSimd original (.fusedMapReduce 9 5 .index .u64Add) {} wide 4)
#guard rejected (lowerChecked original (.rangeMap 9 .square) {} wide .seq)
#guard lower (.fusedMapReduce 9 5 (.squarePlus 1) .u64Sub) wide ==
  some "{9ULL,5ULL,1ULL,1,1,{{0ULL,9ULL}}}"
#guard chunkDescs (plan 7 0) {} (.parChunked 3) == [⟨0,3⟩,⟨3,5⟩,⟨5,7⟩]
#guard runWorkers [⟨0,3⟩,⟨4,7⟩] 5 != some (96,7)
#guard runCode 100 (squareBody 0 1 5) [] [] 0 != some (5,0)
#guard runCode 100 (.jp 0 loopParams (.ret 7) (litWord 7 1 (.jmp 0 [7,7]))) [] [] 0 == none
#guard (VectorLoop.eval ⟨7,5,4,identityRoute,lanewiseInstrs .add .i64 4⟩) != some 96
#guard (VectorLoop.eval ⟨7,5,4,identityRoute,[]⟩) == none
#guard !(benchmarkGate ⟨11,11,11,0,true,true,0,0⟩).passed

def ctorGate (count : Nat) := count == 13
#guard !ctorGate 14

open Lean Elab Command in
run_cmd do
  let some (.inductInfo ind) := (← getEnv).find? ``LeanNative.IR.LNIR0.Code
    | throwError "missing LNIR0.Code"
  unless ctorGate ind.ctors.length do
    throwError s!"expected 13 constructors, found {ind.ctors.length}"

  let some (.defnInfo src) := (← getEnv).find? ``sumOfSquares
    | throwError "missing WL-PAR-SUMSQ definition"
  for n in [1024,65536,4194304,100000000] do
    let some (.fusedMapReduce bound seed .square .u64Add) := LeanNative.Dataflow.extract src.value n
      | throwError "unexpected extraction"
    unless bound == n && seed == 0 do throwError "wrong workload parameters"
    let p := plan bound seed
    unless emitsVector (lowerSimd original p {} wide 4) do throwError "missing vector block"
    unless rejected (lowerSimd original p {} scalarOnly 4) do throwError "scalar profile"

end LeanNative.Tests.DataflowLower
