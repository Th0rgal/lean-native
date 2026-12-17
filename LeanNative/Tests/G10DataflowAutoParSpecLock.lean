import Lean
import LeanNative.Dataflow.Extract
import LeanNative.Dataflow.Lower
import LeanNative.Proofs.Dataflow.ScheduleSoundness

namespace LeanNative.Tests.G10
open LeanNative.Dataflow

def shifted (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i => acc + (UInt64.ofNat i * UInt64.ofNat i + 3)) 17

def subtractSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i => acc - UInt64.ofNat i * UInt64.ofNat i) 17

def dependentLoop (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i => acc + (UInt64.ofNat i * UInt64.ofNat i + acc)) 1

open Lean in
run_cmd do
  for name in [``sumOfSquares, ``shifted, ``subtractSquares, ``dependentLoop] do
    let some (.defnInfo d) := (← getEnv).find? name | throwError "missing definition"
    let p := extract d.value 100000000
    if name == ``dependentLoop then
      unless p.isNone do throwError "accepted carried dependency"
    else
      let some plan := p | throwError "missed {name}"
      let expected := if name == ``subtractSquares then Schedule.seq else .parChunked 8
      unless synthesize plan {cpuCores := 8} == expected do throwError "bad schedule for {name}"

private def small (n : UInt64) := DataflowPlan.fusedMapReduce n 17 .square .u64Add
#guard synthesize (small 4096) {cpuCores := 16, spawnOverheadNs := 0} == .seq
#guard checked (small 7) {} (.parChunked 0) == .seq
#guard checked (.fusedMapReduce 7 0 .square .u64Sub) {} (.parChunked 2) == .seq
#guard chunkBounds 2 4 == [(0,1),(1,2),(2,2),(2,2)]
#guard chunkBounds 7 3 == [(0,3),(3,5),(5,7)]
#guard chunked 7 17 .square .u64Add 0 3 == sumOfSquares 7 + 17

private def mutant (bs : List (Nat × Nat)) (seed : UInt64) :=
  (bs.map fun b => (rangeChunk b).foldl (fun a i => a + UInt64.ofNat i * UInt64.ofNat i) seed).foldl (· + ·) 0
#guard mutant (chunkBounds 7 3) 17 != sumOfSquares 7 + 17
#guard mutant [(0,2),(2,4),(4,6)] 0 != sumOfSquares 7
#guard mutant [(0,3),(2,5),(5,7)] 0 != sumOfSquares 7

end LeanNative.Tests.G10
