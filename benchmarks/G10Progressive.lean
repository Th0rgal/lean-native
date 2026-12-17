import LeanNative.Dataflow.Progressive
import LeanNative.Dataflow.Schedule

open LeanNative.Dataflow

def main : IO Unit := do
  let x := evalUserMapReduce affineUserMonoid 256 ⟨1,0⟩ affineInput
  for w in [1:17] do
    let s := synthesize (.fusedMapReduce 256 0 .square .u64Add)
      {cpuCores := w, spawnOverheadNs := 0}
    unless s == .seq do throw (IO.userError "unexpected small schedule")
  IO.println s!"seq {x.a} {x.b}"
