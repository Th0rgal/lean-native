import LeanNative.Proofs.Dataflow.ScheduleSoundness

open LeanNative.Dataflow

@[noinline] private def runSample (p : DataflowPlan) (s : Option Schedule) : IO (Nat × UInt64) := do
  let start ← IO.monoNanosNow
  let result := match s with
    | none => evalPlan p
    | some sched => execute p {} (checked p {} sched)
  let .scalar digest := result | throw (IO.userError "expected scalar")
  return ((← IO.monoNanosNow) - start, digest)

def main (args : List String) : IO Unit := do
  let n : UInt64 := 4194304
  let p := DataflowPlan.fusedMapReduce n 0 .square .u64Add
  for arg in args do
    let some w := arg.toNat? | throw (IO.userError "expected worker count")
    let sched := synthesize p {cpuCores := w}
    unless sched == (if w == 1 then .seq else .parChunked w) do
      throw (IO.userError "unexpected proposal")
    let scheduledUnits := match sched with
      | .parChunked k => (chunkBounds n.toNat k).foldl (fun total b => total + (b.2 - b.1)) 0
      | _ => n.toNat
    unless scheduledUnits == n.toNat do throw (IO.userError "work mismatch")
    for i in [:12] do
      for label in ["aa1", "aa2", "abRef", "abOpt"] do
        let (ns, digest) ← runSample p (if label == "abOpt" then some sched else none)
        let units := if label == "abOpt" then scheduledUnits else n.toNat
        IO.println s!"{w},{i},{label},{ns},{units},{digest}"
        unless digest == 6148905895144194048 do throw (IO.userError "digest mismatch")
      (← IO.getStdout).flush
