import LeanNative.Proofs.Dataflow.ScheduleSoundness

open LeanNative.Dataflow

private def checkMap (p : DataflowPlan) (s expected : Schedule) : IO Unit := do
  unless s == expected do throw (IO.userError s!"unexpected schedule {repr s}")
  IO.println s!"rangeMap 4194304 index {repr s}"
  (← IO.getStdout).flush
  let .vector actual := execute p {} s | throw (IO.userError "expected vector")
  let .vector reference := evalPlan p | throw (IO.userError "expected reference vector")
  unless actual.length == 4194304 && actual == reference do
    throw (IO.userError "rangeMap mismatch")
  IO.println "all 4194304 elements equal evalPlan"

-- Follow canonicalFold on actual indices until each worker owns a subtree.
private def treeJobs : Nat → Nat → List Nat → List (List Nat)
  | 0, _, xs => [xs]
  | d+1, w, xs =>
    if w == 1 || xs.length ≤ 1 then [xs] else
    let k := canonicalSplit xs.length
    treeJobs d (w / 2) (xs.take k) ++ treeJobs d (w - w / 2) (xs.drop k)

private def units (jobs : List (List Nat)) := (jobs.map List.length).sum

private def checkJobs : IO Unit := do
  let hw : HardwareProfile := {cpuCores := 4, spawnOverheadNs := 0}
  let tree := fun n => DataflowPlan.rangeReduce n 17 .u64Add
  for (n, expected) in [(115536, Schedule.seq), (115537, .treeReduce 2)] do
    let input := List.range n
    let sizes := (treeJobs 64 2 input).map List.length
    let chosen := synthesize (tree (UInt64.ofNat n)) {cpuCores := 2}
    unless sizes == [65536, n - 65536] && sizes.max? == some (treeLargest 64 2 n) &&
        sizes.min? == some (treeQuantum 64 2 n) && chosen == expected do
      throw (IO.userError "canonical job cost mismatch")
    IO.println s!"n={n} jobs={sizes} schedule={repr chosen}"
  let xs := List.range 300000
  let jobs := treeJobs 64 4 xs
  let root := treeJobs 64 2 xs
  unless jobs.flatten == xs && jobs.map List.length == [131072,131072,32768,5088] &&
      root.all (fun job => job.length ≥ crossElements hw) &&
      treeQuantum 64 4 xs.length == 5088 && treeLargest 64 4 xs.length == 131072 && !forkTree hw xs.length 4 &&
      synthesize (tree 300000) hw == .seq do
    throw (IO.userError "missed short descendant")
  IO.println s!"root-only mutant accepts {root.map List.length}, rejected {jobs.map List.length}"
  let p := tree 262144
  let s := synthesize p hw
  let .treeReduce w := s | throw (IO.userError "expected tree")
  let good := treeJobs 64 w (List.range 262144)
  let .scalar actual := execute p {} s | throw (IO.userError "expected scalar")
  let .scalar reference := evalPlan p | throw (IO.userError "expected scalar reference")
  unless w == 4 && actual == reference && good.flatten == List.range 262144 &&
      units good == 262144 && units good.tail != 262144 do
    throw (IO.userError "tree work or digest mismatch")
  IO.println s!"tree jobs={good.map List.length} work={units good} dropped={units good.tail} digest={actual}"

  let pair := DataflowPlan.taskPair (tree 131072) (.fusedMapReduce 60001 7 .square .u64Add)
  let tasks := synthesize pair hw
  let .parTasks (.treeReduce a) (.parChunked b) := tasks
    | throw (IO.userError "expected parallel tree and chunks")
  let left := treeJobs 64 a (List.range 131072)
  let right := (chunkBounds 60001 b).map rangeChunk
  let total := units left + units right
  let duplicate := units left + units left
  let .pair (.scalar x) (.scalar y) := execute pair {} tasks
    | throw (IO.userError "expected scalar pair")
  let .pair (.scalar u) (.scalar v) := evalPlan pair
    | throw (IO.userError "expected pair reference")
  unless a == 2 && b == 2 && x == u && y == v && left.flatten == List.range 131072 &&
      right.flatten == List.range 60001 && total == 191073 && duplicate != total && x != v do
    throw (IO.userError "task work or digest mismatch")
  IO.println s!"parTasks jobs={left.map List.length},{right.map List.length} work={total} duplicateLeft={duplicate} digest={x},{y}"

def main : IO Unit := do
  let p := DataflowPlan.rangeMap 4194304 .index
  checkMap p (synthesize p {cpuCores := 4, simdLanes := 2}) (.simd 2)
  checkMap p (synthesize p {cpuCores := 4, gpuCores := 8}) (.gpuGrid 64)
  checkMap p (checked p {} (.gpuGrid 1)) (.gpuGrid 1)
  checkJobs
