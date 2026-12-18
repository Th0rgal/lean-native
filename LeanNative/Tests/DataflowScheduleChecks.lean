import LeanNative.Proofs.Dataflow.ScheduleProofs
import LeanNative.Dataflow.Lower

namespace LeanNative.Tests.DataflowSchedule
open LeanNative.Dataflow

private def hw : HardwareProfile := {cpuCores := 2, spawnOverheadNs := 0}
private def red (n : UInt64) := DataflowPlan.fusedMapReduce n 17 .square .u64Add
#guard forkPolicy hw 1 0 60000 == .Inline
#guard forkPolicy hw 2 0 60000 == .Guarded
#guard forkPolicy hw 2 30000 60000 == .Always
#guard crossElements {hw with elemCostNs := 7} == 4286
#guard crossElements {hw with spawnOverheadNs := 52000} == 52000
#guard synthesize (red 59999) hw == .seq
#guard synthesize (red 60000) hw == .parChunked 2
#guard synthesize (red 60000) {hw with elemCostNs := 0} == .seq
#guard synthesize (red 60000) {hw with cpuCores := 3} == .seq
#guard checked (red 2) {} (.parChunked 3) == .seq
#guard synthesize (.prefixScan 60000 11 .u64Add) hw == .parChunked 2
#guard synthesize (.taskPair (red 60000) (red 60000)) hw == .parTasks .seq .seq
#guard synthesize (.taskPair (red 2) (red 60000)) hw == .seq
#guard synthesize (.rangeReduce 60000 5 .u64Mul) hw == .treeReduce 2
#guard synthesize (.rangeReduce 60000 5 .u64Mul) {hw with cpuCores := 1} == .treeReduce 1
#guard synthesize (.fusedMapReduce 60000 5 .index .u64Add) hw == .treeReduce 2
#guard synthesize (.rangeMap 512 .index) {hw with gpuCores := 64} == .gpuGrid 64
#guard synthesize (.rangeMap 513 .square) {hw with gpuCores := 64, simdLanes := 8} == .simd 8
#guard checked (.rangeMap 513 .square) {} (.gpuGrid 64) == .seq
#guard checked (.rangeMap 8 .square) {} (.simd 9) == .seq
#guard (lower (red 60000) hw).isSome
#guard [2,3,4,5,7,8,9,16,17].map canonicalSplit == [1,2,2,4,4,4,8,8,16]
#guard canonicalFold (fun a b => "(" ++ a ++ b ++ ")") "" 64 1 ["a","b","c"] ==
  canonicalFold (fun a b => "(" ++ a ++ b ++ ")") "" 64 8 ["a","b","c"]

private def sub := DataflowPlan.fusedMapReduce 60000 0 .square .u64Sub
private def floatAdd := ReduceOp.custom ⟨fun a b => (Float.ofBits a + Float.ofBits b).toBits⟩
#guard !checkScheduleLegal sub {} (.treeReduce 2)
#guard !checkScheduleLegal (.fusedMapReduce 60000 0 .index floatAdd) {} (.parChunked 2)
#guard synthesize (.prefixScan 60000 0 floatAdd) hw == .seq
#guard checked (.seqLoopFallback 60000 0 (fun acc i => acc + (i + acc))) {}
  (.parChunked 2) == .seq
private def original := "  ret %0\n"
#guard scheduleText sub hw original (fun _ => some "changed") == original
#guard scheduleText (red 10) hw original (fun _ => some "changed") == original
#guard scheduleText (red 60000) hw original (fun _ => none) == original
#guard scheduleText (red 60000) hw original (fun _ => some "changed") == "changed"

private def slots : SplitWitness := {workers := 2, bounds := [(0,4),(4,7)]}
private def laws : Option (SplitLaws AffineU64.comp) := some {assoc := affineMonoidLaw.assoc}
#guard checkSplit laws 7 [(2,1)] slots
#guard !checkSplit laws 7 [(4,3)] slots
#guard !checkSplit laws 7 [] {slots with order := .unordered}
#guard !checkSplit laws 7 [] {slots with order := .strided}
#guard !checkSplit laws 7 [] {slots with bounds := [(0,3),(4,7)]}
#guard !checkSplit laws 7 [] {slots with bounds := [(0,5),(4,7)]}
#guard !checkSplit (op := fun a b : Float => a + b) none 7 [] slots
#guard decide (checkedSplit AffineU64.comp laws 7 [] slots affineInput ⟨3,4⟩ =
  evalUserMapReduce affineUserMonoid 7 ⟨3,4⟩ affineInput)
#guard checkSplit (op := ReduceOp.u64Add.eval)
  (some ⟨addLaw.assoc, some ⟨UInt64.add_comm⟩⟩) 7 [] {slots with order := .unordered}

private def large : SplitWitness := {workers := 2, bounds := [(0,30000),(30000,60000)]}
private def validate := checkedChunks 60000 17 .square .u64Add {} hw
#guard validate [] large == .parChunked 2
#guard validate [(30000,29999)] large == .seq
#guard validate [] {large with bounds := [(0,29999),(30000,60000)]} == .seq
#guard validate [] {large with bounds := [(0,30001),(30000,60000)]} == .seq
#guard validate [] {workers := 3, bounds := chunkBounds 60000 3} == .seq
#guard checkedChunks 60000 17 .square floatAdd {} hw [] large == .seq

end LeanNative.Tests.DataflowSchedule
