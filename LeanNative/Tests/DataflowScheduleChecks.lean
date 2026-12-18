import LeanNative.Dataflow.Gpu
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
-- Two passes alone consume the serial budget on two workers.
#guard synthesize (.prefixScan 60000 11 .u64Add) hw == .seq
private def scan3 (n : UInt64) (overhead : Nat) (cost := 1) :=
  synthesize (.prefixScan n 11 .u64Add)
    {cpuCores := 3, spawnOverheadNs := overhead, elemCostNs := cost}
#guard scan3 89999 0 == .seq
#guard scan3 90000 0 == .parChunked 3
-- Two phases of 30004 elements and two spawns each, plus three carries.
-- For 90010..90012 the critical path is 90011 ns.
#guard scan3 90010 7500 == .seq
#guard scan3 90011 7500 == .seq
#guard scan3 90012 7500 == .parChunked 3
#guard scan3 90011 15000 2 == .seq
#guard scan3 90012 15000 2 == .parChunked 3
#guard synthesize (.taskPair (red 60000) (red 60000)) hw == .parTasks .seq .seq
#guard synthesize (.taskPair (red 2) (red 60000)) hw == .seq
-- Flat chunks have 30000 elements each, but the canonical right job has 27232.
#guard synthesize (.rangeReduce 60000 5 .u64Mul) hw == .seq
#guard synthesize (.rangeReduce 60000 5 .u64Mul) {hw with cpuCores := 1} == .treeReduce 1
#guard synthesize (.fusedMapReduce 60000 5 .index .u64Add) hw == .seq

private def tree (n : UInt64) := DataflowPlan.rangeReduce n 5 .u64Mul
-- Both jobs meet the floor. The larger one plus one spawn ties at 115536.
private def default2 : HardwareProfile := {cpuCores := 2}
#guard treeQuantum 64 2 115536 == 50000 && treeLargest 64 2 115536 == 65536
#guard synthesize (tree 115536) default2 == .seq
#guard synthesize (tree 115537) default2 == .treeReduce 2
#guard synthesize (.fusedMapReduce 115536 5 .index .u64Add) default2 == .seq
#guard scheduleText (tree 115536) default2 "original" (fun _ => some "changed") == "original"

-- With three workers the left subtree stays inline and two spawns are charged.
private def three : HardwareProfile := {cpuCores := 3, spawnOverheadNs := 32768}
#guard treeLargest 64 3 196608 == 131072 && treeQuantum 64 3 196608 == 32768
#guard synthesize (tree 196608) three == .seq
#guard synthesize (tree 229376) three == .treeReduce 3
#guard treeLargest 64 4 262144 == 65536

-- The first chunk costs 50002 ns, even though half the total is 50001 ns.
private def doubleCost := {default2 with elemCostNs := 2}
#guard chunkBounds 50001 2 == [(0,25001),(25001,50001)]
#guard synthesize (red 50001) doubleCost == .seq
#guard synthesize (red 50002) doubleCost == .parChunked 2
#guard synthesize (.prefixScan 50001 0 .u64Add) doubleCost == .seq
#guard synthesize (red 50001) {doubleCost with spawnOverheadNs := 49999} == .parChunked 2

-- One job still computes the entire arithmetic tree, including singleton seeds.
private def bracket (a b : String) := "(" ++ a ++ b ++ ")"
#guard canonicalFold bracket "" 64 1 ["a","b","c"] == "(((a)(b))(c))"
#guard canonicalInline bracket "" 64 ["a","b","c"] == "(((a)(b))(c))"

#guard canonicalSplit 65537 == 65536 && treeQuantum 64 2 65537 == 1
#guard forkChunks hw 65537 2 && !forkTree hw 65537 2
#guard synthesize (tree 65537) hw == .seq
#guard synthesize (.fusedMapReduce 65537 5 .index .u64Add) hw == .seq
#guard synthesize (tree 62767) hw == .seq
#guard synthesize (tree 62768) hw == .treeReduce 2
#guard synthesize (.fusedMapReduce 65536 5 .index .u64Add) hw == .treeReduce 2
#guard synthesize (tree 65536) {hw with spawnOverheadNs := 32769} == .seq
#guard synthesize (tree 60000) {hw with elemCostNs := 2} == .treeReduce 2

-- Both root jobs clear the floor. The 32769-element right job splits again.
#guard treeQuantum 64 2 163841 == 32769
#guard treeQuantum 64 4 163841 == 1
#guard synthesize (tree 163841) {hw with cpuCores := 4} == .seq
#guard synthesize (tree 163841) {hw with cpuCores := 3} == .seq
#guard synthesize (tree 193840) {hw with cpuCores := 4} == .treeReduce 4
#guard synthesize (tree 131072) {hw with cpuCores := 3} == .treeReduce 3
#guard synthesize (tree 262144) {hw with cpuCores := 8} == .treeReduce 8
#guard treeQuantum 64 8 327681 == 0
-- 512 elements on three cores require 171 waves, even at 4 ns per element.
private def gpuBoundary (cost overhead : Nat) (win : Bool) : Bool :=
  let h := {hw with gpuCores := 3, elemCostNs := cost, spawnOverheadNs := overhead}
  let p := DataflowPlan.rangeMap 512 .index
  gpuProfitable h 512 == win &&
    synthesize p h == (if win then .gpuGrid 64 else .seq) &&
    [GpuTarget.cuda, .spirv, .amdgpu, .metal].all fun t =>
      (synthesizeGpu p h t).gpu.isSome == win &&
      (emitGpu p {} h ⟨.seq, some ⟨t, 512⟩⟩).isSome == win

#guard gpuBoundary 1 341 false
#guard gpuBoundary 1 340 true
#guard gpuBoundary 4 1364 false
#guard gpuBoundary 4 1363 true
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
#guard synthesize (.prefixScan 90000 0 floatAdd) {hw with cpuCores := 3} == .seq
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

-- Distinguish the caller's artifact from the body rebuilt by lowerChecked .seq.
private def caller := litWord 42 17 (.ret 42)
private def changed (_ : Lowered) := some "  ret %42\n"
private def preserved (result : Lowered × String) : Bool :=
  loweredSeq? result.1 == some caller && result.2.toUTF8 == original.toUTF8

private def lowerSplit := lowerCheckedChunks caller original 60000 17 .square .u64Add {}

#guard loweredSeq? (lowerChecked caller (red 60000) {} hw .seq) != some caller
#guard preserved (lowerSplit hw [(30000,29999)] large changed)
#guard preserved (lowerSplit hw [] {large with bounds := [(0,29999),(30000,60000)]} changed)
#guard preserved (lowerSplit hw [] {large with bounds := [(0,30001),(30000,60000)]} changed)
#guard preserved (lowerSplit hw [] {large with order := .unordered} changed)
-- Isolate the core budget from the minimum work per worker.
#guard forkChunks {hw with cpuCores := 3, elemCostNs := 2} 60000 3
#guard preserved (lowerSplit {hw with elemCostNs := 2} []
  {workers := 3, bounds := chunkBounds 60000 3} changed)
#guard preserved (lowerSplit {hw with spawnOverheadNs := 30000} [] large changed)
#guard preserved (lowerCheckedChunks caller original 60000 17 .square .u64Add
  {lookup := fun _ => none} hw [] large changed)
#guard preserved (lowerCheckedChunks caller original 60000 17 .square floatAdd {} hw [] large changed)
#guard preserved (lowerCheckedChunks caller original 60000 17 .square .u64Sub {} hw [] large changed)
-- Legal split, unsupported backend kernel.
#guard checkedChunks 60000 17 (.squarePlus 3) .u64Add {} hw [] large == .parChunked 2
#guard preserved (lowerCheckedChunks caller original 60000 17 (.squarePlus 3) .u64Add {}
  hw [] large changed)
#guard preserved (lowerSplit hw [] large (fun _ => none))

private def emittedSplit (h : HardwareProfile) : Bool := Id.run do
  let (out, text) := lowerSplit h [(30001,30000)] large fun
    | .multicore _ seed ds => some s!"seed={seed} workers={ds.length}\n"
    | _ => none
  let .multicore body seed ds := out | return false
  return body == squareBody 0 60000 17 && seed == 17 &&
    ds == [⟨0,30000⟩, ⟨30000,60000⟩] && text == "seed=17 workers=2\n"

#guard emittedSplit hw
-- Automatic synthesis would refuse three workers. Keep the explicit two.
#guard emittedSplit {hw with cpuCores := 3}

end LeanNative.Tests.DataflowSchedule
