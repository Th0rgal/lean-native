import LeanNative.Proofs.Dataflow.ScheduleSoundness
import LeanNative.Proofs.Dataflow.GPUBridgeSoundness
import LeanNative.Proofs.Dataflow.TiledMatmulSoundness

namespace LeanNative.Tests.G10Progressive
open LeanNative.Dataflow

private def red := DataflowPlan.fusedMapReduce 7 17 .square .u64Add
private def scan := DataflowPlan.prefixScan 5 7 .u64Add
private def dag := DataflowPlan.taskPair red (.taskPair scan red)
private def tasks := Schedule.parTasks (.treeReduce 3) (.parTasks (.parChunked 2) .seq)
#guard checked dag {} tasks == tasks
#guard checked dag {lookup := fun _ => none} tasks == .seq
#guard checked dag {} (.parTasks .seq (.parTasks (.parChunked 17) .seq)) == .seq
#guard checked red {} (.treeReduce 0) == .seq
#guard checked red {} (.treeReduce 17) == .seq
#guard checked (.fusedMapReduce 8 0 .index .u64Sub) {} (.treeReduce 2) == .seq
#guard checked (.prefixScan 8 0 .u64Sub) {} (.parChunked 2) == .seq
#guard match execute dag {} tasks with
  | .pair (.scalar x) (.pair (.vector v) (.scalar y)) => x == 108 && y == x && v == [7,7,8,10,13,17]
  | _ => false

private def chunks := mappedChunks 5 2 UInt64.ofNat
private def badCarries := (chunks.map fun xs => (xs.scanl (· + ·) 7).tail).flatten
#guard badCarries != [7,8,10,13,17]
#guard decide (reversedMutant affineUserMonoid 2 ⟨1,0⟩ affineInput 2 ≠
  evalUserMapReduce affineUserMonoid 2 ⟨1,0⟩ affineInput)
#guard decide (treeUserMapReduce affineUserMonoid 7 ⟨3,4⟩ affineInput 3 =
  evalUserMapReduce affineUserMonoid 7 ⟨3,4⟩ affineInput)
private def mat : Matrix := fun i j => UInt64.ofNat (3*i + j + 1)
#guard matmulTiled 3 5 7 4 mat mat == matmulRef 5 7 4 mat mat
#guard droppedKTile 3 4 mat mat 1 2 != matmulAt 4 mat mat 1 2

private def hw : HardwareProfile := {cpuCores := 16, gpuCores := 64, spawnOverheadNs := 0}
private def vec : VectorPlan := ⟨.vecAdd, 512, Int.ofNat, fun _ => -7, -3⟩
#guard (lowerGPU vec hw (.gpuGrid 64)).isSome
#guard (lowerGPU {vec with op := .axpy} hw (.gpuGrid 64)).isSome
#guard (lowerGPU vec hw (.gpuGrid 0)).isNone
#guard (lowerGPU vec hw (.gpuGrid 3)).isNone
#guard (lowerGPU {vec with n := 2048} hw (.gpuGrid 2048)).isNone
#guard (lowerGPU {vec with n := 0} hw (.gpuGrid 64)).isNone
#guard (lowerGPU {vec with n := 256} hw (.gpuGrid 64)).isNone
#guard (lowerGPU vec {hw with gpuCores := 0} (.gpuGrid 64)).isNone
#guard (lowerGPU vec {hw with spawnOverheadNs := 1000} (.gpuGrid 64)).isNone
#guard synthesize (.fusedMapReduce 256 0 .square .u64Add) hw == .seq

end LeanNative.Tests.G10Progressive
