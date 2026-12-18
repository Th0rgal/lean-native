import LeanNative.Dataflow.ScheduleCost
import LeanNative.Dataflow.Algebra
import LeanNative.Transform.CertifiedGate

namespace LeanNative.Dataflow

inductive Schedule where
  | seq
  | simd (lanes : Nat)
  | parChunked (workers : Nat)
  | treeReduce (workers : Nat)
  | gpuGrid (blockSize : Nat)
  | parTasks (left right : Schedule)
  deriving DecidableEq, Repr

structure AlgebraicFacts where
  lookup : (op : ReduceOp) → Option {e // MonoidLaw op.eval e} := ReduceOp.evidence

def maxWorkers := 16

private def planSize : DataflowPlan → Nat
  | .rangeMap n _ | .rangeReduce n .. | .fusedMapReduce n .. | .zipMapReduce n ..
  | .prefixScan n .. | .seqLoopFallback n .. => n.toNat
  | .taskPair a b => planSize a + planSize b

private def vectorSchedule (h : HardwareProfile) (n : Nat) : Schedule :=
  let work := n * h.elemCostNs
  if n > 256 && n % 64 == 0 && h.gpuCores > 1 &&
      gpuCostNs h n < work then .gpuGrid 64
  else if 1 < h.simdLanes && h.simdLanes ≤ n && work > 0 then .simd h.simdLanes
  else .seq

def proposeSchedule (p : DataflowPlan) (h : HardwareProfile) : Schedule :=
  let w := min h.cpuCores maxWorkers
  match p with
  | .rangeMap n _ => vectorSchedule h n.toNat
  | .rangeReduce n .. | .fusedMapReduce n _ .index _ =>
    if forkTree h n.toNat w then .treeReduce w
    else if w == 1 && n.toNat > 4096 && h.elemCostNs > 0 then .treeReduce 1
    else .seq
  | .prefixScan n .. =>
    if forkScan h n.toNat w then .parChunked w else .seq
  | .fusedMapReduce n .. =>
    if forkChunks h n.toNat w then .parChunked w else .seq
  | .taskPair a b =>
    let q := min (planSize a) (planSize b)
    if q > 4096 && (forkPolicy h 2 q q).allows h q && h.spawnOverheadNs < q * h.elemCostNs then
      .parTasks (proposeSchedule a {h with cpuCores := w / 2})
        (proposeSchedule b {h with cpuCores := w - w / 2})
    else .seq
  | _ => .seq

def checkScheduleLegal (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : Bool :=
  match p, s with
  | _, .seq => true
  | .rangeMap n _, .simd k => 1 < k && k ≤ n.toNat
  | .rangeMap n _, .gpuGrid k => 1 ≤ k && k ≤ 1024 && n > 0 && n.toNat % k == 0
  | .rangeReduce n _ op, .treeReduce w
  | .fusedMapReduce n _ _ op, .parChunked w
  | .fusedMapReduce n _ _ op, .treeReduce w
  | .prefixScan n _ op, .parChunked w => 1 ≤ w && w ≤ min maxWorkers n.toNat && (facts.lookup op).isSome
  | .taskPair l r, .parTasks a b => checkScheduleLegal l facts a && checkScheduleLegal r facts b
  | _, _ => false

def gate (p : DataflowPlan) (facts : AlgebraicFacts) : Transform.CertifiedGate Schedule Unit :=
  ⟨0, fun _ => 0, fun _ _ => checkScheduleLegal p facts⟩

def checked (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) :=
  (gate p facts).withFallback .seq () s

def synthesize (p : DataflowPlan) (h : HardwareProfile) := checked p {} (proposeSchedule p h)

end LeanNative.Dataflow
