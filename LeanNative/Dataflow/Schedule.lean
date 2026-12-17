import LeanNative.Dataflow.Hardware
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

def proposeSchedule (p : DataflowPlan) (h : HardwareProfile) : Schedule :=
  match p with
  | .fusedMapReduce n _ _ _ =>
    let w := min h.cpuCores maxWorkers
    let cost := n.toNat * h.elemCostNs
    if w > 1 && n.toNat > 4096 && cost / w + (w - 1) * h.spawnOverheadNs < cost
    then .parChunked w else .seq
  | _ => .seq

def checkScheduleLegal (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : Bool :=
  match p, s with
  | _, .seq => true
  | .fusedMapReduce _ _ _ op, .parChunked w
  | .fusedMapReduce _ _ _ op, .treeReduce w
  | .prefixScan _ _ op, .parChunked w => 1 ≤ w && w ≤ maxWorkers && (facts.lookup op).isSome
  | .taskPair l r, .parTasks a b => checkScheduleLegal l facts a && checkScheduleLegal r facts b
  | _, _ => false

def gate (p : DataflowPlan) (facts : AlgebraicFacts) : Transform.CertifiedGate Schedule Unit :=
  ⟨0, fun _ => 0, fun _ _ => checkScheduleLegal p facts⟩

def checked (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) :=
  (gate p facts).withFallback .seq () s

def synthesize (p : DataflowPlan) (h : HardwareProfile) := checked p {} (proposeSchedule p h)

end LeanNative.Dataflow
