import LeanNative.Dataflow.Lower
import LeanNative.Dataflow.Partition
import LeanNative.Dataflow.Schedule

namespace LeanNative.Dataflow

inductive SlotOrder where
  | ordered | unordered | strided
  deriving DecidableEq

structure SplitWitness where
  workers : Nat
  bounds : List (Nat × Nat)
  order : SlotOrder := .ordered

/-- Edges come from the source graph, separately from the proposed split.
A read of another slot's write prevents independent execution. -/
def independentSlots (bounds : List (Nat × Nat)) (reads : List (Nat × Nat)) : Bool :=
  reads.all fun (reader, writer) =>
    bounds.any fun (lo, hi) => lo ≤ reader && reader < hi && lo ≤ writer && writer < hi

variable {α : Type}

structure SplitLaws (op : α → α → α) where
  assoc : IsAssociative op
  comm : Option (PLift (∀ x y, op x y = op y x)) := none

/-- The compact Schedule format only stores a worker count. Validate explicit
slots before erasing them. Reorderable proposals normalize to index order. -/
def checkSplit {op : α → α → α} (laws : Option (SplitLaws op)) (n : Nat)
    (reads : List (Nat × Nat)) (s : SplitWitness) : Bool :=
  match laws with
  | none => false
  | some law =>
    1 ≤ s.workers && s.workers ≤ min n maxWorkers &&
    (s.order == .ordered || law.comm.isSome) &&
    s.bounds == chunkBounds n s.workers && independentSlots s.bounds reads

/-- At the boundary for explicit CPU reduction witnesses, check the source
edges, exact partition and hardware budget before discarding the metadata.
The compact Schedule itself cannot express noncanonical slots or strides. -/
def checkedChunks (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) (facts : AlgebraicFacts)
    (h : HardwareProfile) (reads : List (Nat × Nat)) (s : SplitWitness) : Schedule :=
  let p := DataflowPlan.fusedMapReduce n z f op
  let laws := (facts.lookup op).map fun e => SplitLaws.mk e.property.assoc none
  let allowed := forkChunks h n.toNat s.workers && checkSplit laws n.toNat reads s
  (gate p facts).withAdmission allowed .seq () (.parChunked s.workers)

/-- An associative operator need have no neutral element. Seed each
nonempty chunk with its own first element and use the initial value once. -/
def combineSlot (op : α → α → α) (acc : α) : List α → α
  | [] => acc
  | x :: xs => op acc (xs.foldl op x)

def checkedSplit (op : α → α → α) (laws : Option (SplitLaws op)) (n : Nat)
    (reads : List (Nat × Nat)) (s : SplitWitness) (f : Nat → α) (z : α) : α :=
  if checkSplit laws n reads s then
    (s.bounds.map fun b => (rangeChunk b).map f).foldl (combineSlot op) z
  else ((List.range n).map f).foldl op z

/-- Consume a single scheduling decision. A refusal skips emission entirely. -/
def emitScheduled (s : Schedule) (original : α) (emit : Schedule → Option α) : α :=
  match s with
  | .seq => original
  | candidate => (emit candidate).getD original

/-- Keep the original artifact verbatim, including formatting, on fallback.
Only the caller's lowering function constructs new text. -/
def scheduleText (p : DataflowPlan) (h : HardwareProfile) (original : String)
    (emit : Schedule → Option String) : String :=
  emitScheduled (synthesize p h) original emit

/-- Lower exactly the admitted split. A sequential request to `lowerChecked`
can rebuild the body, so bypass it on refusal. Commit code and text together
only when the backend supports the split and emission succeeds. -/
def lowerCheckedChunks (df : IR.LNIR0.Code) (original : String)
    (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) (facts : AlgebraicFacts)
    (h : HardwareProfile) (reads : List (Nat × Nat)) (s : SplitWitness)
    (emit : Lowered → Option String) : Lowered × String :=
  emitScheduled (checkedChunks n z f op facts h reads s) (.sequential df, original) fun sched =>
    let out := lowerChecked df (.fusedMapReduce n z f op) facts h sched
    match out with
    | .multicore .. => (emit out).map fun text => (out, text)
    | _ => none

end LeanNative.Dataflow
