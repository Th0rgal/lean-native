import LeanNative.Dataflow.Partition
import LeanNative.Dataflow.Schedule

namespace LeanNative.Dataflow

/-- Specialize an immutable CPU job, including the exact partition. The driver
does not reimplement division or make a second scheduling decision. -/
def lower (p : DataflowPlan) (h : HardwareProfile) : Option String := do
  let .fusedMapReduce n z f op := p | none
  let sub ← match op with
    | .u64Add => some 0
    | .u64Sub => some 1
    | _ => none
  let offset ← match f with
    | .square => some 0
    | .squarePlus c => some c
    | _ => none
  let w ← match synthesize p h with
    | .seq => some 1
    | .parChunked w => some w
    | _ => none
  let ranges := (chunkBounds n.toNat w).map fun (lo, hi) =>
    "{" ++ s!"{lo}ULL,{hi}ULL" ++ "}"
  return "{" ++ s!"{n}ULL,{z}ULL,{offset}ULL,{sub},{w}," ++ "{" ++ String.intercalate "," ranges ++ "}}"

end LeanNative.Dataflow
