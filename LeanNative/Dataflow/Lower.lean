import LeanNative.Dataflow.Partition
import LeanNative.Dataflow.Schedule
import LeanNative.Dataflow.Extract
import LeanNative.IR.LNIR0
import LeanNative.Backend.SimdChoose
import LeanNative.Backend.SimdLower

namespace LeanNative.Dataflow

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow.Extract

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

/-- One ordered `[lo, hi)` worker range. The runtime consumes this descriptor
and does not re-split the domain. -/
structure ChunkDesc where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq, Inhabited

open LeanNative.Backend.LLVMAst

/-- Four-word inner loop. The packed two-bit indices select the input lanes.
The last zero to three indices are handled by the scalar epilogue. -/
structure VectorLoop where
  n : UInt64
  init : UInt64
  lanes : Nat
  route : Nat
  instrs : List LLVMInstr
  deriving Repr, Inhabited

inductive Lowered where
  | sequential (body : Code)
  | multicore (body : Code) (init : UInt64) (chunks : List ChunkDesc)
  | simd (body : Code) (loop : VectorLoop)
  deriving Repr, Inhabited

def litWord (dst : VarId) (w : UInt64) (k : Code) : Code :=
  .letLit dst (.scalar .i64) (.word .i64 w.toBitVec) k

def loopParams : List Param :=
  [⟨0, "i", .scalar .i64, false⟩, ⟨1, "acc", .scalar .i64, false⟩]

/-- Test before multiplying. The join has no free variables. Its bound and
increment are local literals, and the entry bindings have separate IDs. -/
def squareLoop (hi : UInt64) : Code :=
  litWord 2 hi <|
    .guard (.wordUlt .i64 0 2)
      (.letOp 3 (.scalar .i64) (.mul .i64) [0, 0] <|
       .letOp 4 (.scalar .i64) (.add .i64) [1, 3] <|
       litWord 5 1 <|
       .letOp 6 (.scalar .i64) (.add .i64) [0, 5] (.jmp 0 [6, 4]))
      (.ret 1)

def squareBody (lo hi init : UInt64) : Code :=
  .jp 0 loopParams (squareLoop hi) (litWord 7 lo (litWord 8 init (.jmp 0 [7, 8])))

def ChunkDesc.body (d : ChunkDesc) : Code :=
  squareBody (UInt64.ofNat d.lo) (UInt64.ofNat d.hi) 0

def lowerSeqBody (n init : UInt64) : ScalarFn1 → ReduceOp → Option Code
  | .square, .u64Add => some (squareBody 0 n init)
  | _, _ => none

def descriptors (n w : Nat) : List ChunkDesc :=
  (chunkBounds n w).map fun b => ⟨b.1, b.2⟩

def chunkDescs (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : List ChunkDesc :=
  match p, checked p facts s with
  | .fusedMapReduce n _ _ _, .parChunked w => descriptors n.toNat w
  | _, _ => []

def validChunk (d : ChunkDesc) : Bool := d.lo ≤ d.hi && d.hi < UInt64.size

/-- Only the square/add kernel has both an instruction proof and a partition
proof. A rejected request always returns the original caller's code. -/
def lowerChecked (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) : Lowered :=
  let fallback := Lowered.sequential (reify df (some p))
  if checkScheduleLegal p facts s = false then fallback
  else match p with
    | .fusedMapReduce n z f op =>
      match lowerSeqBody n z f op with
      | none => fallback
      | some body =>
        match s with
        | .seq => .sequential body
        | .parChunked w =>
          let ds := descriptors n.toNat w
          if w ≤ h.cpuCores && ds.all validChunk then .multicore body z ds else fallback
        | _ => fallback
    | _ => fallback

def loweredSeq? : Lowered → Option Code
  | .sequential c => some c
  | _ => none

def loweredBody : Lowered → Code
  | .sequential c | .multicore c .. | .simd c .. => c

def emitsVector : Lowered → Bool
  | .simd _ v => !v.instrs.isEmpty
  | _ => false

end LeanNative.Dataflow
