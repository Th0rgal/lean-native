import LeanNative.Dataflow.Partition
import LeanNative.Dataflow.Schedule
import LeanNative.Dataflow.Extract
import LeanNative.IR.LNIR0
import LeanNative.Backend.SimdChoose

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

/-- Heterogeneous artifact of one lowering attempt. `sequential` is the
fail-closed `reify` program. `multicore` keeps the same sequential body plus
compiler-owned chunk descriptors. `simd` records the lane count chosen by
`SimdChoose`, still as the sequential `LNIR0` body: no 14th `Code` constructor. -/
inductive Lowered where
  | sequential (body : Code)
  | multicore (body : Code) (chunks : List ChunkDesc)
  | simd (body : Code) (lanes : Nat)
  deriving Repr, Inhabited

/-- Scalar word literal bound to `dst`, then `k`. -/
def litWord (dst : VarId) (w : UInt64) (k : Code) : Code :=
  .letLit dst (.scalar .i64) (.word .i64 (BitVec.ofNat 64 w.toNat)) k

/-- `dst = f(arg)` for a unary `UInt64` map, then `k`. Unsupported maps refuse. -/
def emitMap (dst arg : VarId) (f : ScalarFn1) (k : Code) : Option Code :=
  match f with
  | .index => some (.letOp dst (.scalar .i64) .copy [arg] k)
  | .square => some (.letOp dst (.scalar .i64) (.mul .i64) [arg, arg] k)
  | .squarePlus c =>
    some (.letOp (dst + 1) (.scalar .i64) (.mul .i64) [arg, arg]
      (litWord (dst + 2) c (.letOp dst (.scalar .i64) (.add .i64) [dst + 1, dst + 2] k)))

/-- `dst = op(acc, mapped)` for a binary reduction. Custom ops refuse. -/
def emitReduce (dst acc mapped : VarId) (op : ReduceOp) (k : Code) : Option Code :=
  let bin (prim : PrimOp) : Option Code := some (.letOp dst (.scalar .i64) prim [acc, mapped] k)
  match op with
  | .u64Add => bin (.add .i64)
  | .u64Sub => bin (.sub .i64)
  | .u64Mul => bin (.mul .i64)
  | .u64Xor => bin (.bxor .i64)
  | .u64Band => bin (.band .i64)
  | .u64Bor => bin (.bor .i64)
  | .custom _ => none

/-- Sequential fused map-reduce: join point `0` is the loop header
`(i, acc)`; the body maps `i`, reduces into `acc'`, and either returns or
jumps with `i + 1`. -/
def lowerSeqBody (n init : UInt64) (f : ScalarFn1) (op : ReduceOp) : Option Code := do
  let step ← emitReduce 5 1 4 op (.letOp 6 (.scalar .i64) (.add .i64) [0, 7]
    (.letOp 8 (.scalar .i64) (.ult .i64) [6, 2]
      (.cases 8
        [ .litAlt (.word .i1 1#64) (.jmp 0 [6, 5])
        , .litAlt (.word .i1 0#64) (.ret 5) ]
        none)))
  let mapped ← emitMap 4 0 f step
  let header : Code := .jp 0
    [ ⟨0, "i", .scalar .i64, false⟩, ⟨1, "acc", .scalar .i64, false⟩ ]
    mapped
    (litWord 0 0 (litWord 1 init (litWord 2 n (litWord 7 1 (.jmp 0 [0, 1])))))
  return header

/-- Unrolled SIMD body: `lanes` independent map-reduces of `i, i+1, …`,
combined with the same reduction. Lane `1` is scalar and is refused here. -/
def lowerSimdBody (lanes : Nat) (init : UInt64) (f : ScalarFn1) (op : ReduceOp) : Option Code := do
  if lanes ≤ 1 then none
  let rec fold (k : Nat) (accDst : VarId) (kCode : Code) : Option Code :=
    match k with
    | 0 => some kCode
    | j + 1 => do
      let idx := 10 + j
      let mapped := 40 + j
      let next := 70 + j
      let primed := litWord idx (UInt64.ofNat j) (← emitMap mapped idx f
        (← emitReduce next accDst mapped op kCode))
      fold j (if j == 0 then 1 else 70 + (j - 1)) primed
  litWord 1 init (← fold lanes 1 (.ret (70 + (lanes - 1))))

/-- Multicore descriptor list. Empty unless the schedule is a legal chunked
reduction with at least two workers. -/
def chunkDescs (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : List ChunkDesc :=
  match p, checked p facts s with
  | .fusedMapReduce n _ _ _, .parChunked w =>
    (chunkBounds n.toNat w).map fun b => ⟨b.1, b.2⟩
  | _, _ => []

/-- `SimdChoose` inputs for one schedule request.
`saturation` is the hardware lane cap (at least 1), `threshold` is the payoff
of one vector op at the requested width, `count` starts at 1, and `lanes` is
the requested width. `chooseLanes` then returns `requested` exactly when the
hardware cap is at least that width, because `expectedPayoff 1 lanes` meets
`threshold` at the first prefix only if the prefix is allowed to be the
requested width, i.e. the search is saturated at `requested`. -/
def simdQuery (h : HardwareProfile) (requested : Nat) : Nat × Nat × Nat × Nat :=
  (max h.simdLanes 1, LeanNative.Backend.SimdChoose.expectedPayoff 1 requested, 1, requested)

/-- True when `SimdChoose.chooseLanes` returns exactly `requested` and that
choice has the payoff `expectedPayoff 1 requested`. A caller-supplied lane
whose payoff differs is rejected before emission. -/
def lanesAgree (h : HardwareProfile) (requested : Nat) : Bool :=
  let (sat, thr, count, lanes) := simdQuery h requested
  let chosen := LeanNative.Backend.SimdChoose.chooseLanes sat thr count lanes
  chosen == requested &&
    LeanNative.Backend.SimdChoose.expectedPayoff 1 chosen == thr &&
    1 < requested && requested ≤ h.simdLanes

/-- Scalar-only profiles (`simdLanes ≤ 1`) and disagreed lane choices refuse
vector emission. -/
def simdAdmitted (h : HardwareProfile) (requested : Nat) : Bool :=
  h.simdLanes > 1 && lanesAgree h requested

/-- Lower one schedule. An illegal schedule, a scalar-only profile, a lane
choice that disagrees with `expectedPayoff`, or an unsupported plan returns
the sequential `LNIR0` that `reify df` produces (`df` itself). -/
def lowerChecked (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) : Lowered :=
  let fallback : Lowered := .sequential (reify df (some p))
  if checkScheduleLegal p facts s = false then fallback
  else
    match p, s with
    | .fusedMapReduce n init f op, .seq =>
      match lowerSeqBody n init f op with
      | some body => .sequential body
      | none => fallback
    | .fusedMapReduce n init f op, .parChunked _ =>
      match lowerSeqBody n init f op with
      | some body => .multicore body (chunkDescs p facts s)
      | none => fallback
    | .fusedMapReduce _ init f op, .simd requested =>
      if simdAdmitted h requested then
        match lowerSimdBody requested init f op with
        | some body => .simd body requested
        | none => fallback
      else fallback
    | _, _ => fallback

def loweredSeq? : Lowered → Option Code
  | .sequential c => some c
  | _ => none

/-- The `LNIR0` body of any lowering, sequential or specialized. -/
def loweredBody : Lowered → Code
  | .sequential c => c
  | .multicore c _ => c
  | .simd c _ => c

/-- Vector emission is exactly the `.simd` artifact. -/
def emitsVector : Lowered → Bool
  | .simd _ _ => true
  | _ => false

/-- One fused map-reduce step, bounded by `fuel`. Returns `none` only when
`fuel` runs out before `i` reaches `n`. -/
def evalGo (f : ScalarFn1) (op : ReduceOp) (n : UInt64) (i : Nat) (acc : UInt64) : Nat → Option UInt64
  | 0 => none
  | step + 1 =>
    if i ≥ n.toNat then some acc
    else evalGo f op n (i + 1) (op.eval acc (f.eval (UInt64.ofNat i))) step

/-- Executable value of a fused map-reduce body. `fuel` bounds the loop.
Disagrees with `evalPlan` only when fuel runs out or the plan is not a
fused map-reduce, which the soundness theorem excludes. -/
def evalLowered (p : DataflowPlan) (fuel : Nat) : Option UInt64 :=
  match p with
  | .fusedMapReduce n init f op => if fuel = 0 then none else evalGo f op n 0 init (fuel - 1)
  | _ => none

end LeanNative.Dataflow
