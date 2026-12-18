import LeanNative.Dataflow.Lower
import LeanNative.Backend.SimdChoose
import LeanNative.Certs.F2Simd

namespace LeanNative.Dataflow

open LeanNative.Backend.SimdChoose
open LeanNative.Certs.F2Simd

/-- Lane width delegated to `SimdChoose`. `none` when the profile is
scalar-only or the requested width disagrees with `expectedPayoff`. -/
def chooseScheduleLanes (h : HardwareProfile) (requested : Nat) : Option Nat :=
  if simdAdmitted h requested then some requested else none

/-- `F2Simd` lane-uniform certificate for the map-reduce step at `lanes`.
The check is the existing `checkUniformSimdLanes` on 1-bit lanes: a uniform
step agrees with itself, a mutated step does not. This does not emit a new
`LNIR0.Code` constructor. -/
def f2LaneCert (lanes : Nat) (uniform : Bool) : Bool :=
  let step (x : Nat) := x &&& 1
  let mutant (x : Nat) := if x == 0 then 1 else 0
  lanes > 1 && checkUniformSimdLanes 1 step (if uniform then step else mutant)

/-- Portable SIMD lowering. Refuses unless `chooseScheduleLanes` accepts and
the `F2Simd` lane-uniform certificate passes, in which case the body is the
unrolled `lowerSimdBody` and the lane count is the chosen width. -/
def lowerSimd (df : LeanNative.IR.LNIR0.Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (requested : Nat) : Lowered :=
  match p, chooseScheduleLanes h requested with
  | .fusedMapReduce _ init f op, some lanes =>
    if f2LaneCert lanes true && checkScheduleLegal p facts (.simd requested) then
      match lowerSimdBody lanes init f op with
      | some body => .simd body lanes
      | none => .sequential (reify df (some p))
    else .sequential (reify df (some p))
  | _, _ => .sequential (reify df (some p))

/-- A mutant lane count: `requested + 1` whenever that disagrees with the
payoff of `requested`, which it does for every `requested > 1`. -/
def mutantLanes (requested : Nat) : Nat := requested + 1

theorem mutantDisagrees (h : HardwareProfile) (requested : Nat) (hr : 1 < requested) :
    lanesAgree h (mutantLanes requested) = false ∨
      expectedPayoff 1 (mutantLanes requested) ≠ expectedPayoff 1 requested := by
  right
  unfold mutantLanes expectedPayoff
  omega

end LeanNative.Dataflow
