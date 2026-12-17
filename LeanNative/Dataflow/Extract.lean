import Lean.Expr
import LeanNative.Dataflow.Syntax

namespace LeanNative.Dataflow
open Lean

private def word := mkConst ``UInt64

private def literal? (x : Expr) : Option UInt64 := do
  let #[_, .lit (.natVal n), _] := x.getAppArgs | none
  let k := mkRawNatLit n
  guard (x == mkApp3 (mkConst ``OfNat.ofNat [.zero]) word k (mkApp (mkConst ``UInt64.instOfNat) k))
  guard (n < UInt64.size)
  return UInt64.ofNat n

private def bin (fn inst base : Name) (x y : Expr) :=
  mkApp6 (mkConst fn [.zero, .zero, .zero]) word word word
    (mkApp2 (mkConst inst [.zero]) word (mkConst base)) x y

private def plus := bin ``HAdd.hAdd ``instHAdd ``instAddUInt64

/-- Match the elaborated accumulator loop `List.foldl step init (List.range n.toNat)`.
Check the entire body, including instances and de Bruijn indices. No unfolding of
arbitrary callbacks, aliases or effectful code. A miss retains the source program. -/
def extract (body : Expr) (n : UInt64) : Option DataflowPlan := do
  let .lam _ ty fold _ := body.consumeMData | none
  let fold := fold.consumeMData
  guard (ty == word && fold.getAppFn == mkConst ``List.foldl [.zero, .zero])
  let #[a, b, step, seed, xs] := fold.getAppArgs | none
  guard (a == word && b.consumeMData == mkConst ``Nat &&
    xs == mkApp (mkConst ``List.range) (mkApp (mkConst ``UInt64.toNat) (mkBVar 0)))
  let .lam _ ta (.lam _ ti rhs _) _ := step | none
  guard (ta == a && ti == b)
  let z ← literal? seed
  let .app _ term := rhs | none
  let op ← if rhs == plus (mkBVar 1) term then some ReduceOp.u64Add
    else if rhs == bin ``HSub.hSub ``instHSub ``instSubUInt64 (mkBVar 1) term then some .u64Sub
    else none
  let i := mkApp (mkConst ``UInt64.ofNat) (mkBVar 0)
  let sq := bin ``HMul.hMul ``instHMul ``instMulUInt64 i i
  let f : ScalarFn1 ← if term == sq then some ScalarFn1.square else do
    let .app _ c := term | none
    guard (term == plus sq c)
    let k ← literal? c
    some (ScalarFn1.squarePlus k)
  return .fusedMapReduce n z f op

end LeanNative.Dataflow
