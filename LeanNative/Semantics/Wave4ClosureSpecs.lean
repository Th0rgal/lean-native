import LeanNative.Semantics.Wave1Specs
import LeanNative.IR.LCNFIngest

/-!
# Wave 4 First-Class Closures (`LeanNative.Semantics.Wave4Specs`)

Fuel-bounded closure application over the Wave 1 `HeapObj` tag-245 closure
representation, the `lean_native_rt_apply_n` runtime oracle with its fail-closed
arity cap shared with LCNF ingestion.

`Wave4ApplyFuel` indexes the Wave 1 `ClosureApplySpec` by a fuel bound: fuel is a
upper bound on `supplied.length`, and every `over` step consumes exactly one fuel
unit (both recursive calls run at `fuel - 1`). Erasing the fuel is sound;
rebuilding it at `supplied.length` is complete. The oracle additionally caps
`supplied.length` at `maxApplyArgs = 16`, matching the sixteen registered
`lean_native_rt_apply_n` forwarders.
-/

namespace LeanNative.Semantics.Wave4Specs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs

/-- The largest argument count the registered `lean_native_rt_apply_n` forwarders carry:
`apply_16` is the last registered shim, anything beyond it is rejected fail-closed. -/
def maxApplyArgs : Nat := LCNFIngest.maxApplyArity

/-- Fuel-bounded closure application on `Heap`. Fuel upper-bounds `supplied.length`, and each
`over` step consumes one fuel unit (both recursive calls run at `fuel - 1`). The three
constructors mirror `ClosureApplySpec` premise-for-premise, so erasing the fuel is sound and
rebuilding it at `supplied.length` is complete. -/
inductive Wave4ApplyFuel (prog : ProgEnv) :
    Nat → Val → List Val → Heap → (Val → Heap → Prop) → Prop where
  | under {fuel clVal supplied h Q a o fnIdx arity hInc hDec v h'} :
      supplied.length ≤ fuel →
      supplied ≠ [] →
      supplied.all (valWellFormed h) = true →
      clVal = .ptr a →
      h.lookup? a = some o →
      closureObj o fnIdx arity →
      o.objs.length + supplied.length < arity →
      heapIncEach h o.objs = some hInc →
      heapRcDec hInc clVal 1 = some hDec →
      allocClosure hDec fnIdx arity (o.objs ++ supplied) = some (v, h') →
      Q v h' →
      Wave4ApplyFuel prog fuel clVal supplied h Q
  | exact {fuel clVal supplied h Q a o fnIdx arity hInc hDec d calleeEnv} :
      supplied.length ≤ fuel →
      supplied ≠ [] →
      supplied.all (valWellFormed h) = true →
      clVal = .ptr a →
      h.lookup? a = some o →
      closureObj o fnIdx arity →
      o.objs.length + supplied.length = arity →
      heapIncEach h o.objs = some hInc →
      heapRcDec hInc clVal 1 = some hDec →
      prog.decls[fnIdx]? = some d →
      d.params.length = arity →
      bindParamList d.params (o.objs ++ supplied) [] = some calleeEnv →
      OmniEval prog calleeEnv [] hDec d.body Q →
      Wave4ApplyFuel prog fuel clVal supplied h Q
  | over {fuel clVal supplied h Q Qmid a o fnIdx arity} :
      supplied.length ≤ fuel →
      supplied ≠ [] →
      supplied.all (valWellFormed h) = true →
      clVal = .ptr a →
      h.lookup? a = some o →
      closureObj o fnIdx arity →
      arity < o.objs.length + supplied.length →
      Wave4ApplyFuel prog (fuel - 1) clVal (supplied.take (arity - o.objs.length)) h Qmid →
      (∀ vMid hMid, Qmid vMid hMid →
        Wave4ApplyFuel prog (fuel - 1) vMid (supplied.drop (arity - o.objs.length)) hMid Q) →
      Wave4ApplyFuel prog fuel clVal supplied h Q

/-- The `lean_native_rt_apply_n` oracle on `Heap`: forwards at most `maxApplyArgs` arguments
into the fuel-bounded contract at fuel `supplied.length`. Beyond the cap the oracle is
uninhabited (fail-closed). -/
def wave4ApplyShim (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  supplied.length ≤ maxApplyArgs ∧ Wave4ApplyFuel prog supplied.length clVal supplied h Q

end LeanNative.Semantics.Wave4Specs
