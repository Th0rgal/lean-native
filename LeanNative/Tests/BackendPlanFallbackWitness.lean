/-!
# Row-4 negative witness (`LeanNative.Tests.BackendPlanFallbackWitness`)

A module that genuinely falls back, used to prove the amended Wave 1 row-4 predicate can fail:

* `scaleU64` lowers natively, so `proved_count ≥ 1` holds and the witness is not vacuously empty.
* `fmaF64` takes `Float` arguments, which `LCNFIngest.classifyImpureType?` delegates to the stock
  backend, so it is reported as a fallback that is neither the stock `_lean_main` entry nor a
  declaration the elaborated environment marks `unsafe`.

`lean-native backend-plan --backend=hybrid <this file> --module Wave1.FallbackWitness` must therefore
report `unexplained_fallback_count = 1` and `row4_gate_holds = false`. CI runs exactly that and fails
the build if the predicate ever accepts this module.
-/

namespace LeanNative.Tests.BackendPlanFallbackWitness

@[noinline] def scaleU64 (x : UInt64) : UInt64 := x * 8 + 1

@[noinline] def fmaF64 (x y : Float) : Float := x * y + 1.0

end LeanNative.Tests.BackendPlanFallbackWitness
