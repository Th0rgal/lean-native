import LeanNative.Driver.BackendMode

/-!
# Row-4 policy classification tests (`LeanNative.Tests.BackendPlanPolicyTests`)

Pure-kernel checks of the amended Wave 1 row-4 predicate in `BackendMode`:

* `classifyFallback` names exactly two exclusions and nothing else.
* `BackendReceipt.withPolicy` is fail-closed: without environment-derived `unsafe` symbols only the
  stock entry is excluded, so an unclassified fallback stays `unexplained`.
* `row4GateHolds` is false on a genuine fallback and false on an empty proved set, so the gate is
  not a tautology.
-/

namespace LeanNative.Tests.BackendPlanPolicyTests

open LeanNative.Driver

def baseReceipt : BackendReceipt := {
  mode := .hybrid
  moduleName := "Wave1.Test"
  provedDecls := ["l_scaleU64"]
  compiledDecls := ["l_scaleU64"]
  fallbackDecls := ["_lean_main", "l_impl", "l_fmaF64"]
  fullyProvedClosure := false
}

def unsafeImpls : List String := ["l_impl"]

-- 1. Exactly two named exclusions, everything else is `unexplained`.
#guard classifyFallback unsafeImpls "_lean_main" == .stockEntry
#guard classifyFallback unsafeImpls "l_impl" == .unsafeByPolicy
#guard classifyFallback unsafeImpls "l_fmaF64" == .unexplained
#guard classifyFallback [] "l_impl" == .unexplained
#guard stockEntrySym == "_lean_main"

-- 2. The receipt split is fail-closed without an environment.
#guard (baseReceipt.withPolicy unsafeImpls).policyExcludedFallbacks ==
  [("_lean_main", .stockEntry), ("l_impl", .unsafeByPolicy)]
#guard (baseReceipt.withPolicy unsafeImpls).unexplainedFallbacks == ["l_fmaF64"]
#guard (baseReceipt.withPolicy []).unexplainedFallbacks == ["l_impl", "l_fmaF64"]
#guard (baseReceipt.withPolicy []).policyExcludedFallbacks == [("_lean_main", .stockEntry)]

-- 3. The gate fails on a genuine fallback and on an empty proved set.
#guard !(baseReceipt.withPolicy unsafeImpls).row4GateHolds
#guard !(baseReceipt.withPolicy []).row4GateHolds
#guard (baseReceipt.withPolicy ["l_impl", "l_fmaF64"]).row4GateHolds
#guard !({ baseReceipt with provedDecls := [] } |>.withPolicy ["l_impl", "l_fmaF64"]).row4GateHolds
#guard !(baseReceipt.withPolicy ["l_impl", "l_fmaF64"] |>.withPolicy []).row4GateHolds

-- 4. The receipt JSON carries both classes and the verdict.
#guard ((baseReceipt.withPolicy unsafeImpls).toJson.splitOn "\"class\":\"unsafe_by_policy\"").length == 2
#guard ((baseReceipt.withPolicy unsafeImpls).toJson.splitOn "\"class\":\"stock_entry\"").length == 2
#guard ((baseReceipt.withPolicy unsafeImpls).toJson.splitOn "\"unexplained_fallback_count\":1").length == 2
#guard ((baseReceipt.withPolicy unsafeImpls).toJson.splitOn "\"row4_gate_holds\":false").length == 2
#guard ((baseReceipt.withPolicy ["l_impl", "l_fmaF64"]).toJson.splitOn "\"row4_gate_holds\":true").length == 2

end LeanNative.Tests.BackendPlanPolicyTests
