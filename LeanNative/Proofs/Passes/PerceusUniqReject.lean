import LeanNative.Proofs.Passes.PerceusUniq
import LeanNative.Proofs.Passes.PerceusAliasReject
import LeanNative.Proofs.Passes.PerceusHeapAliasReject

/-!
# The Perceus counterexamples are outside `LocalUnique` (`LeanNative.Proofs.Passes.PerceusUniqReject`)

The module-level form of `luCode_rejects_liveRead`, `luCode_rejects_paramAlias` and
`luCode_rejects_heapAlias`.
-/

namespace LeanNative.Proofs.Passes.PerceusUniq

theorem reuseModule_not_localUnique : ¬ LocalUnique PerceusReuseReject.reuseModule := by decide

theorem aliasModule_not_localUnique : ¬ LocalUnique PerceusAliasReject.aliasModule := by decide

theorem heapAliasModule_not_localUnique :
    ¬ LocalUnique PerceusHeapAliasReject.heapAliasModule := by decide

end LeanNative.Proofs.Passes.PerceusUniq
