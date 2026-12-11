import LeanNative.Proofs.Passes.PerceusUniqSim
import LeanNative.Proofs.Passes.PerceusPass

/-!
# Perceus soundness with reuse fusion (`LeanNative.Proofs.Passes.PerceusUniqPass`)

`perceus_modRefines_of_localUnique`: for every module in the decidable fragment `LocalUnique`,
`PerceusReuse.runModule m` refines `m` on admitted configurations (`perceusAdm`), for every
address-insensitive oracle (`∀ n₀ m, ExtRename n₀ (progOf ext m)`). Unlike
`perceus_modRefines_of_fusionFree`, this **includes the `rcDec slot 1; alloc ↦ reuse` fusion**.

No further oracle hypothesis is needed, and none would suffice without a fragment:
`PerceusHeapAliasReject.perceus_not_modRefines_heapAlias` breaks fusion for every oracle (the
freed cell is still referenced from the heap). `LocalUnique` rejects all three counterexamples
(`reuseModule`, `aliasModule`, `heapAliasModule`), contains every `FusionFree` module
(`fusionFree_localUnique`), and contains a module where the pass fuses (`uniqModule`).

As for `perceus_modRefines_of_fusionFree`, the statement is per module rather than `PassSound`,
which would also need `LocalUnique (runModule m)`.
-/

namespace LeanNative.Proofs.Passes.PerceusUniq

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusSim

/-- **Perceus soundness with reuse fusion on `LocalUnique` modules** for an address-insensitive
    oracle. -/
theorem perceus_modRefines_of_localUnique {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (m : Module) (hm : LocalUnique m) :
    ModRefines ext perceusAdm m (runModule m) := by
  intro fn d hd
  refine ⟨runDecl d, find_runDecl hd, rfl, ?_⟩
  rintro roots env h Q ⟨hW, henv, hroots⟩ hQ hE
  have hS := (perceus_usim (progR := progOf ext m) (progO := progOf ext (runModule m)) rfl hm rfl
    (hX h.nextAddr _) hE).1 (aext_refl _) (heapRel_init hW) (jpsO := []) (envRel_init henv)
    (fun x hx => absurd hx List.not_mem_nil) trivial (hm d (List.mem_of_find?_eq_some hd))
    (uinv_nil _ _ _ _ _ _ _ _ _)
  exact OmniEval.mono hS (fun _ _ hL => lift_obsClosed hQ hroots hL)

/-- Non-vacuity: an instance on a module where the pass fuses `rcDec x0 1; alloc` into
    `reuse` (`uniqModule_fuses`). -/
theorem perceus_modRefines_fused_witness :
    ModRefines (fun _ _ _ _ => False) perceusAdm uniqModule (runModule uniqModule) :=
  perceus_modRefines_of_localUnique perceus_extRename_false uniqModule uniqModule_localUnique

end LeanNative.Proofs.Passes.PerceusUniq
