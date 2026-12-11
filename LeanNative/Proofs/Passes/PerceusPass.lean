import LeanNative.Proofs.Passes.PerceusSim
import LeanNative.Proofs.Passes.ModRefines

/-!
# Perceus soundness on the fusion-free fragment (`LeanNative.Proofs.Passes.PerceusPass`)

`perceus_modRefines_of_fusionFree`: for every module in the decidable fragment `FusionFree`
(no `rcDec slot 1; alloc` site fuses into `reuse`), `PerceusReuse.runModule m` refines `m` on
admitted configurations (`perceusAdm`: well-formed heap, environment and roots below
`nextAddr`), for every address-insensitive oracle (`∀ n₀ m, ExtRename n₀ (progOf ext m)`).
This covers zero-count elision, `rcInc` merging and borrow cancellation.

Why the theorem is stated for modules in the fragment, and not as `PassSound`:

* fusion is unsound in general (`PerceusReuseReject.perceus_not_passSound_liveExt`), and even on
  the requested fragment "the code after a fused `rcDec` never reads `slot`"
  (`PerceusAliasReject.perceus_not_passSound_slotUnread`: a second variable can alias `slot`);
* `PassSound _ _ FusionFree` would also need `FusionFree (runModule m)`, which is not proved.
-/

namespace LeanNative.Proofs.Passes.PerceusSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PerceusFrag

/-- Admitted call configurations for Perceus: well-formed heap, pointers and roots below
    `nextAddr`. -/
def perceusAdm : DeclAdmitted := fun _ _ roots env h =>
  HeapWF h ∧ (∀ x a, env.lookup? x = some (.ptr a) → a < h.nextAddr) ∧
    (∀ r ∈ roots, r < h.nextAddr)

/-- **Perceus soundness on `FusionFree` modules** for an address-insensitive oracle. -/
theorem perceus_modRefines_of_fusionFree {ext : ExtOracle}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (m : Module) (hm : FusionFree m) :
    ModRefines ext perceusAdm m (runModule m) := by
  intro fn d hd
  refine ⟨runDecl d, find_runDecl hd, rfl, ?_⟩
  rintro roots env h Q ⟨hW, henv, hroots⟩ hQ hE
  have hS := perceus_sim (progR := progOf ext m) (progO := progOf ext (runModule m)) rfl hm rfl
    (hX h.nextAddr _) hE (heapRel_init hW) (jpsO := []) (envRel_init henv) (by simp [PJpsRel])
    (hm d (List.mem_of_find?_eq_some hd))
  exact OmniEval.mono hS (fun _ _ hL => lift_obsClosed hQ hroots hL)

/-- The oracle without external results is address-insensitive. -/
theorem perceus_extRename_false (n₀ : Nat) (m : Module) :
    ExtRename n₀ (progOf (fun _ _ _ _ => False) m) :=
  fun _ _ _ _ _ _ _ hF _ _ => hF

/-- A module where the pass cancels a borrow: `inc x0; y := copy x0; dec x0; ret y`. -/
def borrowDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj,
    body := .rcInc 0 1 (.letOp 1 .obj .copy [0] (.rcDec 0 1 (.ret 1))) }

/-- The module of `borrowDecl`. -/
def borrowModule : Module := { moduleName := "borrow", decls := [borrowDecl] }

theorem borrowModule_fusionFree : FusionFree borrowModule := by decide

/-- The pass does cancel the borrow there. -/
theorem perceus_cancels_borrow :
    (runDecl borrowDecl).body = .letOp 1 .obj .copy [0] (.ret 1) := rfl

/-- Non-vacuity: an instance of `perceus_modRefines_of_fusionFree` on a module where the pass
    changes the code. -/
theorem perceus_modRefines_witness :
    ModRefines (fun _ _ _ _ => False) perceusAdm borrowModule (runModule borrowModule) :=
  perceus_modRefines_of_fusionFree perceus_extRename_false borrowModule borrowModule_fusionFree

end LeanNative.Proofs.Passes.PerceusSim
