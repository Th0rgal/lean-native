import LeanNative.Proofs.Passes.UnboxPass
import LeanNative.Proofs.Passes.WordPeepholePass
import LeanNative.Proofs.Passes.PerceusUniqPass

/-!
# End-to-end refinement of the 4-pass default pipeline (`LeanNative.Proofs.Passes.PipelineRefines`)

`optimizeModule` runs `InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole` in that order.
`ModRefines.optimizeModuleCore_refines_of_passes` needs all four passes to be `PassSound` for one
common `WF`. That is false for `PerceusReuse` with `WF := True` (`perceus_not_passSound_anyOracle`).
So this file chains the four stages directly, and every side condition is stated on the module that
stage actually receives:

* **`optimizeModule_refines`**: if
  1. the oracle is address-insensitive (`ExtRename`) and normalizing (`ExtNorm`),
  2. `InlineCases.runModule m` refines `m` under some admission `AdmI` (the single admitted stage,
     to be discharged by the InlineCases simulation), and
  3. the module Perceus receives, `UnboxScalarTuple.runModule (InlineCases.runModule m)`, is
     `LocalUnique` (decidable, and implied by `FusionFree`),

  then `(optimizeModule m).1` refines `m` under `pipelineAdm AdmI` (`AdmI ∧ unboxAdm`, where
  `unboxAdm` implies both `perceusAdm` and `wpAdm`).
* **`optimizeModule_refines_of_inlineId`**: the same theorem when InlineCases is the identity on `m`,
  which needs no admission.
* **`optimizeModule_refines_witness`**: non-vacuity on `pipeModule`, where the whole pipeline really fuses
  `dec x; alloc` into `reuse` (`optimizeModule_pipe_fuses`).
-/

namespace LeanNative.Proofs.Passes.PipelineRefines

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusUniq

/-- `ModRefines` is antitone in the admission: a smaller admission set gives a weaker claim. -/
theorem ModRefines.mono_adm {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module}
    (hA : ∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h)
    (hR : ModRefines ext A m m') : ModRefines ext A' m m' := by
  intro fn d hd
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd
  exact ⟨d', hd', hp, fun roots env h Q hAd hQ hE => hr roots env h Q (hA _ _ _ _ _ hAd) hQ hE⟩

/-- The pipeline admission: the InlineCases admission plus `unboxAdm`. -/
def pipelineAdm (AdmI : DeclAdmitted) : DeclAdmitted := fun fn ps roots env h =>
  AdmI fn ps roots env h ∧ UnboxSim.unboxAdm fn ps roots env h

theorem unboxAdm_perceusAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : UnboxSim.unboxAdm fn ps roots env h) : PerceusSim.perceusAdm fn ps roots env h :=
  ⟨hA.1, hA.2.1, hA.2.2.1⟩

theorem unboxAdm_wpAdm {fn : String} {ps : List Param} {roots : List Addr} {env : VarEnv}
    {h : Heap} (hA : UnboxSim.unboxAdm fn ps roots env h) : WordPeepholePass.wpAdm fn ps roots env h :=
  ⟨hA.2.2.2.1, hA.2.2.2.2⟩

/-- `optimizeModule` is the four stages composed. -/
theorem optimizeModule_fst (m : Module) :
    (optimizeModule m).1 = WordPeephole.runModule (PerceusReuse.runModule
      (UnboxScalarTuple.runModule (InlineCases.runModule m))) := by
  rw [← optimizeModuleCore_eq]; rfl

/-- **End-to-end refinement of the default pipeline**, with every side condition explicit. -/
theorem optimizeModule_refines {ext : ExtOracle} {AdmI : DeclAdmitted} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hInline : ModRefines ext AdmI m (InlineCases.runModule m))
    (hLU : LocalUnique (UnboxScalarTuple.runModule (InlineCases.runModule m))) :
    ModRefines ext (pipelineAdm AdmI) m (optimizeModule m).1 := by
  rw [optimizeModule_fst]
  have h1 := ModRefines.mono_adm (A' := pipelineAdm AdmI) (fun _ _ _ _ _ hA => hA.1) hInline
  have h2 := ModRefines.mono_adm (A' := pipelineAdm AdmI) (fun _ _ _ _ _ hA => hA.2)
    ((UnboxSim.unbox_passSound hX hN (InlineCases.runModule m) trivial).2)
  have h3 := ModRefines.mono_adm (A' := pipelineAdm AdmI)
    (fun _ _ _ _ _ hA => unboxAdm_perceusAdm hA.2) (perceus_modRefines_of_localUnique hX _ hLU)
  have h4 := ModRefines.mono_adm (A' := pipelineAdm AdmI)
    (fun _ _ _ _ _ hA => unboxAdm_wpAdm hA.2)
    ((WordPeepholePass.wordPeephole_passSound hN
      (PerceusReuse.runModule (UnboxScalarTuple.runModule (InlineCases.runModule m))) trivial).2)
  exact (h1.trans h2).trans (h3.trans h4)

/-- When InlineCases leaves `m` unchanged, no InlineCases admission is needed. -/
theorem optimizeModule_refines_of_inlineId {ext : ExtOracle} {m : Module}
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hId : InlineCases.runModule m = m) (hLU : LocalUnique (UnboxScalarTuple.runModule m)) :
    ModRefines ext UnboxSim.unboxAdm m (optimizeModule m).1 := by
  have hR := optimizeModule_refines (AdmI := fun _ _ _ _ _ => True) hX hN
    (by rw [hId]; exact ModRefines.refl _ _ _) (by rw [hId]; exact hLU)
  exact ModRefines.mono_adm (fun _ _ _ _ _ hA => ⟨trivial, hA⟩) hR

/-- Witness module `f () := let x1 := 7; x0 := ctor0 [] [x1]; x3 := x0.scalar[8]; dec x0;
    x2 := ctor0 [] [x3]; ret x2`. The slot is read before the `dec`, so `UnboxScalarTuple` keeps it. -/
def pipeCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
    (.letOp 3 (.scalar .i64) (.projScalar 8 .i64) [0] (.rcDec 0 1 (.alloc 2 0 [] [(3, .i64)] (.ret 2)))))

def pipeModule : Module :=
  { moduleName := "pipe", decls := [{ name := "f", params := [], retTy := .obj, body := pipeCode }] }

theorem pipeModule_inlineId : InlineCases.runModule pipeModule = pipeModule := rfl

theorem pipeModule_unbox_localUnique : LocalUnique (UnboxScalarTuple.runModule pipeModule) := by
  decide

/-- The pipeline output on `pipeModule` really contains the fused `reuse`. -/
theorem optimizeModule_pipe_fuses : (optimizeModule pipeModule).1.decls.map (·.body) =
    [.letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
      (.letOp 3 (.scalar .i64) (.projScalar 8 .i64) [0] (.reuse 2 0 0 [] [(3, .i64)] (.ret 2))))] := by
  rw [← optimizeModuleCore_eq]; rfl

/-- **Non-vacuity**: the whole pipeline refines `pipeModule`, on which Perceus fuses. -/
theorem optimizeModule_refines_witness :
    ModRefines (fun _ _ _ _ => False) UnboxSim.unboxAdm pipeModule (optimizeModule pipeModule).1 :=
  optimizeModule_refines_of_inlineId PerceusSim.perceus_extRename_false (fun _ _ _ _ _ hF _ _ => hF)
    pipeModule_inlineId pipeModule_unbox_localUnique

end LeanNative.Proofs.Passes.PipelineRefines
