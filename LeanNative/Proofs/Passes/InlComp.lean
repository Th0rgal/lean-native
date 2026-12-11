import LeanNative.Proofs.Passes.InlFoldRc2
import LeanNative.Proofs.Passes.InlOwnWit
import LeanNative.Proofs.Passes.PipelineRefines

/-!
# The default pipeline on the ownership fragment (`InlComp`)

`optimizeModule` runs `InlineCases` (= `foldModule ∘ inlineModule`), `UnboxScalarTuple`,
`PerceusReuse` and `WordPeephole`, in that order. `PipelineRefines.optimizeModule_refines` needs
an InlineCases admission and `LocalUnique` for the module Perceus receives. This file composes the
per-declaration ownership theorems instead, and leaves that theorem unchanged.

1. inlining: `inline_modRefinesOn_own` (`NamesNodup m`, `ownClosed extSig m S`);
2. `cases` folding: `fold_modRefinesR` (`ReuseFree (inlineModule m)`);
3. unboxing: `unbox_passSound` (whole module);
4. Perceus: `perceus_modRefinesOn_of_ownClosed` (`ownClosed` of the module Perceus receives);
5. word peephole: `wordPeephole_passSound` (whole module).

The per-stage fragment conditions are bundled into one Boolean check on the input module,
`pipeOwnOK extSig m S`. It evaluates the passes, so `ownClosed` after inlining and unboxing is a
checked condition rather than a proved preservation lemma. The oracle hypotheses are those of
`optimizeModule_refines` plus `ExtOwnSig` and `ExternDet` (for `ExtSelf`, via `extSelf_of`).
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlineFold (inlineModule foldModule runModule_eq_fold foldAdm)
open LeanNative.Proofs.Passes.InlFoldRc (ReuseFree fold_modRefinesR)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup)
open LeanNative.Proofs.Passes.PipelineRefines (unboxAdm_wpAdm optimizeModule_fst)

/-! ## `ModRefinesOn` algebra -/

theorem ModRefinesOn.refl (P : String → Prop) (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefinesOn P ext Adm m m :=
  fun _ d hd _ => ⟨d, hd, rfl, RefinesOn.refl _ _ _⟩

theorem ModRefinesOn.trans {P : String → Prop} {ext : ExtOracle} {Adm : DeclAdmitted} {m1 m2 m3 : Module}
    (h12 : ModRefinesOn P ext Adm m1 m2) (h23 : ModRefinesOn P ext Adm m2 m3) : ModRefinesOn P ext Adm m1 m3 := by
  intro fn d hd hP
  obtain ⟨d2, hd2, hp2, hr12⟩ := h12 fn d hd hP
  obtain ⟨d3, hd3, hp3, hr23⟩ := h23 fn d2 hd2 hP
  rw [hp2] at hr23
  exact ⟨d3, hd3, hp3.trans hp2, RefinesOn.trans hr12 hr23⟩

theorem ModRefinesOn.mono_adm {P : String → Prop} {ext : ExtOracle} {A A' : DeclAdmitted} {m m' : Module}
    (hA : ∀ fn ps roots env h, A' fn ps roots env h → A fn ps roots env h)
    (hR : ModRefinesOn P ext A m m') : ModRefinesOn P ext A' m m' := by
  intro fn d hd hP
  obtain ⟨d', hd', hp, hr⟩ := hR fn d hd hP
  exact ⟨d', hd', hp, fun roots env h Q hAd hQ hE => hr roots env h Q (hA _ _ _ _ _ hAd) hQ hE⟩

theorem ModRefines.toOn {P : String → Prop} {ext : ExtOracle} {Adm : DeclAdmitted} {m m' : Module}
    (hR : ModRefines ext Adm m m') : ModRefinesOn P ext Adm m m' :=
  fun fn d hd _ => hR fn d hd

/-! ## The composed theorem -/

/-- The admission: the ownership admission and the unboxing admission (which implies the
    folding and peephole admissions). -/
def pipeOwnAdm : DeclAdmitted := fun fn ps roots env h => callAdm fn ps roots env h ∧ UnboxSim.unboxAdm fn ps roots env h

/-- **The checked fragment of the composed theorem**, one condition per stage, each on the
    module that stage receives. -/
def pipeOwnOK (extSig : Sig) (m : Module) (S : List String) : Bool :=
  decide (NamesNodup m) && ownClosed extSig m S && decide (ReuseFree (inlineModule m)) &&
    ownClosed extSig (UnboxScalarTuple.runModule (InlineCases.runModule m)) S

/-- **End-to-end per-declaration refinement of the default pipeline on the ownership fragment.** -/
theorem optimizeModule_modRefinesOn_own {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String)
    (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m)) (hN : ∀ m, ExtNorm (progOf ext m))
    (hE : ExtOwnSig extSig ext) (hD : ∀ m, ExternDet (progOf ext m))
    (hC : pipeOwnOK extSig m S = true) :
    ModRefinesOn (· ∈ S) ext pipeOwnAdm m (optimizeModule m).1 := by
  simp only [pipeOwnOK, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨hNd, hS1⟩, hRF⟩, hS2⟩ := hC
  rw [optimizeModule_fst, runModule_eq_fold]
  have h1 := ModRefinesOn.mono_adm (A' := pipeOwnAdm) (fun _ _ _ _ _ hA => hA.1)
    (inline_modRefinesOn_own (ext := ext) S hNd (extOwn_of_sig hE m) (extSelf_of (hX 0 m) (hD m)) hS1)
  have h2 : ModRefinesOn (· ∈ S) ext pipeOwnAdm (inlineModule m) (foldModule (inlineModule m)) :=
    ModRefinesOn.mono_adm (fun _ _ _ _ _ hA => ⟨hA.2.2.2.2.1, hA.2.2.2.2.2⟩)
      (ModRefines.toOn (fold_modRefinesR hN _ hRF))
  rw [runModule_eq_fold] at hS2
  have h3 : ModRefinesOn (· ∈ S) ext pipeOwnAdm (foldModule (inlineModule m))
      (UnboxScalarTuple.runModule (foldModule (inlineModule m))) :=
    ModRefinesOn.mono_adm (fun _ _ _ _ _ hA => hA.2)
      (ModRefines.toOn ((UnboxSim.unbox_passSound hX hN _ trivial).2))
  have h4 := ModRefinesOn.mono_adm (A' := pipeOwnAdm) (fun _ _ _ _ _ hA => hA.1)
    (perceus_modRefinesOn_of_ownClosed (ext := ext) _ S (hX 0 _) (extOwn_of_sig hE _) hS2)
  have h5 : ModRefinesOn (· ∈ S) ext pipeOwnAdm _ _ :=
    ModRefinesOn.mono_adm (fun _ _ _ _ _ hA => unboxAdm_wpAdm hA.2)
      (ModRefines.toOn ((WordPeepholePass.wordPeephole_passSound hN
        (PerceusReuse.runModule (UnboxScalarTuple.runModule (foldModule (inlineModule m)))) trivial).2))
  exact ModRefinesOn.trans (ModRefinesOn.trans h1 h2) (ModRefinesOn.trans h3 (ModRefinesOn.trans h4 h5))

/-! ## Non-vacuity -/

/-- `inlWitModule` (`main x := f x`, `f x := dec x; ctor0`) is in the checked fragment. -/
theorem pipeOwnOK_wit (extSig : Sig) : pipeOwnOK extSig inlWitModule ["main", "f"] = true := rfl

/-- On `inlWitModule` the pipeline inlines `f` into `main`, and Perceus then fuses `dec; alloc`
    into `reuse` in both declarations. -/
theorem optimizeModule_wit_body : (optimizeModule inlWitModule).1.decls.map (·.body) =
    [.reuse 1 0 0 [] [] (.ret 1),
     .letOp 3 .obj .copy [0] (.reuse 4 3 0 [] [] (.letOp 1 .obj .copy [4] (.ret 1)))] := by
  rw [← optimizeModuleCore_eq]; rfl

/-- **Non-vacuity of `optimizeModule_modRefinesOn_own`**: both declarations of `inlWitModule`
    are covered, through inlining and Perceus fusion. -/
theorem optimizeModule_modRefinesOn_wit (extSig : Sig) :
    ModRefinesOn (· ∈ ["main", "f"]) (fun _ _ _ _ => False) pipeOwnAdm inlWitModule
      (optimizeModule inlWitModule).1 :=
  optimizeModule_modRefinesOn_own _ UnboxSim.extRename_false WordPeepholePass.extNorm_false
    (fun _ _ _ _ _ hF _ => hF.elim) (fun _ _ _ _ _ _ hF _ => hF.elim) (pipeOwnOK_wit extSig)

end LeanNative.Proofs.Passes.InlOwn
