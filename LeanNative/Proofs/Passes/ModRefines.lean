import LeanNative.Transform.Pipeline
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-!
# Module-level refinement for whole-module passes (`LeanNative.Proofs.Passes.ModRefines`)

`RefinesOn` (`Semantics/Equiv.lean`) relates two code bodies. A pass rewrites every
declaration of a module, and `OmniEval.callInternal` resolves callees by `List.find?` on the
program's declarations, so a pass theorem has to talk about the whole module. This file gives:

* `ModRefines ext Adm mRef mOpt`: every declaration that a call can reach in `mRef`
  (the `find?` hit for its name) has a same-named declaration in `mOpt`, with the same
  parameters, whose body refines it under the two whole-program environments;
* `ModRefines.refl`, `ModRefines.trans`;
* `ModRefines.foldl` and `optimizeModuleCore_refines_of_passes`: if each of the four default
  passes is `PassSound`, then `optimizeModuleCore` (equal to `(optimizeModule m).1`) refines
  its input. The four `PassSound` facts are the open Track A obligations;
* `retLitMutant_not_modRefines`: a module that changes a returned literal is rejected
  (the relation is not vacuous).
-/

namespace LeanNative.Proofs.Passes.ModRefines

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform

/-- Admission of a call configuration, indexed by the callee's name and parameters
    (both are preserved by every default pass, so the index survives composition). -/
abbrev DeclAdmitted := String → List Param → List Addr → VarEnv → Heap → Prop

/-- External-call oracle shared by the reference and the optimized program. -/
abbrev ExtOracle := String → List Val → Heap → (Val → Heap → Prop) → Prop

/-- The whole-program environment of module `m` under oracle `ext`. -/
def progOf (ext : ExtOracle) (m : Module) : ProgEnv := { decls := m.decls, extCall := ext }

/-- Module-level refinement: for every name `fn` that `OmniEval.callInternal` resolves in
    `mRef` to `d`, it resolves in `mOpt` to some `d'` with the same parameters whose body
    refines `d.body` on configurations admitted by `Adm fn d.params`. -/
def ModRefines (ext : ExtOracle) (Adm : DeclAdmitted) (mRef mOpt : Module) : Prop :=
  ∀ fn d, mRef.decls.find? (·.name == fn) = some d →
    ∃ d', mOpt.decls.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
      RefinesOn (progOf ext mRef) (progOf ext mOpt) (Adm fn d.params) d.body d'.body

theorem ModRefines.refl (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefines ext Adm m m :=
  fun _ d hd => ⟨d, hd, rfl, RefinesOn.refl _ _ _⟩

theorem ModRefines.trans {ext : ExtOracle} {Adm : DeclAdmitted} {m1 m2 m3 : Module}
    (h12 : ModRefines ext Adm m1 m2) (h23 : ModRefines ext Adm m2 m3) :
    ModRefines ext Adm m1 m3 := by
  intro fn d hd
  obtain ⟨d2, hd2, hp2, hr12⟩ := h12 fn d hd
  obtain ⟨d3, hd3, hp3, hr23⟩ := h23 fn d2 hd2
  rw [hp2] at hr23
  exact ⟨d3, hd3, hp3.trans hp2, RefinesOn.trans hr12 hr23⟩

/-- A module transformation is sound on modules satisfying `WF` when it preserves `WF`
    and refines every module it is applied to. -/
def PassSound (ext : ExtOracle) (Adm : DeclAdmitted) (WF : Module → Prop)
    (pass : Module → Module) : Prop :=
  ∀ m, WF m → WF (pass m) ∧ ModRefines ext Adm m (pass m)

/-- Sequential composition of sound passes is sound (the shape of `optimizeModuleCore`). -/
theorem ModRefines.foldl {ext : ExtOracle} {Adm : DeclAdmitted} {WF : Module → Prop} :
    ∀ (passes : List LNIRPass), (∀ p ∈ passes, PassSound ext Adm WF p.runModule) →
      ∀ m, WF m → WF (passes.foldl (fun cur p => p.runModule cur) m) ∧
        ModRefines ext Adm m (passes.foldl (fun cur p => p.runModule cur) m)
  | [], _, m, hm => ⟨hm, ModRefines.refl ext Adm m⟩
  | p :: ps, hP, m, hm => by
    obtain ⟨hwf1, hr1⟩ := hP p (List.mem_cons_self ..) m hm
    obtain ⟨hwf2, hr2⟩ := ModRefines.foldl ps
      (fun q hq => hP q (List.mem_cons_of_mem _ hq)) (p.runModule m) hwf1
    exact ⟨hwf2, ModRefines.trans hr1 hr2⟩

/-- **Track A composition (conditional).** If each of the four default passes is
    `PassSound` for a common `WF`, `ext`, `Adm`, then `(optimizeModule m).1` refines `m`. -/
theorem optimizeModuleCore_refines_of_passes {ext : ExtOracle} {Adm : DeclAdmitted}
    {WF : Module → Prop}
    (hInline : PassSound ext Adm WF InlineCases.runModule)
    (hUnbox : PassSound ext Adm WF UnboxScalarTuple.runModule)
    (hPerceus : PassSound ext Adm WF PerceusReuse.runModule)
    (hPeep : PassSound ext Adm WF WordPeephole.runModule)
    (m : Module) (hm : WF m) :
    ModRefines ext Adm m (optimizeModule m).1 := by
  rw [← optimizeModuleCore_eq]
  refine (ModRefines.foldl defaultPasses ?_ m hm).2
  intro p hp
  simp only [defaultPasses, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hInline
  · exact hUnbox
  · exact hPerceus
  · exact hPeep

/-! ## Non-vacuity: a literal-changing mutant is rejected -/

/-- `f () := ret (lit w)`. -/
def retLitDecl (w : BitVec 64) : Decl :=
  { name := "f", params := [], retTy := .scalar .i64,
    body := .letLit 0 (.scalar .i64) (.word .i64 w) (.ret 0) }

def retLitModule (w : BitVec 64) : Module :=
  { moduleName := "M", decls := [retLitDecl w] }

/-- Rewriting the returned literal `1` into `2` is not a module refinement, even with every
    configuration admitted and no external calls. -/
theorem retLitMutant_not_modRefines :
    ¬ ModRefines (fun _ _ _ _ => False) (fun _ _ _ _ _ => True)
      (retLitModule 1#64) (retLitModule 2#64) := by
  intro hR
  obtain ⟨d', hd', -, hr⟩ := hR "f" (retLitDecl 1#64) rfl
  simp only [retLitModule, retLitDecl, List.find?, beq_self_eq_true, Option.some.injEq] at hd'
  subst hd'
  have hRef : OmniEval (progOf (fun _ _ _ _ => False) (retLitModule 1#64)) [] [] {}
      (retLitDecl 1#64).body (fun v _ => v = .word .i64 1#64) :=
    .letLit (.ret rfl rfl rfl)
  have hOpt := hr [] [] {} _ trivial (AiPccJoinProofs.obsClosed_word 1#64) hRef
  cases hOpt with
  | letLit hk =>
    cases hk with
    | ret hx _ hQ =>
      simp only [VarEnv.bind, VarEnv.lookup?, evalLit, List.filter, List.find?] at hx
      cases hx
      exact absurd hQ (by decide)

end LeanNative.Proofs.Passes.ModRefines
