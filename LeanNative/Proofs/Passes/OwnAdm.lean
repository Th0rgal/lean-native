import LeanNative.Proofs.Passes.OwnHeap
import LeanNative.Proofs.Passes.PerceusAliasReject

/-!
# The ownership admission (`LeanNative.Proofs.Passes.OwnAdm`)

`ownAdm` strengthens `perceusAdm`: the entry heap is RC-faithful for the owned parameters plus
some caller credit `R` (`RcInv h (R ++ ownedVals ps env)`), the roots and the borrowed parameters
are reachable from `R`, scalar parameters hold no pointer, and object parameters hold a pointer or
an immediate (Perceus fuses on the static type, see `OwnReject.wordSlotModule`).

* #100 (`aliasModule`): its failing configuration, two owned parameters on one cell with
  `rc = 1`, is not admitted (`aliasCfg_not_ownAdm`).
* Non-vacuity: `x0 ↦ ptr 0` on a one-cell heap is admitted for one owned parameter
  (`ownParams_admitted`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines

/-- The values of the owned object parameters. -/
def ownedVals (ps : List Param) (env : VarEnv) : List Val :=
  ps.filterMap (fun p => if p.ty == .obj && !p.borrow then env.lookup? p.id else none)

/-- A value that may stand for an object: a pointer or an immediate. -/
def ObjShaped : Val → Prop
  | .ptr _ | .imm _ => True
  | _ => False

/-- **The ownership admission.** -/
def ownAdm : DeclAdmitted := fun _ ps roots env h =>
  HeapWF h ∧ (∀ x a, env.lookup? x = some (.ptr a) → a < h.nextAddr) ∧ (∀ r ∈ roots, r < h.nextAddr) ∧
  ∃ R, RcInv h (R ++ ownedVals ps env) ∧ (∀ r ∈ roots, Reach R h r) ∧
    (∀ p ∈ ps, (p.ty == .obj && p.borrow) = true → ∀ a, env.lookup? p.id = some (.ptr a) → Reach R h a) ∧
    (∀ p ∈ ps, (p.ty != .obj) = true → ∀ a, env.lookup? p.id ≠ some (.ptr a)) ∧
    (∀ p ∈ ps, (p.ty == .obj) = true → ∀ v, env.lookup? p.id = some v → ObjShaped v)

/-- **#100 is outside the fragment.** Its failing configuration (both parameters `ptr 0`, one cell
    with `rc = 1`) is not admitted: two owned tokens need `rc ≥ 2`. -/
theorem aliasCfg_not_ownAdm :
    ¬ ownAdm "f" PerceusAliasReject.aliasDecl.params [] PerceusAliasReject.aliasEnv
      PerceusReuseReject.heap0 := by
  rintro ⟨-, -, -, R, hI, -⟩
  have hC := hI.2.2 0
  have h1 : ownedVals PerceusAliasReject.aliasDecl.params PerceusAliasReject.aliasEnv =
      [.ptr 0, .ptr 0] := rfl
  have h2 : rcOf PerceusReuseReject.heap0 0 = 1 := rfl
  rw [h1, h2, pc_append] at hC
  simp only [pc, ↓reduceIte] at hC
  omega

/-- One owned object parameter. -/
def ownParams : List Param := [{ id := 0, ty := .obj }]

/-- The configuration `x0 ↦ ptr 0` with one cell of `rc 1` is admitted. -/
theorem ownParams_admitted :
    ownAdm "f" ownParams [] [(0, .ptr 0)] PerceusReuseReject.heap0 := by
  refine ⟨PerceusReuseReject.strongAdm_heap0.1, ?_, by simp, [], ?_, by simp, ?_, ?_, ?_⟩
  · intro x a hx
    simp only [VarEnv.lookup?, List.find?_cons, List.find?_nil] at hx
    by_cases h0 : (0 == x) = true
    · simp [h0] at hx; subst hx; decide
    · simp [h0] at hx
  · refine ⟨PerceusReuseReject.strongAdm_heap0.1.1, PerceusReuseReject.strongAdm_heap0.1.2.1, fun a => ?_⟩
    by_cases h : a = 0
    · subst h; decide
    · have : rcOf PerceusReuseReject.heap0 a = 0 := by
        simp [rcOf, Heap.lookup?, PerceusReuseReject.heap0, List.find?, Ne.symm h]
      have hv : ownedVals ownParams [(0, .ptr 0)] = [.ptr 0] := rfl
      have hp : pc a ([] ++ ownedVals ownParams [(0, .ptr 0)]) = 0 := by
        rw [hv]; simp [pc, Ne.symm h]
      have hr : refs PerceusReuseReject.heap0 a = 0 := rfl
      omega
  · intro p hp; simp [ownParams] at hp; subst hp; simp
  · intro p hp; simp [ownParams] at hp; subst hp; intro e; exact absurd e (by decide)
  · intro p hp _ v hv; simp [ownParams] at hp; subst hp
    have e : some (Val.ptr 0) = some v := hv
    cases e; trivial

end LeanNative.Proofs.Passes.Own
