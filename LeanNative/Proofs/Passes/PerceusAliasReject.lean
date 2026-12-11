import LeanNative.Proofs.Passes.PerceusFrag
import LeanNative.Proofs.Passes.PerceusReuseReject

/-!
# "The code after a fused `rcDec` never reads `slot`" is not enough
(`LeanNative.Proofs.Passes.PerceusAliasReject`)

`SlotUnread` (`PerceusFrag`) asks that, at every fused site, the code after the `rcDec` never
mentions `slot`. That does not make reuse fusion sound: a second variable can hold the same
pointer. In the reference the cell is freed, so the alias dangles; in the optimized program the
alias points to the new, reused cell. The address-insensitive oracle `liveExt` (from
`PerceusReuseReject`) tells the two apart.

Smallest counterexample (`aliasModule`, one declaration `f (x0 x1 : obj)`):

    dec x0; alloc x2 := ctor0 [] []; x3 := live(x1); ret x3

From `x0 ↦ ptr 0`, `x1 ↦ ptr 0` and the heap `{0 ↦ ctor0, rc 1}`, the reference returns `imm 0`
and the optimized code returns `imm 1`. The module satisfies `SlotUnread` (`aliasModule_slotUnread`)
but `PerceusReuse.runModule` does not refine it (`perceus_not_modRefines_slotUnread`), so
`PerceusReuse.runModule` is not `PassSound` on `SlotUnread` modules
(`perceus_not_passSound_slotUnread`). Aliasing through parameters is not syntactically
decidable, so the sound fragment is `FusionFree` (no site fuses).
-/

namespace LeanNative.Proofs.Passes.PerceusAliasReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusReuseReject

/-- Body of the counterexample: `slot = x0` is never read after the fused `rcDec`, `x1` aliases it. -/
def aliasCode : Code :=
  .rcDec 0 1 (.alloc 2 0 [] [] (.call 3 .obj "live" [1] (.ret 3)))

/-- The counterexample declaration `f (x0 x1 : obj)`. -/
def aliasDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }], retTy := .obj,
    body := aliasCode }

/-- The counterexample module. -/
def aliasModule : Module := { moduleName := "alias", decls := [aliasDecl] }

/-- The module is in the requested fragment. -/
theorem aliasModule_slotUnread : SlotUnread aliasModule := by decide

/-- ... and its site does fuse, so it is outside `FusionFree`. -/
theorem aliasModule_not_fusionFree : ¬ FusionFree aliasModule := by decide

/-- The pass fuses `dec x0; alloc x2` into `reuse x2 x0`. -/
theorem perceus_alias_reuse :
    (runDecl aliasDecl).body = .reuse 2 0 0 [] [] (.call 3 .obj "live" [1] (.ret 3)) := by
  rfl

/-- The aliasing input environment. -/
def aliasEnv : VarEnv := [(0, .ptr 0), (1, .ptr 0)]

theorem strongAdm_alias : strongAdm "f" aliasDecl.params [] aliasEnv heap0 := by
  obtain ⟨hW, -, -, hN, hH⟩ := strongAdm_heap0
  refine ⟨hW, ?_, by simp, ?_, hH⟩
  · intro x a hx
    simp only [aliasEnv, VarEnv.lookup?, List.find?_cons, List.find?_nil] at hx
    by_cases h0 : (0 == x) = true
    · simp [h0] at hx; subst hx; decide
    · by_cases h1 : (1 == x) = true
      · simp [h0, h1] at hx; subst hx; decide
      · simp [h0, h1] at hx
  · intro p hp; simp [aliasEnv] at hp; rcases hp with rfl | rfl <;> trivial

/-- **Proven rejection of the requested fragment.** `aliasModule` satisfies `SlotUnread`, yet
    `PerceusReuse.runModule` does not refine it under the address-insensitive, normalizing oracle
    `liveExt` and the strong admission. -/
theorem perceus_not_modRefines_slotUnread :
    SlotUnread aliasModule ∧ ¬ ModRefines liveExt strongAdm aliasModule (runModule aliasModule) := by
  refine ⟨aliasModule_slotUnread, fun hR => ?_⟩
  obtain ⟨d', hd', -, hRef⟩ := hR "f" _ rfl
  have hd'eq : d' = runDecl aliasDecl := by
    have : (runModule aliasModule).decls.find? (·.name == "f") = some (runDecl aliasDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf liveExt aliasModule) aliasEnv [] heap0 aliasCode retZero := by
    refine .rcDec (h' := { cells := [], nextAddr := 1 }) rfl
      (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, heap0]) ?_
    refine .alloc rfl rfl rfl ?_
    refine .callExtern (Qmid := fun v _ => v = .imm 0) rfl rfl ⟨0, rfl, by decide⟩ ?_
    intro _ _ hv
    subst hv
    exact .ret rfl rfl (by simp [retZero, denote, denoteAux])
  have hOpt := hRef [] _ heap0 retZero strongAdm_alias retZero_obsClosed hE
  rw [perceus_alias_reuse] at hOpt
  cases hOpt with
  | reuse hsl hO hS hA hk =>
    cases hsl; cases hO; cases hS
    simp [heapReuse, heap0, Heap.lookup?, heapRcDecList, Heap.eraseCell, Heap.writeCell] at hA
    obtain ⟨rfl, rfl⟩ := hA
    cases hk with
    | callInternal _ hF => cases hF
    | callExtern hargs _ hX hk2 =>
      cases hargs
      obtain ⟨a, ha, hq⟩ := hX
      cases ha
      have hret := hk2 _ _ hq
      cases hret with
      | ret hl _ hQ =>
        cases hl
        simp [retZero, denote, denoteAux, Heap.isLive, Heap.lookup?] at hQ

/-- Hence `PerceusReuse.runModule` is not `PassSound` on `SlotUnread` modules. -/
theorem perceus_not_passSound_slotUnread :
    ¬ PassSound liveExt strongAdm SlotUnread LeanNative.Transform.PerceusReuse.runModule :=
  fun hP => perceus_not_modRefines_slotUnread.2 (hP aliasModule aliasModule_slotUnread).2

end LeanNative.Proofs.Passes.PerceusAliasReject
