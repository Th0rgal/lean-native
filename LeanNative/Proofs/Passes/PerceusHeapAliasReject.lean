import LeanNative.Proofs.Passes.PerceusFrag
import LeanNative.Proofs.Passes.PerceusReuseReject

/-!
# Reuse fusion is unsound for every oracle once `slot` is stored in the heap
(`LeanNative.Proofs.Passes.PerceusHeapAliasReject`)

A heap cell can hold `slot`'s pointer without counting it: `alloc` stores its object arguments
without incrementing them. When the reference frees the cell, that field dangles; when the
optimized program reuses the cell in place, the field points to the new object. `ret` only checks
that the returned pointer itself is live, and the caller observes the whole value tree
(`observe`), so the two runs differ. No external call is involved, so **no hypothesis on the
oracle can make fusion sound**.

Smallest counterexample (`heapAliasModule`, one declaration `f ()` with no parameters):

    alloc x0 := ctor0 [] []; alloc x1 := ctor1 [x0] []; dec x0; alloc x2 := ctor0 [] []; ret x1

From the empty environment and the empty heap, the reference returns a cell whose field dangles
(`denote = none`); the optimized code returns `ctor1 [ctor0]`. The slot is allocated locally (so
no parameter aliasing is involved), the module satisfies `SlotUnread` (`slot` is never mentioned
after the fused `rcDec`), and the caller has no roots.

* `perceus_not_modRefines_heapAlias`: for **every** oracle `ext`,
  `¬ ModRefines ext strongAdm heapAliasModule (runModule heapAliasModule)`.
* `perceus_not_passSound_anyOracle`: for every oracle and every module predicate `WF` that admits
  `heapAliasModule`, `PerceusReuse.runModule` is not `PassSound`.
-/

namespace LeanNative.Proofs.Passes.PerceusHeapAliasReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusReuseReject

/-- Body of the counterexample: `x1`'s field aliases `slot = x0`. -/
def heapAliasCode : Code :=
  .alloc 0 0 [] [] (.alloc 1 1 [0] [] (.rcDec 0 1 (.alloc 2 0 [] [] (.ret 1))))

/-- The counterexample declaration `f (x0 : obj)`. -/
def heapAliasDecl : Decl :=
  { name := "f", params := [], retTy := .obj, body := heapAliasCode }

/-- The counterexample module. -/
def heapAliasModule : Module := { moduleName := "heapAlias", decls := [heapAliasDecl] }

theorem heapAliasModule_slotUnread : SlotUnread heapAliasModule := by decide

theorem heapAliasModule_not_fusionFree : ¬ FusionFree heapAliasModule := by decide

/-- The pass fuses `dec x0; alloc x2` into `reuse x2 x0`. -/
theorem perceus_heapAlias_reuse :
    (runDecl heapAliasDecl).body =
      .alloc 0 0 [] [] (.alloc 1 1 [0] [] (.reuse 2 0 0 [] [] (.ret 1))) := rfl

/-- The empty heap. -/
def heapE : Heap := { cells := [], nextAddr := 0 }

theorem strongAdm_empty : strongAdm "f" [] [] [] heapE := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by simp, ?_, ?_⟩
  · intro c hc; simp [heapE] at hc
  · simp [HeapRename.KeysNodup, heapE]
  · intro a ha; simp [Heap.isLive, Heap.lookup?, heapE] at ha
  · intro a o ho; simp [Heap.lookup?, heapE] at ho
  · intro x a hx; simp [VarEnv.lookup?] at hx
  · intro p hp; simp at hp
  · intro c hc; simp [heapE] at hc

/-- The caller observes a value whose tree is undefined (a dangling field). -/
def retNone : Val → Heap → Prop := fun v h => denote h v = none

theorem retNone_obsClosed : ObsClosed [] retNone := by
  intro v1 h1 v2 h2 hobs hq
  simp only [ObsEquiv, observe, List.map_nil, Prod.mk.injEq, and_true] at hobs
  simp only [retNone] at hq ⊢
  rw [← hobs, hq]

/-- **No oracle hypothesis rescues fusion.** For every oracle, `PerceusReuse.runModule` does not
    refine `heapAliasModule` under the strong admission, with no caller roots. -/
theorem perceus_not_modRefines_heapAlias (ext : ExtOracle) :
    ¬ ModRefines ext strongAdm heapAliasModule (runModule heapAliasModule) := by
  intro hR
  obtain ⟨d', hd', -, hRef⟩ := hR "f" _ rfl
  have hd'eq : d' = runDecl heapAliasDecl := by
    have : (runModule heapAliasModule).decls.find? (·.name == "f") = some (runDecl heapAliasDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf ext heapAliasModule) [] [] heapE heapAliasCode retNone := by
    refine .alloc rfl rfl rfl ?_
    refine .alloc rfl rfl rfl ?_
    refine .rcDec rfl (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell,
      heapE, Heap.writeCell]; rfl) ?_
    refine .alloc rfl rfl rfl ?_
    exact .ret rfl rfl (by simp [retNone, denote, denoteAux, denoteListAux, Heap.lookup?,
      Heap.writeCell, heapE])
  have hOpt := hRef [] _ heapE retNone strongAdm_empty retNone_obsClosed hE
  rw [perceus_heapAlias_reuse] at hOpt
  cases hOpt with
  | alloc hO0 hS0 hA0 hk0 =>
    cases hO0; cases hS0
    simp [heapAlloc, heapE, Heap.writeCell] at hA0
    obtain ⟨rfl, rfl⟩ := hA0
    cases hk0 with
    | alloc hO hS hA hk =>
    cases hO; cases hS
    simp [heapAlloc, valWellFormed, Heap.isLive, Heap.lookup?, Heap.writeCell] at hA
    obtain ⟨rfl, rfl⟩ := hA
    cases hk with
    | reuse hsl hO2 hS2 hA2 hk2 =>
      cases hsl; cases hO2; cases hS2
      simp [heapReuse, Heap.lookup?, heapRcDecList, Heap.eraseCell, Heap.writeCell] at hA2
      obtain ⟨rfl, rfl⟩ := hA2
      cases hk2 with
      | ret hl _ hQ =>
        cases hl
        simp [retNone, denote, denoteAux, denoteListAux, Heap.lookup?] at hQ

/-- Hence `PerceusReuse.runModule` is not `PassSound` for any oracle and any module predicate
    that admits `heapAliasModule` (for instance `SlotUnread`, or `fun _ => True`). -/
theorem perceus_not_passSound_anyOracle (ext : ExtOracle) (WF : Module → Prop)
    (hWF : WF heapAliasModule) :
    ¬ PassSound ext strongAdm WF LeanNative.Transform.PerceusReuse.runModule :=
  fun hP => perceus_not_modRefines_heapAlias ext (hP heapAliasModule hWF).2

end LeanNative.Proofs.Passes.PerceusHeapAliasReject
