import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.ValNorm

/-!
# UnboxScalarTuple: dead-tuple elimination needs an address-oblivious oracle
(`LeanNative.Proofs.Passes.UnboxDeadTupleReject`)

`UnboxScalarTuple` deletes a non-escaping `alloc t …` whose only consumer is `rcDec t 1`.
The reference still allocates (and frees) the cell, so it moves `Heap.nextAddr` one step
further than the optimized program does. Every later allocation then gets a different address.
No primitive reads an address, and `ObsEquiv` ignores addresses, but an external oracle receives
`Val.ptr a` and may depend on `a`.

`unbox_not_passSound_addrExt` turns this into a proven rejection. For the oracle `addrExt`,
which answers only for the argument `.ptr 1`, `UnboxScalarTuple.runModule` is **not**
`PassSound`, even when admission requires normalized words and `addrExt` satisfies `ExtNorm`.
So a `PassSound` theorem for this pass must either assume an address-oblivious oracle or
exclude the elimination from its fragment.

Smallest counterexample (`deadTupleModule`, one declaration `f ()`):

    alloc x1 := ctor0 [] []; dec x1; alloc x2 := ctor0 [] []; x3 := g(x2); ret x3

On the empty heap the reference passes `.ptr 1` to `g`. The optimized code (the first
allocation is eliminated) passes `.ptr 0`, and `addrExt` gives no outcome for it.
-/

namespace LeanNative.Proofs.Passes.UnboxDeadTupleReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.ModRefines

/-- Body of the counterexample declaration. -/
def deadTupleCode : Code :=
  .alloc 1 0 [] [] (.rcDec 1 1 (.alloc 2 0 [] [] (.call 3 .obj "g" [2] (.ret 3))))

/-- The counterexample declaration `f ()`. -/
def deadTupleDecl : Decl := { name := "f", params := [], retTy := .obj, body := deadTupleCode }

/-- The counterexample module. -/
def deadTupleModule : Module := { moduleName := "deadTuple", decls := [deadTupleDecl] }

/-- An oracle for `g` that answers `.unit` only when its argument is the address `1`. -/
def addrExt : ExtOracle := fun _ args h Q => args = [.ptr 1] ∧ Q .unit h

/-- `addrExt` returns normalized results: this is the `ExtNorm` condition of `ValNormPost`,
    stated for the oracle, so normalization does not exclude it. -/
theorem addrExt_normalizing (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop)
    (hE : addrExt fn args h Q) (hH : HeapNorm h) :
    addrExt fn args h (fun v h' => Q v h' ∧ ValNorm v ∧ HeapNorm h') :=
  ⟨hE.1, hE.2, trivial, hH⟩

/-- The pass deletes the first (dead) allocation and keeps the second. -/
theorem unbox_deadTuple :
    unboxCode {} deadTupleCode = .alloc 2 0 [] [] (.call 3 .obj "g" [2] (.ret 3)) := by
  rfl

/-- **Proven rejection.** Under the address-reading oracle `addrExt`, `UnboxScalarTuple` is not
    `PassSound`, even when admission requires normalized words. -/
theorem unbox_not_passSound_addrExt :
    ¬ PassSound addrExt (fun _ _ _ env h => EnvNorm env ∧ HeapNorm h) (fun _ => True)
      LeanNative.Transform.UnboxScalarTuple.runModule := by
  intro hP
  obtain ⟨-, hR⟩ := hP deadTupleModule trivial
  obtain ⟨d', hd', -, hRef⟩ := hR "f" _ rfl
  have hd'eq : d' = runDecl deadTupleDecl := by
    have : (runModule deadTupleModule).decls.find? (·.name == "f") = some (runDecl deadTupleDecl) :=
      rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf addrExt deadTupleModule) [] [] {} deadTupleCode (fun _ _ => True) := by
    refine .alloc rfl rfl rfl ?_
    refine .rcDec (h' := { cells := [], nextAddr := 1 }) rfl
      (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell,
        Heap.writeCell]) ?_
    refine .alloc rfl rfl rfl ?_
    refine .callExtern (Qmid := fun v _ => v = .unit) rfl rfl ⟨by decide, rfl⟩ ?_
    intro _ _ hv
    subst hv
    exact .ret rfl rfl trivial
  have hOpt := hRef [] [] {} _ ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    (fun _ _ _ _ _ _ => trivial) hE
  have hbody : (runDecl deadTupleDecl).body = unboxCode {} deadTupleCode := rfl
  rw [hbody, unbox_deadTuple] at hOpt
  cases hOpt with
  | alloc hO hS hA hk =>
    cases hO; cases hS; cases hA
    cases hk with
    | callInternal _ hF => cases hF
    | callExtern hargs _ hX =>
      cases hargs
      exact absurd hX.1 (by decide)

end LeanNative.Proofs.Passes.UnboxDeadTupleReject
