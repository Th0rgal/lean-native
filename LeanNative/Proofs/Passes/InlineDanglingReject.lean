import LeanNative.Proofs.Passes.PerceusReuseReject
import LeanNative.Transform.InlineCases

/-!
# Inlining is not sound once a pointer can dangle (`LeanNative.Proofs.Passes.InlineDanglingReject`)

`InlineCases` replaces `x := g(args)` by `p_i' := copy a_i; body'` (the callee body with shifted
variables). `OmniEval.callInternal` passes arguments without any check, but `PrimOp.copy` is
stuck on a dangling pointer (`valWellFormed`). So when a call receives a pointer whose cell was
freed and the callee never reads that parameter, the reference returns and the inlined code is
stuck.

`inline_not_passSound_dangling` makes this a proven rejection, with no external oracle at all
and the strong admission of `PerceusReuseReject` (well-formed heap, live and bounded input
pointers, normalized words). The dangling pointer is created inside the program by `rcDec`.

Smallest counterexample (`inlModule`):

    f (x0 : obj) := dec x0; x1 := g(x0); ret x1
    g (y0 : obj) := y1 := imm 0; ret y1

From `x0 ↦ ptr 0` and `{0 ↦ ctor0, rc 1}`, the reference frees the cell, calls `g`, which ignores
its argument, and returns `imm 0`. The pass inlines `g` as `x3 := copy x0; x4 := imm 0;
x1 := copy x4; ret x1` (`inline_f_body`), and `copy x0` is stuck.

Consequence for the InlineCases proof plan: inlining needs either a fragment where no pointer
can dangle (no `rcDec`/`reuse`, live inputs, an oracle that keeps pointers live), or a
transform that does not `copy` its arguments. See `/workspace/trackA-plan.md` (InlineCases).
-/

namespace LeanNative.Proofs.Passes.InlineDanglingReject

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PerceusReuseReject

/-- The callee: ignores its argument and returns `imm 0`. -/
def gDecl : Decl :=
  { name := "g", params := [{ id := 0, ty := .obj }], retTy := .obj,
    body := .letLit 1 .obj (.imm 0) (.ret 1) }

/-- The caller: frees its argument, then passes it to `g`. -/
def fDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj,
    body := .rcDec 0 1 (.call 1 .obj "g" [0] (.ret 1)) }

/-- The counterexample module. -/
def inlModule : Module := { moduleName := "inl", decls := [fDecl, gDecl] }

/-- The pass inlines `g` into `f`, copying the (dangling) argument. -/
theorem inline_f_body :
    (runDecl inlModule.decls 3 fDecl).body =
      .rcDec 0 1 (.letOp 3 .obj .copy [0] (.letLit 4 .obj (.imm 0)
        (.letOp 1 .obj .copy [4] (.ret 1)))) := by
  rfl

/-- **Proven rejection.** Even without external calls and under the strong admission,
    `InlineCases.runModule` is not `PassSound`: inlining copies a dangling argument. -/
theorem inline_not_passSound_dangling :
    ¬ PassSound (fun _ _ _ _ => False) strongAdm (fun _ => True)
      LeanNative.Transform.InlineCases.runModule := by
  intro hP
  obtain ⟨-, hR⟩ := hP inlModule trivial
  obtain ⟨d', hd', -, hRef⟩ := hR "f" fDecl rfl
  have hd'eq : d' = runDecl inlModule.decls 3 fDecl := by
    have : (runModule inlModule).decls.find? (·.name == "f") =
        some (runDecl inlModule.decls 3 fDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf (fun _ _ _ _ => False) inlModule) [(0, .ptr 0)] [] heap0
      fDecl.body retZero := by
    refine .rcDec (h' := { cells := [], nextAddr := 1 }) rfl
      (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, heap0]) ?_
    refine .callInternal (d := gDecl) (Qmid := fun v _ => v = .imm 0) rfl rfl rfl ?_ ?_
    · exact .letLit (.ret rfl rfl rfl)
    · intro _ _ hv
      subst hv
      exact .ret rfl rfl (by simp [retZero, denote, denoteAux])
  have hOpt := hRef [] _ heap0 retZero strongAdm_heap0 retZero_obsClosed hE
  rw [inline_f_body] at hOpt
  cases hOpt with
  | rcDec hl hD hk =>
    cases hl
    simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, heap0] at hD
    subst hD
    cases hk with
    | letOp hargs hop _ =>
      cases hargs
      simp [evalPrimOp, valWellFormed, Heap.isLive, Heap.lookup?] at hop

end LeanNative.Proofs.Passes.InlineDanglingReject
