import LeanNative.Proofs.Passes.InlComp
import LeanNative.Proofs.Passes.InlOwnSelfReject

/-!
# `ReuseFree` is needed by `fold_modRefinesR` (`InlFoldReuseReject`)

`fold_modRefinesR` assumes only a normalizing oracle (`ExtNorm`). `extSelfBad` (#143) is
normalizing and can return a live cell at `nextAddr` without bumping it. Then:

    main () := x0 := e(); x1 := reuse x0 in ctor1; x2 := ctor0;
               cases x1 [ctor0 => ret (imm 0) | ctor1 => ret (imm 1)]

The `reuse` rewrites the cell at `0` in place (tag 1), and `foldCasesCode` records `x1 ↦ ctor1`.
The `alloc` writes address `nextAddr = 0` again (tag 0), so the reference takes the `ctor0`
branch and returns `imm 0`, while the folded code returns `imm 1`.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlineFold (foldModule foldDecl foldAdm)
open LeanNative.Proofs.Passes.InlFoldRc (ReuseFree reuseFreeCode)
open LeanNative.Proofs.Passes.PerceusReuseReject (retZero retZero_obsClosed)

theorem extNorm_selfBad (m : Module) : ExtNorm (progOf extSelfBad m) := by
  intro fn args h Q hx _ hH
  rcases hx with ⟨h1, h2, hq⟩ | ⟨hn, hq⟩
  · exact .inl ⟨h1, h2, hq, trivial, writeCell_norm hH (fun _ h => by simp at h)⟩
  · exact .inr ⟨hn, hq, trivial, hH⟩

def reuseMainDecl : Decl :=
  { name := "main", params := [], retTy := .obj,
    body := .call 0 .obj "e" [] (.reuse 1 0 1 [] [] (.alloc 2 0 [] []
      (.cases 1 [.ctorAlt 0 [] [] (.letLit 3 .obj (.imm 0) (.ret 3)),
        .ctorAlt 1 [] [] (.letLit 3 .obj (.imm 1) (.ret 3))] none))) }

def reuseModule : Module := { moduleName := "reuseFold", decls := [reuseMainDecl] }

theorem reuseModule_not_reuseFree : ¬ ReuseFree reuseModule := by decide

/-- Folding resolves the `cases` from the stale fact `x1 ↦ ctor1`. -/
theorem reuseModule_fold_body : (foldDecl reuseMainDecl).body =
    .call 0 .obj "e" [] (.reuse 1 0 1 [] [] (.alloc 2 0 [] [] (.letLit 3 .obj (.imm 1) (.ret 3)))) := rfl

/-- **Rejection**: without `ReuseFree`, `cases` folding does not refine its input under a
    normalizing oracle. -/
theorem fold_not_modRefines_reuse :
    ¬ ModRefines extSelfBad foldAdm reuseModule (foldModule reuseModule) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "main" reuseMainDecl rfl
  have hd'eq : d' = foldDecl reuseMainDecl := by
    have : (foldModule reuseModule).decls.find? (·.name == "main") = some (foldDecl reuseMainDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf extSelfBad reuseModule) [] [] {} reuseMainDecl.body retZero := by
    refine .callExtern (Qmid := fun v h => v = .ptr 0 ∧ h = cellAt {}) rfl rfl
      (.inl ⟨rfl, liveBelow_empty, rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .reuse (h' := { cells := [(0, { rc := 1, tag := 1, objs := [], scalars := [] })], nextAddr := 0 })
      (v := .ptr 0) rfl rfl rfl
      (by simp [heapReuse, cellAt, Heap.writeCell, Heap.lookup?, Heap.eraseCell, heapRcDecList]) ?_
    refine .alloc (h' := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 1 })
      (v := .ptr 0) rfl rfl (by simp [heapAlloc, Heap.writeCell]) ?_
    refine .cases rfl rfl ?_
    exact .letLit (.ret rfl rfl (by simp [retZero, denote, denoteAux, evalLit]))
  have hOpt := hRef [] [] {} retZero ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ retZero_obsClosed hE
  rw [reuseModule_fold_body] at hOpt
  cases hOpt with
  | callExtern hargs _ hx hk =>
    cases hargs
    rcases hx with ⟨-, -, hq⟩ | ⟨hn, -⟩
    · have hk1 := hk _ _ hq
      cases hk1 with
      | reuse hsl hob hsc hR hk2 =>
        cases hsl; cases hob; cases hsc
        simp [heapReuse, cellAt, Heap.writeCell, Heap.lookup?, Heap.eraseCell, heapRcDecList] at hR
        obtain ⟨rfl, rfl⟩ := hR
        cases hk2 with
        | alloc hob2 hsc2 hal hk3 =>
          cases hob2; cases hsc2
          simp [heapAlloc, Heap.writeCell] at hal
          obtain ⟨rfl, rfl⟩ := hal
          cases hk3 with
          | letLit hk4 =>
            cases hk4 with
            | ret hl _ hq2 =>
              cases hl
              simp [retZero, denote, denoteAux, evalLit] at hq2
    · exact hn ⟨rfl, liveBelow_empty⟩
  | callInternal _ hf =>
    rw [show (progOf extSelfBad (foldModule reuseModule)).decls.find? (·.name == "e") = none from rfl] at hf
    cases hf

end LeanNative.Proofs.Passes.InlOwn
