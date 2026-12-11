import LeanNative.Proofs.Passes.InlOwnReject

/-!
# `ExtSelf` is needed on the ownership fragment (`InlOwnSelfReject`)

`extSelf` is an oracle that satisfies `ExtOwn` but not `ExtSelf`. Called with no arguments on a
heap whose live cells lie below `nextAddr`, it returns a fresh owned cell at `nextAddr` **without
bumping `nextAddr`**. Otherwise it returns `imm 0` and leaves the heap unchanged, like `extConst`.

    main () := x0 := e(); x1 := ctor0; dec x1; x2 := g(x0); ret x2
    g (y0 : obj) := y1 := e(y0); ret y1

The `alloc` reuses address `nextAddr`, so `x0` and `x1` alias one cell with `rc = 1`. `dec x1`
frees it and `x0` dangles. The reference passes `x0` to `g` unchecked, and `g` hands it to the
oracle, so `main` returns `imm 0`. The inlined `main` starts the spliced body with `copy x0`,
which is stuck. The module is `NamesNodup` and `ownClosed`, so `inline_modRefinesOn_own` fails
once `ExtSelf` is dropped.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlineFold (inlineModule inlineDecl)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup)
open LeanNative.Proofs.Passes.PerceusReuseReject (retZero retZero_obsClosed)

/-- Every live cell lies below `nextAddr`. -/
def LiveBelow (h : Heap) : Prop := ∀ a, h.isLive a = true → a < h.nextAddr

/-- A fresh cell written at `nextAddr`, with `nextAddr` left unchanged. -/
def cellAt (h : Heap) : Heap := h.writeCell h.nextAddr { rc := 1, tag := 0, objs := [], scalars := [] }

/-- The counterexample oracle. -/
def extSelfBad : ExtOracle := fun _ args h Q =>
  (args = [] ∧ LiveBelow h ∧ Q (.ptr h.nextAddr) (cellAt h)) ∨ (¬ (args = [] ∧ LiveBelow h) ∧ Q (.imm 0) h)

/-- Every extern takes owned objects and returns an owned object. -/
def selfSig : Sig := fun _ n => (List.replicate n { id := 0, ty := .obj }, false)

theorem extOwnSig_selfBad : ExtOwnSig selfSig extSelfBad := by
  intro fn args h Q R hx hC
  rcases hx with ⟨rfl, hL, hq⟩ | ⟨hn, hq⟩
  · refine .inl ⟨rfl, hL, hq, ?_⟩
    have hA : heapAlloc h 0 [] [] = some (.ptr h.nextAddr, { cellAt h with nextAddr := h.nextAddr + 1 }) := by
      simp [heapAlloc, cellAt, Heap.writeCell]
    have hI0 : RcInv h ([] ++ R) := by
      have := hC.2.1
      simp only [selfSig, List.length_nil, List.replicate_zero] at this
      simpa [ownedArgs] using this
    obtain ⟨hI, hP, -, -⟩ := rcInv_alloc hI0 hL hA
    have hS := heapShaped_alloc hC.2.2.1 (fun _ h => absurd h List.not_mem_nil) hA
    refine ⟨rcInv_sub hI (fun a => by simp only [pc_append, pc]; omega), hP, hS,
      fun e => Bool.noConfusion e, fun _ => trivial⟩
  · have := extOwnSig_const selfSig fn args h Q R hq hC
    exact .inr ⟨hn, this⟩

def gSelfDecl : Decl :=
  { name := "g", params := [{ id := 0, ty := .obj }], retTy := .obj, body := .call 1 .obj "e" [0] (.ret 1) }

def mainSelfDecl : Decl :=
  { name := "main", params := [], retTy := .obj,
    body := .call 0 .obj "e" [] (.alloc 1 0 [] [] (.rcDec 1 1 (.call 2 .obj "g" [0] (.ret 2)))) }

def selfModule : Module := { moduleName := "selfBad", decls := [mainSelfDecl, gSelfDecl] }

theorem selfModule_namesNodup : NamesNodup selfModule := by decide

theorem selfModule_ownClosed : ownClosed selfSig selfModule ["main", "g"] = true := rfl

theorem selfModule_extOwn : ExtOwn (sigOf selfSig selfModule) (progOf extSelfBad selfModule) :=
  extOwn_of_sig extOwnSig_selfBad _

theorem selfModule_main_body : (inlineDecl selfModule.decls mainSelfDecl).body =
    .call 0 .obj "e" [] (.alloc 1 0 [] [] (.rcDec 1 1 (.letOp 4 .obj .copy [0]
      (.call 5 .obj "e" [4] (.letOp 2 .obj .copy [5] (.ret 2)))))) := rfl

theorem liveBelow_empty : LiveBelow ({} : Heap) := fun a ha => by simp [Heap.isLive, Heap.lookup?] at ha

theorem hself_empty : HSelf ({} : Heap) := heapRel_zero (heapRel_init callAdm_empty.1.1)

/-- The oracle breaks `ExtSelf`: from the empty heap, its only outcome is a live cell at `nextAddr`. -/
theorem not_extSelf_selfBad : ¬ ExtSelf (progOf extSelfBad selfModule) := by
  intro hS
  obtain ⟨Qy, hy, hQ⟩ := hS "e" [] {} (fun _ _ => True) (.inl ⟨rfl, liveBelow_empty, trivial⟩)
    hself_empty (fun _ h => absurd h List.not_mem_nil)
  rcases hy with ⟨-, -, hq⟩ | ⟨hn, -⟩
  · have H := (hQ _ _ hq).2
    obtain ⟨b, hb⟩ := H.2.2.2.2.2.1 0 (by simp [cellAt, Heap.isLive, Heap.lookup?, Heap.writeCell])
    simp [idBelow, cellAt, Heap.writeCell] at hb
  · exact hn ⟨rfl, liveBelow_empty⟩

/-- **Rejection**: with an `ExtOwn` oracle that breaks `ExtSelf`, the conclusion of
    `inline_modRefinesOn_own` fails on a `NamesNodup`, `ownClosed` module. -/
theorem inline_not_modRefinesOn_selfBad :
    ¬ ModRefinesOn (· ∈ ["main", "g"]) extSelfBad callAdm selfModule (inlineModule selfModule) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "main" mainSelfDecl rfl (by simp)
  have hd'eq : d' = inlineDecl selfModule.decls mainSelfDecl := by
    have : (inlineModule selfModule).decls.find? (·.name == "main") =
        some (inlineDecl selfModule.decls mainSelfDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf extSelfBad selfModule) [] [] {} mainSelfDecl.body retZero := by
    refine .callExtern (Qmid := fun v h => v = .ptr 0 ∧ h = cellAt {}) rfl rfl
      (.inl ⟨rfl, liveBelow_empty, rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .alloc rfl rfl rfl ?_
    refine .rcDec (h' := { cells := [], nextAddr := 1 }) rfl
      (by simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell, cellAt]) ?_
    refine .callInternal (d := gSelfDecl) (Qmid := fun v _ => v = .imm 0) rfl rfl rfl ?_ ?_
    · refine .callExtern (Qmid := fun v h => v = .imm 0 ∧ h = { cells := [], nextAddr := 1 }) rfl rfl
        (.inr ⟨fun h => List.cons_ne_nil _ _ h.1, rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact .ret rfl rfl rfl
    · intro _ _ hv
      subst hv
      exact .ret rfl rfl (by simp [retZero, denote, denoteAux])
  have hOpt := hRef [] [] {} retZero callAdm_empty retZero_obsClosed hE
  rw [selfModule_main_body] at hOpt
  cases hOpt with
  | callExtern hargs _ hx hk =>
    cases hargs
    rcases hx with ⟨-, -, hq⟩ | ⟨hn, -⟩
    · have hk1 := hk _ _ hq
      cases hk1 with
      | alloc hob hsc hal hk2 =>
        cases hob; cases hsc
        simp [heapAlloc, cellAt, Heap.writeCell] at hal
        obtain ⟨rfl, rfl⟩ := hal
        cases hk2 with
        | rcDec hl hD hk3 =>
          cases hl
          simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.lookup?, Heap.eraseCell, Heap.writeCell] at hD
          subst hD
          cases hk3 with
          | letOp hargs2 hop _ =>
            cases hargs2
            simp [evalPrimOp, valWellFormed, Heap.isLive, Heap.lookup?] at hop
    · exact hn ⟨rfl, liveBelow_empty⟩
  | callInternal _ hf =>
    rw [show (progOf extSelfBad (inlineModule selfModule)).decls.find? (·.name == "e") = none from rfl] at hf
    cases hf

end LeanNative.Proofs.Passes.InlOwn
