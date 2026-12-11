import LeanNative.Proofs.Passes.OwnPass

/-!
# `HeapShaped` is needed at entry (`LeanNative.Proofs.Passes.OwnReject2`)

`perceus_modRefines_of_own` admits only heaps whose fields are pointers or immediates. Without that
condition the theorem is false, on a module in the fragment:

`f (x0 : obj) := x1 := proj0 x0; inc x1; dec x0; dec x1; alloc x2 := ctor0; ret x2`

with `x0 ↦ ptr 0` and cell `0` holding the word `5`. The projection is typed `obj`, so Perceus
fuses `dec x1; alloc` into `reuse x1`, which is stuck on the word; the reference returns. The
configuration satisfies every other condition of `callAdm` (`fwCfg_admitted`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Transform.PerceusReuse (runDecl runModule)

def fwDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj,
    body := .letOp 1 .obj (.projObj 0) [0] (.rcInc 1 1 (.rcDec 0 1 (.rcDec 1 1 (.alloc 2 0 [] [] (.ret 2))))) }

def fwModule : Module := { moduleName := "fieldWord", decls := [fwDecl] }

/-- A cell holding a word field. -/
def heapW : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [.word .i64 5], scalars := [] })], nextAddr := 1 }

/-- `callAdm` without `HeapShaped`. -/
def noShapeAdm : DeclAdmitted := fun fn ps roots env h =>
  ownAdm fn ps roots env h ∧ (∀ x, x ∉ ps.map (·.id) → env.lookup? x = none) ∧ ∀ p ∈ ps, env.lookup? p.id ≠ none

theorem fwModule_ownFrag (extSig : Sig) : OwnFrag extSig fwModule :=
  ⟨fun d hd => by simp only [fwModule, List.mem_singleton] at hd; subst hd; rfl,
   fun d hd => by simp only [fwModule, List.mem_singleton] at hd; subst hd; rfl⟩

theorem fw_fuses : (runDecl fwDecl).body =
    .letOp 1 .obj (.projObj 0) [0] (.rcInc 1 1 (.rcDec 0 1 (.reuse 2 1 0 [] [] (.ret 2)))) := rfl

theorem heapW_not_shaped : ¬ HeapShaped heapW := fun hS =>
  hS 0 _ rfl (.word .i64 5) List.mem_cons_self

theorem fwCfg_admitted : noShapeAdm "f" fwDecl.params [] [(0, .ptr 0)] heapW := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, by simp, [], ?_, by simp, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc; simp [heapW] at hc; subst hc; decide
  · simp [KeysNodup, heapW]
  · intro a ha
    simp only [Heap.isLive, Heap.lookup?, heapW, List.find?_cons, List.find?_nil] at ha
    by_cases h : a = 0
    · subst h; decide
    · have h' : (0 == a) = false := by simpa using Ne.symm h
      simp [h'] at ha
  · intro a o ho b hb
    simp only [Heap.lookup?, heapW, List.find?_cons, List.find?_nil] at ho
    by_cases h : (0 == a) = true
    · simp [h] at ho; subst ho; simp at hb
    · simp [h] at ho
  · intro x a hx
    simp only [VarEnv.lookup?, List.find?_cons, List.find?_nil] at hx
    by_cases h : (0 == x) = true
    · simp [h] at hx; subst hx; decide
    · simp [h] at hx
  · refine ⟨fun c hc => by simp [heapW] at hc; subst hc; decide, by simp [KeysNodup, heapW], fun a => ?_⟩
    have hv : ownedVals fwDecl.params [(0, .ptr 0)] = [.ptr 0] := rfl
    have hr : refs heapW a = 0 := by simp [refs, refsL, heapW, pc]
    rw [hv, hr]
    by_cases h : a = 0
    · subst h; decide
    · have : rcOf heapW a = 0 := by simp [rcOf, Heap.lookup?, heapW, List.find?, Ne.symm h]
      simp [pc, Ne.symm h, this]
  · intro p hp; simp [fwDecl] at hp; subst hp; simp
  · intro p hp; simp [fwDecl] at hp; subst hp; intro e; exact absurd e (by decide)
  · intro p hp _ v hv; simp [fwDecl] at hp; subst hp
    have e : some (Val.ptr 0) = some v := hv
    cases e; trivial
  · intro x hx
    simp only [fwDecl, List.map_cons, List.map_nil, List.mem_singleton] at hx
    simp only [VarEnv.lookup?, List.find?_cons, List.find?_nil]
    have : (0 == x) = false := by simpa using Ne.symm hx
    simp [this]
  · intro p hp; simp [fwDecl] at hp; subst hp; simp [VarEnv.lookup?]

/-- **`HeapShaped` cannot be dropped from `callAdm`.** -/
theorem perceus_not_modRefines_fieldWord (ext : ExtOracle) :
    ¬ ModRefines ext noShapeAdm fwModule (runModule fwModule) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "f" fwDecl rfl
  have hd'eq : d' = runDecl fwDecl := by
    have : (runModule fwModule).decls.find? (·.name == "f") = some (runDecl fwDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf ext fwModule) [(0, .ptr 0)] [] heapW fwDecl.body (fun _ _ => True) := by
    refine .letOp rfl rfl (.rcInc (h' := heapW) rfl rfl (.rcDec (h' := ⟨[], 1⟩) rfl (by simp [heapRcDec, heapRcDecAux, heapRcDecList, heapW, Heap.lookup?, Heap.eraseCell, Heap.writeCell])
      (.rcDec (h' := ⟨[], 1⟩) rfl (by simp [heapRcDec, heapRcDecAux]) (.alloc rfl rfl rfl ?_))))
    exact .ret rfl rfl trivial
  have hOpt := hRef [] [(0, .ptr 0)] heapW (fun _ _ => True) fwCfg_admitted (fun _ _ _ _ _ _ => trivial) hE
  rw [fw_fuses] at hOpt
  cases hOpt with
  | letOp hm he hk =>
    cases hk with
    | rcInc hl hi hk =>
      cases hk with
      | rcDec hl2 hd2 hk =>
        cases hk with
        | reuse hsl _ _ hR _ =>
          simp [VarEnv.lookup?, VarEnv.bind] at hsl hm
          subst hm hsl
          have e2 : evalPrimOp (.projObj 0) [.ptr 0] heapW = some (.word .i64 5) := rfl
          rw [e2] at he
          cases he
          simp [heapReuse] at hR

end LeanNative.Proofs.Passes.Own
