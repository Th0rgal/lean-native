import LeanNative.Proofs.Passes.OwnCheck
import LeanNative.Proofs.Passes.PerceusAliasReject
import LeanNative.Proofs.Passes.PerceusHeapAliasReject
import LeanNative.Proofs.Passes.PerceusUniq
import LeanNative.Proofs.Passes.InlineDanglingReject

/-!
# The ownership checker against the known counterexamples (`LeanNative.Proofs.Passes.OwnReject`)

* #99 (`reuseModule`, slot read after its last token), #106 (`inlModule`, argument passed after
  `dec`) and #110 (`heapAliasModule`, slot stored in a cell, then dec'd) are rejected by the
  checker for every external signature.
* #100 (`aliasModule`, two parameters alias one cell with `rc = 1`) passes the checker: the
  aliasing is a property of the call configuration, and `OwnAdm.aliasCfg_not_ownAdm` rejects it.
* New counterexample `wordSlotModule`: Perceus fuses on the static type, so a word in an `obj`
  slot makes the optimized `reuse` stuck (`perceus_not_modRefines_wordSlot`, for every oracle and
  every admission of the empty configuration). The checker rejects it (`own_rejects_wordSlot`).
* Non-vacuity: `ownModule` fuses a dead owned parameter; it is in the fragment for every external
  signature and outside `LocalUnique`.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.ModRefines

/-! ## Rejected by the checker, for every external signature -/

/-- #99: the slot is read after its last token is spent. -/
theorem own_rejects_liveRead (extSig : Sig) :
    ¬ OwnOK extSig PerceusReuseReject.reuseModule := fun h =>
  absurd (h _ (List.mem_singleton_self _)) (by intro e; cases e)

/-- #106: the argument is passed after `dec`. -/
theorem own_rejects_dangling (extSig : Sig) :
    ¬ OwnOK extSig InlineDanglingReject.inlModule := fun h =>
  absurd (h InlineDanglingReject.fDecl (by simp [InlineDanglingReject.inlModule])) (by intro e; cases e)

/-- #110: the slot's token moved into a heap field, then the slot is dec'd. -/
theorem own_rejects_heapAlias (extSig : Sig) :
    ¬ OwnOK extSig PerceusHeapAliasReject.heapAliasModule := fun h =>
  absurd (h _ (List.mem_singleton_self _)) (by intro e; cases e)

/-! ## #100's code passes the checker -/

/-- A signature where every external argument is a borrowed object and every result is a pointer. -/
def borrowAllSig : Sig := fun _ n => (List.replicate n { id := 0, ty := .obj, borrow := true }, false)

theorem aliasModule_ownOK : OwnOK borrowAllSig PerceusAliasReject.aliasModule := by decide

/-! ## Non-vacuity -/

/-- `f (x0 : obj) := dec x0; alloc x1 := ctor0; ret x1`: a dead owned parameter is reused. -/
def ownDecl : Decl :=
  { name := "f", params := [{ id := 0, ty := .obj }], retTy := .obj,
    body := .rcDec 0 1 (.alloc 1 0 [] [] (.ret 1)) }

def ownModule : Module := { moduleName := "own", decls := [ownDecl] }

theorem ownModule_ownOK (extSig : Sig) : OwnOK extSig ownModule := by
  intro d hd
  simp only [ownModule, List.mem_singleton] at hd
  subst hd; rfl

theorem ownModule_not_localUnique : ¬ PerceusUniq.LocalUnique ownModule := by decide

theorem ownModule_fuses : (runDecl ownDecl).body = .reuse 1 0 0 [] [] (.ret 1) := rfl

/-! ## A new counterexample: a word in an object slot

Perceus fuses on the static type: `x0 : obj` holding a word literal is still a fusion slot. The
reference decrements the word (a no-op) and allocates; the optimized `reuse` on a word is stuck.
The first version of the checker spent kind-`1` classes for free, so it accepted this module; the
checker now refuses to spend a kind-`1` class. -/

/-- `f () := x0 : obj := word 0; dec x0; alloc x1 := ctor0; ret x1`. -/
def wordSlotDecl : Decl :=
  { name := "f", params := [], retTy := .obj,
    body := .letLit 0 .obj (.word .i64 0) (.rcDec 0 1 (.alloc 1 0 [] [] (.ret 1))) }

def wordSlotModule : Module := { moduleName := "wordSlot", decls := [wordSlotDecl] }

theorem wordSlot_fuses : (runDecl wordSlotDecl).body =
    .letLit 0 .obj (.word .i64 0) (.reuse 1 0 0 [] [] (.ret 1)) := rfl

/-- **Perceus is unsound on `wordSlotModule`** for every oracle and every admission that admits
    the empty configuration. -/
theorem perceus_not_modRefines_wordSlot {ext : ExtOracle} {Adm : DeclAdmitted}
    (hA : Adm "f" [] [] [] {}) : ¬ ModRefines ext Adm wordSlotModule (runModule wordSlotModule) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "f" wordSlotDecl rfl
  have hd'eq : d' = runDecl wordSlotDecl := by
    have : (runModule wordSlotModule).decls.find? (·.name == "f") = some (runDecl wordSlotDecl) := rfl
    rw [this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf ext wordSlotModule) [] [] {} wordSlotDecl.body (fun _ _ => True) := by
    refine .letLit (.rcDec (h' := {}) rfl (by simp [heapRcDec, evalLit, heapRcDecAux]) (.alloc rfl rfl rfl ?_))
    exact .ret rfl (by simp [valWellFormed, Heap.isLive, Heap.lookup?, Heap.writeCell]) trivial
  have hOpt := hRef [] [] {} (fun _ _ => True) hA (fun _ _ _ _ _ _ => trivial) hE
  rw [wordSlot_fuses] at hOpt
  cases hOpt with
  | letLit hk =>
    cases hk with
    | reuse hsl _ _ hR _ =>
      simp [VarEnv.lookup?, VarEnv.bind, evalLit] at hsl
      subst hsl
      simp [heapReuse] at hR

theorem own_rejects_wordSlot (sig : Sig) : okDecl sig wordSlotDecl = false := rfl

end LeanNative.Proofs.Passes.Own
