import LeanNative.Proofs.Ingest.IngestUnfoldCexConf

/-!
# Track C (stream C4): the entry precondition `InputsConform` (input typing, not oracle trust)

`IngestUnfoldCexConf.cexA_refutes` shows `ingest_sound` needs the entry values to conform to their
declared classes (Thomas's decision (1), 15:42). `InputsConform d args h` (checked, `Bool` parts):

* every argument has its parameter's class (`tclsOf?`, C1's typing classes): a *canonical* word of the
  parameter's width for a scalar (`b = s.clamp b`, as `evalLit` produces), `ptr`/`imm` for an object,
  `unit` for `lcVoid`; one argument per parameter;
* every cell of the initial heap has object-class object fields and canonical scalar slots (so `oproj`
  results are objects and `sproj`/`uproj` results canonical).

This is a statement about the *inputs* only; it says nothing about `extCall`, the runtime or the oracle.
Defined once here (C4 landed first, STREAMS-CHANGES.md); C1's `LCNFConform` value-conformity invariant
should use `valClsB` as its per-value relation.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-- A value has class `c` (canonical words). -/
def valClsB : Val → TCls → Bool
  | .word s b, .word s' => s == s' && b == s.clamp b
  | .ptr _, .obj => true
  | .imm _, .obj => true
  | .unit, .void => true
  | _, _ => false

/-- Arguments conform to the parameters' declared classes, one per parameter. -/
def argsConformB : List (Lean.Compiler.LCNF.Param .impure) → List Val → Bool
  | [], [] => true
  | p :: ps, v :: vs =>
    (match tclsOf? p.type with
     | some c => valClsB v c
     | none => false) && argsConformB ps vs
  | _, _ => false

/-- Every heap cell has object-class fields and canonical scalar slots. -/
def heapConformB (h : Heap) : Bool :=
  h.cells.all (fun e => e.2.objs.all (valClsB · .obj) && e.2.scalars.all (fun p => p.2 == p.1.clamp p.2))

/-- **Entry precondition of `ingest_sound`** (input typing). -/
def InputsConform (d : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (h : Heap) : Prop :=
  argsConformB d.params.toList args = true ∧ heapConformB h = true

theorem argsConformB_length : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (vs : List Val),
    argsConformB ps vs = true → vs.length = ps.length
  | [], [], _ => rfl
  | p :: ps, v :: vs, h => by
    simp only [argsConformB, Bool.and_eq_true] at h
    simp [argsConformB_length ps vs h.2]
  | [], _ :: _, h => by simp [argsConformB] at h
  | _ :: _, [], h => by simp [argsConformB] at h

/-- Field values read out of a conforming heap are objects. -/
theorem heapConformB_obj {h : Heap} (hc : heapConformB h = true) {a : Addr} {o : HeapObj}
    (ha : (a, o) ∈ h.cells) {v : Val} (hv : v ∈ o.objs) : valClsB v .obj = true := by
  simp only [heapConformB, List.all_eq_true, Bool.and_eq_true] at hc
  exact (hc _ ha).1 v hv

theorem heapConformB_empty : heapConformB {} = true := rfl

/-! ## The conformity counterexample is excluded; its conforming variant is admitted -/

theorem cexA_inputs_rejected : ¬ InputsConform CexConf.declA [.imm 0] {} := by
  intro ⟨h, _⟩; revert h; decide

theorem cexA_inputs_ok : InputsConform CexConf.declA [.word .i8 0] {} := ⟨by decide, rfl⟩

end LeanNative.Proofs.Ingest
