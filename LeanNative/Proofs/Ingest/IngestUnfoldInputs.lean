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

namespace LeanNative.Proofs.Ingest

open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-- **Γ ↔ ctx class link.** A declared type in C1's typing classes is classified by ingest at the
    corresponding `LNIRType` (`lnirCls`). This is what ties `valClsB v (Γ x)` to the `LNIR0` variable type
    ingest records for `x` (`allocVar fv ty` with `ty` from `classifyImpureType?`). -/
theorem classify_of_tclsOf {ty : Lean.Expr} {c : TCls} (h : tclsOf? ty = some c) :
    ∃ t, classifyImpureType? ty = .ok t ∧ lnirCls t = c := by
  cases ty with
  | const n us =>
    simp only [tclsOf?, scalarOfType?, isVoidType] at h
    simp only [classifyImpureType?]
    by_cases hF : (n == ``Float || n == ``Float32) = true
    · simp [hF] at h
    · simp only [hF, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hF
      by_cases h8 : n = ``UInt8 ∨ n = ``Bool
      · rcases h8 with rfl | rfl <;> simp at h <;> subst h <;> exact ⟨_, rfl, rfl⟩
      by_cases h16 : n = ``UInt16
      · subst h16; simp at h; subst h; exact ⟨_, rfl, rfl⟩
      by_cases h32 : n = ``UInt32
      · subst h32; simp at h; subst h; exact ⟨_, rfl, rfl⟩
      by_cases h64 : n = ``UInt64
      · subst h64; simp at h; subst h; exact ⟨_, rfl, rfl⟩
      by_cases hus : n = ``USize
      · subst hus; simp at h; subst h; exact ⟨_, rfl, rfl⟩
      simp only [not_or] at h8
      have hb : ∀ m : Lean.Name, n ≠ m → (n == m) = false := fun m hm => by simpa using hm
      simp only [hb _ h8.1, hb _ h8.2, hb _ h16, hb _ h32, hb _ h64, hb _ hus, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hf1 : (n == `Float) = false := hb _ hF.1
      have hf2 : (n == `Float32) = false := hb _ hF.2
      by_cases hv : n = ``lcVoid
      · subst hv; simp at h; subst h; refine ⟨.unit, ?_, rfl⟩; simp [hf1, hf2]
      · simp only [hb _ hv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨.obj, ?_, rfl⟩
        simp [hf1, hf2, hb _ hv]
  | _ =>
    simp only [tclsOf?] at h
    simp only [classifyImpureType?]
    revert h
    generalize Lean.Expr.getAppFn _ = f
    intro h
    cases f with
    | const n us =>
      simp only at h ⊢
      split at h
      · cases h
      · rename_i hn
        cases h
        refine ⟨.obj, ?_, rfl⟩
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
        have hb : ∀ m : Lean.Name, n ≠ m → (n == m) = false := fun m hm => by simpa using hm
        simp [hb _ hn.1.1.1.1.1.1.1.1, hb _ hn.1.1.1.1.1.1.1.2, hb _ hn.1.1.1.1.1.1.2, hb _ hn.1.1.1.1.1.2,
          hb _ hn.1.1.1.1.2, hb _ hn.1.1.1.2, hb _ hn.1.1.2, hb _ hn.1.2, hb _ hn.2]
    | _ => cases h; exact ⟨.obj, rfl, rfl⟩

end LeanNative.Proofs.Ingest
