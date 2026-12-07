import LeanNative.Plugins.CertifiedRewrite

/-!
# Phase 5 Lane 5: Certified Optimization Plugin Loader (`Loader`)

Fail-closed admission gate for `CertifiedRewrite` plugins:
- **Card L5-1 (`admit_sound`)**: any declaration `d'` admitted by `admit epoch triple c d = some d'`
  satisfies `CodeRefinesRc d.body d'.body`.
- **Card L5-2 (`admit_none_of_binding_ne`)**: any mismatch in `compilerEpoch`, `origDeclHash`, or
  `targetTriple` yields `admit epoch triple c d = none`.
- **Hash-collision & type-tag defense (`admit_none_of_body_beq_false`, `admit_none_of_body_ne_exact`)**:
  because `origDeclHash : UInt64` maps an infinite AST domain into 64 bits and `symbolicCodeRefines`
  erases LLVM-critical `LNIRType` annotations (e.g. `.boxScalar 0 .i8` vs `.boxScalar 0 .i64`),
  `admit` checks exact structural equality `lnirCodeExactEq d.body c.orig` (which implies
  propositional `d.body = c.orig` in the kernel!) alongside two-sided `symbolicCodeRefines`,
  so `admit_sound` holds unconditionally without assuming global hash injectivity.
-/

namespace LeanNative.Plugins.Loader

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Proofs
open LeanNative.Proofs.H3.HeapRcEquiv
open LeanNative.Plugins

/-- Fail-closed admission of a single `CertifiedRewrite` for declaration `d` under `(epoch, triple)`.
    Checks exact `Binding` match (`compilerEpoch`, `declStructuralHashU64 d`, `targetTriple`),
    total exact structural equality `lnirCodeExactEq d.body c.orig` (preserving ALL `LNIRType`
    annotations), and two-sided `symbolicCodeRefines` equivalence. -/
def admit (epoch triple : String) (c : CertifiedRewrite) (d : LNIRDecl) : Option LNIRDecl :=
  if c.binding = Binding.ofDecl epoch d triple then
    if lnirCodeExactEq d.body c.orig &&
       symbolicCodeRefines d.body c.orig &&
       symbolicCodeRefines c.orig d.body then
      some { d with body := c.guarded }
    else
      none
  else
    none

/-- Card L5-1 (`admit_sound`):
    Every admitted rewrite preserves operational semantics modulo `HeapRcSim` (`CodeRefinesRc`). -/
theorem admit_sound (epoch triple : String) (c : CertifiedRewrite) (d d' : LNIRDecl)
    (h : admit epoch triple c d = some d') :
    CodeRefinesRc d.body d'.body := by
  unfold admit at h
  split at h
  · split at h
    · rename_i hBody
      injection h with hEq
      subst hEq
      simp only [Bool.and_eq_true] at hBody
      have hExact : d.body = c.orig := lnirCodeExactEq_eq_of_true d.body c.orig hBody.1.1
      rw [hExact]
      exact c.sound
    · cases h
  · cases h

/-- Card L5-2 (`admit_none_of_binding_ne`):
    Any mismatch in `(compilerEpoch, origDeclHash, targetTriple)` is rejected fail-closed (`none`). -/
theorem admit_none_of_binding_ne (epoch triple : String) (c : CertifiedRewrite) (d : LNIRDecl)
    (hne : c.binding ≠ Binding.ofDecl epoch d triple) :
    admit epoch triple c d = none := by
  unfold admit
  simp [hne]

/-- Explicit body-mismatch rejection when two-sided `symbolicCodeRefines` returns `false`. -/
theorem admit_none_of_body_ne (epoch triple : String) (c : CertifiedRewrite) (d : LNIRDecl)
    (hNe : (symbolicCodeRefines d.body c.orig && symbolicCodeRefines c.orig d.body) = false) :
    admit epoch triple c d = none := by
  unfold admit
  split
  · have hAll : (lnirCodeExactEq d.body c.orig &&
        symbolicCodeRefines d.body c.orig &&
        symbolicCodeRefines c.orig d.body) = false := by
      cases lnirCodeExactEq d.body c.orig <;> simp_all
    simp [hAll]
  · rfl

/-- Explicit structural body-mismatch rejection (`lnirCodeExactEq d.body c.orig = false`),
    catching LLVM-critical `LNIRType` tag mutations (e.g. `.boxScalar 0 .i8` vs `.boxScalar 0 .i64`)
    even on a hypothetical 64-bit `structuralHash` collision where type-erasing
    `symbolicCodeRefines` holds in both directions. -/
theorem admit_none_of_body_beq_false (epoch triple : String) (c : CertifiedRewrite) (d : LNIRDecl)
    (hNe : lnirCodeExactEq d.body c.orig = false) :
    admit epoch triple c d = none := by
  unfold admit
  split <;> simp [hNe]

/-- Exact propositional body-inequality rejection: `d.body ≠ c.orig → admit = none`. -/
theorem admit_none_of_body_ne_exact (epoch triple : String) (c : CertifiedRewrite) (d : LNIRDecl)
    (hne : d.body ≠ c.orig) :
    admit epoch triple c d = none := by
  apply admit_none_of_body_beq_false
  cases hEq : lnirCodeExactEq d.body c.orig with
  | false => rfl
  | true => exact absurd (lnirCodeExactEq_eq_of_true d.body c.orig hEq) hne

/-- Admitted declarations preserve name, parameter list, and return type verbatim. -/
theorem admit_preserves_signature (epoch triple : String) (c : CertifiedRewrite) (d d' : LNIRDecl)
    (h : admit epoch triple c d = some d') :
    d'.name = d.name ∧ d'.params = d.params ∧ d'.retTy = d.retTy := by
  unfold admit at h
  split at h
  · split at h
    · injection h with hEq
      subst hEq
      exact ⟨rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- Apply the first matching certified plugin in `plugins` to declaration `d`, falling back
    to `d` unchanged if no plugin matches `(epoch, triple, d)`. -/
def admitFirst (epoch triple : String) : List CertifiedRewrite → LNIRDecl → LNIRDecl
  | [], d => d
  | c :: rest, d =>
    match admit epoch triple c d with
    | some d' => d'
    | none => admitFirst epoch triple rest d

/-- Catalog-level soundness: `admitFirst` always produces a declaration refining `d.body`. -/
theorem admitFirst_sound (epoch triple : String) (plugins : List CertifiedRewrite) (d : LNIRDecl) :
    CodeRefinesRc d.body (admitFirst epoch triple plugins d).body := by
  induction plugins with
  | nil => exact CodeRefinesRc.refl d.body
  | cons c rest ih =>
    unfold admitFirst
    cases h : admit epoch triple c d with
    | some d' => exact admit_sound epoch triple c d d' h
    | none => exact ih

end LeanNative.Plugins.Loader
