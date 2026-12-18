import LeanNative.IR.IngestValidate
import LeanNative.Proofs.Ingest.IngestEnc

/-!
# Per-run translation validation of `LCNF (.impure) → LNIR0` ingest (`IngestCert`)

There is no LCNF semantics in the repository, so this is a **syntactic** certificate.

* `normDecl` is `IngestValidate.normDecl`: a second traversal (`IngestValidate.normCode`) of the
  impure LCNF input, written from the documented ingest table with its own variable-numbering
  context. It prints the expected `LNIR0` term as tokens. It shares only the leaf tables
  `classifyImpureType?`, `matchScalarPrimOp?`, `returnTypeOfExpr?`, `mangleDeclName`, `ctorPaddingTys`,
  `ssetShim?` and the callee / runtime-shim symbol tables with `LCNFIngest`.
* `validateDecl src d` compares `normDecl src` with the declaration `d` produced by ingest. The
  body is compared through the injective encoding `encCode` (`IngestEnc`).
* `validateDecl_unique`: at most one `LNIR0.Decl` validates against a given source. So `true`
  certifies that the ingest output is *exactly* the term the independent normalizer derives.
* `validateDecl_eq_core`: `validateDecl` is the Core validator `IngestValidate.validateDecl` that
  `BuildExe` runs on every ingested declaration.
* `ingest_validated_unique_core`: uniqueness proved directly over `IngestValidate.validateDecl`.

Not certified: the meaning of LCNF, and whether the shared leaf tables or the normalizer itself
describe Lean's/`EmitC`'s behaviour.

Supported subset (`IngestValidate.normCode`): `return`, `unreach`, `inc` / `dec`, `cases`, `jp` /
`jmp`, `oset` / `uset` / `sset` / `setTag`, and `let` of a literal (fixed-width uint, small `Nat`),
`erased`, `oproj` / `uproj` / `sproj`, `isShared`, `box` / `unbox`, `ctor`, `reset` / `reuse` (the
reuse slot is the in-scope reset's source, else the slot variable itself), `pap`, `fvar`
application and `fap` (scalar primitive, local or extern callee, runtime shim). `del`, string and
large `Nat` literals, and any other form have no normal form, so validation is `false` on them.
-/

namespace LeanNative.Proofs.Ingest

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest

/-- Expected `(params, retTy, body tokens)` of the ingested declaration, derived by the Core
    normalizer `IngestValidate.normDecl`. -/
def normDecl (src : Decl .impure) (pkgPfx : String) (fuel : Nat) (callees : List (Lean.Name × CalleeInfo)) :
    Option (List LNIR0.Param × LNIRType × List Tok) :=
  IngestValidate.normDecl src pkgPfx fuel callees

/-- Everything but the symbol name: parameters, return type, `recursive` flag and body. -/
def validateBody (src : Decl .impure) (d : LNIR0.Decl) (pkgPfx : String := "") (fuel : Nat := 16384)
    (callees : List (Lean.Name × CalleeInfo) := []) : Bool :=
  match normDecl src pkgPfx fuel callees with
  | some (ps, rt, t) =>
    decide (d.params = ps) && decide (d.retTy = rt) && decide (d.recursive = src.recursive) &&
      decide (encCode d.body = t)
  | none => false

/-- **The validator**: the ingested declaration `d` is exactly what the normalizer derives from `src`
    (the symbol name is `mangleDeclName`, a shared table). -/
def validateDecl (src : Decl .impure) (d : LNIR0.Decl) (pkgPfx : String := "") (fuel : Nat := 16384)
    (callees : List (Lean.Name × CalleeInfo) := []) : Bool :=
  decide (d.name = mangleDeclName pkgPfx src.name) && validateBody src d pkgPfx fuel callees

mutual
/-- The Core token encoder is `IngestEnc.encCode`. -/
theorem encCode_core : (c : Code) → IngestValidate.encCode c = encCode c
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k | .call _ _ _ _ k => by rw [IngestValidate.encCode, encCode, encCode_core k]; rfl
  | .cases _ alts d => by rw [IngestValidate.encCode, encCode, encAlts_core alts, encOpt_core d]; rfl
  | .jp _ _ b k | .guard _ b k => by rw [IngestValidate.encCode, encCode, encCode_core b, encCode_core k]; rfl
  | .jmp .. | .ret _ | .unreachable => by rw [IngestValidate.encCode, encCode]; rfl

theorem encAlts_core : (a : List (Alt Code)) → IngestValidate.encAlts a = encAlts a
  | [] => by rw [IngestValidate.encAlts, encAlts]; rfl
  | .ctorAlt _ _ _ b :: r | .litAlt _ b :: r => by
    rw [IngestValidate.encAlts, encAlts, encCode_core b, encAlts_core r]; rfl

theorem encOpt_core : (o : Option Code) → IngestValidate.encOpt o = encOpt o
  | none => by rw [IngestValidate.encOpt, encOpt]; rfl
  | some c => by rw [IngestValidate.encOpt, encOpt, encCode_core c]; rfl
end

/-- The certified validator is the Core validator the driver runs fail-closed. -/
theorem validateDecl_eq_core : @validateDecl = @IngestValidate.validateDecl := by
  funext src d pkgPfx fuel callees
  simp only [validateDecl, validateBody, IngestValidate.validateDecl, IngestValidate.validateBody, normDecl]
  rcases IngestValidate.normDecl src pkgPfx fuel callees with _ | ⟨ps, rt, t⟩ <;> simp [encCode_core]

/-- **Soundness (uniqueness).** At most one `LNIR0.Decl` validates against a given LCNF source. -/
theorem validateDecl_unique {src : Decl .impure} {pkgPfx : String} {fuel : Nat} {callees} {d₁ d₂ : LNIR0.Decl}
    (h₁ : validateDecl src d₁ pkgPfx fuel callees = true) (h₂ : validateDecl src d₂ pkgPfx fuel callees = true) :
    d₁ = d₂ := by
  unfold validateDecl validateBody at h₁ h₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  obtain ⟨n1, h₁⟩ := h₁
  obtain ⟨n2, h₂⟩ := h₂
  cases hn : normDecl src pkgPfx fuel callees with
  | none => rw [hn] at h₁; cases h₁
  | some v =>
    obtain ⟨ps, rt, t⟩ := v
    rw [hn] at h₁ h₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    obtain ⟨⟨⟨b1, c1⟩, e1⟩, f1⟩ := h₁
    obtain ⟨⟨⟨b2, c2⟩, e2⟩, f2⟩ := h₂
    have hb := encCode_injective (f1.trans f2.symm)
    cases d₁; cases d₂
    simp_all

/-- **What a `true` certifies about a run of the production ingest.** If `lowerImpureDecl` returns
    `d` and validation succeeds, then `d` is the unique declaration the normalizer determines. Any
    declaration that validates (in particular, any other correct ingest) is equal to `d`. -/
theorem ingest_validated_unique {src : Decl .impure} {pkgPfx : String} {callees} {d : LNIR0.Decl}
    (_hi : lowerImpureDecl src pkgPfx (callees := callees) = .ok d)
    (hv : validateDecl src d pkgPfx (callees := callees) = true) :
    ∀ d', validateDecl src d' pkgPfx (callees := callees) = true → d' = d :=
  fun _ h => validateDecl_unique h hv

/-- The Core token encoder `IngestValidate.encCode` is injective. -/
theorem core_encCode_injective {c₁ c₂ : LNIR0.Code}
    (h : IngestValidate.encCode c₁ = IngestValidate.encCode c₂) : c₁ = c₂ := by
  rw [encCode_core, encCode_core] at h
  exact encCode_injective h

/-- **Soundness (uniqueness) of the Core validator.** At most one `LNIR0.Decl` passes
    `IngestValidate.validateDecl` (the check `BuildExe` runs fail-closed) against a given LCNF source. -/
theorem core_validateDecl_unique {src : Decl .impure} {pkgPfx : String} {fuel : Nat} {callees}
    {d₁ d₂ : LNIR0.Decl}
    (h₁ : IngestValidate.validateDecl src d₁ pkgPfx fuel callees = true)
    (h₂ : IngestValidate.validateDecl src d₂ pkgPfx fuel callees = true) : d₁ = d₂ := by
  unfold IngestValidate.validateDecl IngestValidate.validateBody at h₁ h₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  obtain ⟨n1, h₁⟩ := h₁
  obtain ⟨n2, h₂⟩ := h₂
  cases hn : IngestValidate.normDecl src pkgPfx fuel callees with
  | none => rw [hn] at h₁; cases h₁
  | some v =>
    obtain ⟨ps, rt, t⟩ := v
    rw [hn] at h₁ h₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    obtain ⟨⟨⟨b1, c1⟩, e1⟩, f1⟩ := h₁
    obtain ⟨⟨⟨b2, c2⟩, e2⟩, f2⟩ := h₂
    have hb := core_encCode_injective (f1.trans f2.symm)
    cases d₁; cases d₂
    simp_all

/-- **`ingest_validated_unique` for the Core validator.** If `lowerImpureDecl` returns `d` and
    `IngestValidate.validateDecl` accepts it, every declaration the Core validator accepts against
    the same source is `d`. -/
theorem ingest_validated_unique_core {src : Decl .impure} {pkgPfx : String} {callees} {d : LNIR0.Decl}
    (_hi : lowerImpureDecl src pkgPfx (callees := callees) = .ok d)
    (hv : IngestValidate.validateDecl src d pkgPfx (callees := callees) = true) :
    ∀ d', IngestValidate.validateDecl src d' pkgPfx (callees := callees) = true → d' = d :=
  fun _ h => core_validateDecl_unique h hv

end LeanNative.Proofs.Ingest
