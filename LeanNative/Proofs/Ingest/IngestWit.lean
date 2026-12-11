import LeanNative.Proofs.Ingest.IngestCert
import LeanNative.Proofs.IngestAndLoweringProofs

/-!
# Non-vacuity of the ingest validator (`IngestWit`)

This file uses the real `Lean.Compiler.LCNF.Decl .impure` for `inc64 (x : UInt64) := UInt64.add x 1`
from `IngestAndLoweringProofs`.
-/

namespace LeanNative.Proofs.Ingest

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Proofs

/-- The normalizer, run on the real LCNF input, derives the production output's parameters, return type
    and body tokens. -/
theorem inc64_norm : normDecl sampleImpureAddOneLCNF "" 16384 [] =
    some (loweredInc64Expected.params, .scalar .i64, encCode loweredInc64Expected.body) := by rfl

/-- The production ingest output validates. -/
theorem inc64_validates : validateDecl sampleImpureAddOneLCNF loweredInc64Expected = true := by
  unfold validateDecl validateBody
  rw [inc64_norm]
  simp only [decide_eq_true_eq, Bool.and_eq_true, and_true]
  exact ⟨rfl, ⟨trivial, rfl⟩, rfl⟩

/-- A tampered output whose body is `b` is rejected when its tokens differ. -/
theorem inc64_tamper (b : Code) (hb : decide (encCode b = encCode loweredInc64Expected.body) = false) :
    validateDecl sampleImpureAddOneLCNF { loweredInc64Expected with body := b } = false := by
  unfold validateDecl validateBody
  rw [inc64_norm]
  simp only [hb, Bool.and_false]

/-- `add` replaced by `sub`: rejected (`decide`). -/
theorem inc64_tampered_op_rejected :
    validateDecl sampleImpureAddOneLCNF
      { loweredInc64Expected with
        body := .letLit 1 (.scalar .i64) (.word .i64 1#64) (.letOp 2 (.scalar .i64) (.sub .i64) [0, 1] (.ret 2)) } = false :=
  inc64_tamper _ (by decide)

/-- Two LCNF variables conflated (`x + x` instead of `x + 1`): rejected (`decide`). -/
theorem inc64_tampered_var_rejected :
    validateDecl sampleImpureAddOneLCNF
      { loweredInc64Expected with
        body := .letLit 1 (.scalar .i64) (.word .i64 1#64) (.letOp 2 (.scalar .i64) (.add .i64) [0, 0] (.ret 2)) } = false :=
  inc64_tamper _ (by decide)

/-- Any declaration that validates against `inc64` is the production ingest output. -/
theorem inc64_unique (d : LNIR0.Decl) (h : validateDecl sampleImpureAddOneLCNF d = true) : d = loweredInc64Expected :=
  ingest_validated_unique sampleImpureAddOneLCNF_lowers_1to1 inc64_validates d h

end LeanNative.Proofs.Ingest
