import LeanNative.Proofs.Lowering.LowerTree

/-!
# Track B: what the verified fragment excludes

The simulation is proved for `tCode`. Every `letOp` outside `opOK` is rejected by `tCode`, and so
is every guard outside `gSimple` and every `cases` that has a default branch. `opOK` covers the ring and bitwise binary ops, `not`, `copy`,
the masked shifts `shl` and `lshr`, `zext`, and `eq`/`ne`/`ult`/`ule` into `i1`. It leaves out
the signed ops (`sdiv`, `srem`, `slt`, `sle`, `ashr`, `sext`), `udiv`, `urem`, `neg`, `trunc` and
`select`. Their value algebra under clamping is not proved, so these theorems keep them off the
verified path rather than assume it.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0

theorem tCode_rejects_op {d t op args k} (h : opOK op args = false) : tCode (.letOp d t op args k) = false := by
  simp [tCode, h]

/-- A `cases` with a default branch is outside the verified fragment. -/
theorem tCode_rejects_default {x alts d} : tCode (.cases x alts (some d)) = false := by
  simp [tCode]

theorem tCode_rejects_guard {g f r} (h : gSimple g = false) : tCode (.guard g f r) = false := by
  simp [tCode, h]

/-- The signed ops, `ashr`, the divisions and the remaining unary ops and casts are outside the
    verified fragment, whatever their arguments. -/
theorem excluded_signed_shift (s s' : ScalarTy) (args : List VarId) :
    opOK (.sdiv s) args = false ∧ opOK (.srem s) args = false ∧ opOK (.slt s) args = false ∧
    opOK (.sle s) args = false ∧ opOK (.ashr s) args = false ∧ opOK (.udiv s) args = false ∧
    opOK (.urem s) args = false ∧ opOK (.neg s) args = false ∧ opOK (.sext s s') args = false ∧
    opOK (.trunc s s') args = false ∧ opOK (.select s) args = false := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [opOK, isBin]

/-- Concretely, `tCode` rejects any program that uses one of them. -/
theorem tCode_rejects_signed_shift (s : ScalarTy) {d t args k} :
    tCode (.letOp d t (.sdiv s) args k) = false ∧ tCode (.letOp d t (.srem s) args k) = false ∧
    tCode (.letOp d t (.slt s) args k) = false ∧ tCode (.letOp d t (.sle s) args k) = false ∧
    tCode (.letOp d t (.ashr s) args k) = false ∧ tCode (.letOp d t (.udiv s) args k) = false ∧
    tCode (.letOp d t (.urem s) args k) = false := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := excluded_signed_shift s s args
  exact ⟨tCode_rejects_op h1, tCode_rejects_op h2, tCode_rejects_op h3, tCode_rejects_op h4,
    tCode_rejects_op h5, tCode_rejects_op h6, tCode_rejects_op h7⟩
