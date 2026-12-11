import LeanNative.Proofs.Lowering.LowerTree

/-!
# Track B: what the verified fragment excludes

The simulation is proved for `tCode`. Every `PrimOp` outside the ring and bitwise binary ops
(`isBin`) is rejected by `tCode`, and so is every guard outside `gSimple`. That covers the signed
ops (`sdiv`, `srem`, `slt`, `sle`), the masked shifts (`shl`, `lshr`, `ashr`), `udiv`, `urem`,
the unary ops and the casts. Their value algebra under clamping is not proved, so they are left
out of the verified path by these theorems rather than assumed.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0

theorem tCode_rejects_op {d t op args k} (h : isBin op = false) : tCode (.letOp d t op args k) = false := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp [tCode, h]

theorem tCode_rejects_guard {g f r} (h : gSimple g = false) : tCode (.guard g f r) = false := by
  simp [tCode, h]

/-- The signed ops and masked shifts are outside the verified fragment. -/
theorem excluded_signed_shift (s : ScalarTy) :
    isBin (.sdiv s) = false ∧ isBin (.srem s) = false ∧ isBin (.slt s) = false ∧
    isBin (.sle s) = false ∧ isBin (.shl s) = false ∧ isBin (.lshr s) = false ∧
    isBin (.ashr s) = false ∧ isBin (.udiv s) = false ∧ isBin (.urem s) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concretely, `tCode` rejects any program that uses one of them. -/
theorem tCode_rejects_signed_shift (s : ScalarTy) {d t args k} :
    tCode (.letOp d t (.sdiv s) args k) = false ∧ tCode (.letOp d t (.srem s) args k) = false ∧
    tCode (.letOp d t (.slt s) args k) = false ∧ tCode (.letOp d t (.sle s) args k) = false ∧
    tCode (.letOp d t (.shl s) args k) = false ∧ tCode (.letOp d t (.lshr s) args k) = false ∧
    tCode (.letOp d t (.ashr s) args k) = false :=
  ⟨tCode_rejects_op rfl, tCode_rejects_op rfl, tCode_rejects_op rfl, tCode_rejects_op rfl,
    tCode_rejects_op rfl, tCode_rejects_op rfl, tCode_rejects_op rfl⟩
