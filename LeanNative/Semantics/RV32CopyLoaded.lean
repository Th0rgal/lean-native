import LeanNative.Semantics.RV32CopyRange

set_option autoImplicit false

namespace LeanNative.RV32CopyRange

open RV32Leaf RV32Memory RV32Scalar

variable {fetch : Fetch} {pc entry : UInt32} {bytes : List UInt8}

theorem decoders_loaded (loaded : Loaded fetch pc bytes)
    (decoded : (∃ load, loadAt (image pc bytes) entry = some load) ∨
      (∃ store, storeAt (image pc bytes) entry = some store)) :
    fetchInst fetch entry = fetchInst (image pc bytes) entry ∧
    storeAt fetch entry = storeAt (image pc bytes) entry ∧
    stackAt fetch entry = stackAt (image pc bytes) entry ∧
    loadAt fetch entry = loadAt (image pc bytes) entry := by
  cases low : halfword (image pc bytes) entry with
  | none => simp [loadAt, storeAt, low] at decoded
  | some lo =>
    cases high : halfword (image pc bytes) (entry + 2) with
    | none => simp [loadAt, storeAt, high] at decoded
    | some hi =>
      simp only [fetchInst, storeAt, stackAt, loadAt, low, high,
        halfword_loaded loaded low, halfword_loaded loaded high, and_self]

theorem pair_loaded (loaded : Loaded fetch pc bytes) {load : Load} {store : Store}
    (pair : RV32ByteCopy.check (image pc bytes) entry load store = true) :
    scratchAt fetch entry = scratchAt (image pc bytes) entry ∧
    RV32ByteCopy.check fetch entry load store = true := by
  obtain ⟨_, _, _, _, _, read, _, write⟩ := of_decide_eq_true pair
  obtain ⟨reg, sb, stack, lbu⟩ := decoders_loaded loaded (.inl ⟨load, read⟩)
  obtain ⟨reg', sb', _⟩ := decoders_loaded loaded (.inr ⟨store, write⟩)
  constructor
  · rw [scratchAt, scratchAt, lbu]
  · simpa only [RV32ByteCopy.check, reg, sb, stack, lbu, reg', sb'] using pair

theorem check_loaded (loaded : Loaded fetch pc bytes) {source target : Reg}
    {scratch : Reg → Bool} {len count : Nat}
    (code : check (image pc bytes) pc source target scratch len count = true) :
    check fetch pc source target scratch len count = true := by
  induction count with
  | zero => rfl
  | succ index ih =>
    simp only [check, Bool.and_eq_true] at code ⊢
    obtain ⟨⟨earlier, valid⟩, pair⟩ := code
    obtain ⟨same, transferred⟩ := pair_loaded loaded pair
    rw [same]
    exact ⟨⟨ih earlier, valid⟩, transferred⟩

theorem checkCopy_loaded (loaded : Loaded fetch pc bytes) {len : Nat}
    (code : checkCopy (image pc bytes) pc len = true) : checkCopy fetch pc len = true := by
  simp only [checkCopy, Bool.and_eq_true, decide_eq_true_eq] at code ⊢
  exact ⟨check_loaded loaded code.1, code.2.imp (fetch_loaded loaded) (fetch_loaded loaded)⟩

end LeanNative.RV32CopyRange
