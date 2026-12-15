import LeanNative.Semantics.RV32Nested

set_option autoImplicit false

namespace LeanNative.RV32Call

open RV32Memory

def slotByte (sp : UInt32) (index offset : Nat) : UInt32 :=
  UInt32.ofNat (sp.toNat - 16 * index - 4 + offset)

variable {sp : UInt32} {depth : Nat} {allowed : Writable}

theorem slotByte_nat (room : 16 * depth ≤ sp.toNat) {index offset : Nat}
    (used : index < depth) (small : offset < 4) :
    (slotByte sp index offset).toNat = sp.toNat - 16 * index - 4 + offset := by
  have size := sp.toNat_lt
  rw [slotByte, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem slotByte_eq_iff (room : 16 * depth ≤ sp.toNat) {first second left right : Nat}
    (firstUsed : first < depth) (secondUsed : second < depth) (lo : left < 4) (hi : right < 4) :
    slotByte sp first left = slotByte sp second right ↔ first = second ∧ left = right := by
  rw [← UInt32.toNat_inj, slotByte_nat room firstUsed lo, slotByte_nat room secondUsed hi]
  constructor
  · intro equal
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem slot_access (aligned : sp.toNat % 16 = 0) (room : 16 ≤ sp.toNat) :
    wordAllowed allowed (slot sp) = true ↔ ∀ offset < 4, allowed (slotByte sp 0 offset) = true := by
  have top := (slot_bounds aligned room).2.2
  have wordAlign : (slot sp).toNat % 4 = 0 := by omega
  have head (offset : Nat) : slotByte sp 0 offset = slot sp + UInt32.ofNat offset := by
    rw [slotByte, Nat.mul_zero, Nat.sub_zero, show sp.toNat - 4 = (slot sp).toNat by omega,
      UInt32.ofNat_add, UInt32.ofNat_toNat]
  simp only [wordAllowed, Bool.and_eq_true, wordAlign, show (0 == (0 : Nat)) = true from rfl, true_and, head]
  constructor
  · rintro ⟨⟨⟨zero, one⟩, two⟩, three⟩ offset small
    match offset with
    | 0 => simpa using zero
    | 1 => exact one
    | 2 => exact two
    | 3 => exact three
    | _ + 4 => omega
  · intro access
    exact ⟨⟨⟨by simpa using access 0 (by decide), access 1 (by decide)⟩,
      access 2 (by decide)⟩, access 3 (by decide)⟩

theorem access_iff_bytes (aligned : sp.toNat % 16 = 0) (room : 16 * depth ≤ sp.toNat) :
    Access allowed depth sp ↔ ∀ index < depth, ∀ offset < 4, allowed (slotByte sp index offset) = true := by
  induction depth generalizing sp with
  | zero => simp [Access]
  | succ depth ih =>
    obtain ⟨base, child, _⟩ := slot_bounds aligned (by omega)
    have shift (index offset : Nat) :
        slotByte sp (index + 1) offset = slotByte (sp + 0xfffffff0) index offset := by
      unfold slotByte
      rw [show sp.toNat - 16 * (index + 1) = (sp + 0xfffffff0).toNat - 16 * index by omega]
    rw [Access, slot_access aligned (by omega), ih child (by omega)]
    constructor
    · rintro ⟨head, tail⟩ index used offset small
      cases index with
      | zero => exact head offset small
      | succ index => rw [shift]; exact tail index (by omega) offset small
    · intro access
      refine ⟨access 0 (by omega), ?_⟩
      intro index used offset small
      rw [← shift]
      exact access (index + 1) (by omega) offset small

theorem access_iff_split {readable writable : Writable}
    (aligned : sp.toNat % 16 = 0) (room : 16 * depth ≤ sp.toNat) :
    Access (fun addr => readable addr && writable addr) depth sp ↔
      ∀ index < depth, ∀ offset < 4, readable (slotByte sp index offset) = true ∧
        writable (slotByte sp index offset) = true := by
  rw [access_iff_bytes aligned room]
  simp only [Bool.and_eq_true]

end LeanNative.RV32Call
