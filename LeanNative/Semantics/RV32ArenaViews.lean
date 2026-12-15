import LeanNative.Semantics.RV32FoldBytes

set_option autoImplicit false

namespace LeanNative.RV32ArenaViews

open RV32Memory RV32CopyRange RV32Buffers
open RV32FoldBytes (PrefixRep prefix_of_represents)

variable {data final : Bytes} {base : UInt32} {arena : ByteArray}
  {offset count other length : Nat}

theorem extract_size (inside : offset + count ≤ arena.size) :
    (arena.extract offset (offset + count)).size = count := by
  rw [ByteArray.size_extract, Nat.min_eq_left inside, Nat.add_sub_cancel_left]

private theorem loop_byte (input acc : Array UInt8) {index : Nat}
    (inside : offset + count ≤ input.size) (small : index < count) :
    (Array.extract.loop input count offset acc)[acc.size + index]? = input[offset + index]? := by
  induction count generalizing acc offset index with
  | zero => omega
  | succ count ih =>
    have valid : offset < input.size := by omega
    rw [Array.extract_loop_succ valid]
    cases index with
    | zero =>
      simp only [Nat.add_zero]
      rw [Array.getElem?_eq_getElem (by
        rw [Array.size_extract_loop, Array.size_push]; omega), Array.getElem?_eq_getElem valid,
        Array.getElem_extract_loop_lt (by rw [Array.size_push]; omega), Array.getElem_push_eq]
    | succ index =>
      rw [show acc.size + (index + 1) = (acc.push input[offset]).size + index by
        rw [Array.size_push]; omega, ih _ (by omega) (by omega), Nat.add_right_comm offset 1, Nat.add_assoc]

theorem extract_byte (inside : offset + count ≤ arena.size) {index : Nat} (small : index < count) :
    (arena.extract offset (offset + count)).data[index]? = arena.data[offset + index]? := by
  change offset + count ≤ arena.data.size at inside
  rw [ByteArray.data_extract, Array.extract]
  simp only [Nat.min_eq_left inside, show (offset + count).sub offset = count from Nat.add_sub_cancel_left _ _]
  simpa only [show (Array.emptyWithCapacity (α := UInt8) count).size = 0 from rfl, Nat.zero_add] using
    loop_byte arena.data (Array.emptyWithCapacity count) inside small

private theorem start_cases (fits : base.toNat + arena.size ≤ 2^32)
    (inside : offset + count ≤ arena.size) :
    (addr base offset).toNat = base.toNat + offset ∨
      (addr base offset).toNat = 0 ∧ count = 0 := by
  have eq : addr base offset = UInt32.ofNat (base.toNat + offset) := by
    rw [UInt32.ofNat_add, UInt32.ofNat_toNat]; rfl
  rw [eq, UInt32.toNat_ofNat']
  by_cases full : base.toNat + offset = 2^32
  · exact .inr ⟨by rw [full, Nat.mod_self], by omega⟩
  · exact .inl (Nat.mod_eq_of_lt (by omega))

theorem extract_represents (rep : Represents data base arena) (inside : offset + count ≤ arena.size) :
    Represents data (addr base offset) (arena.extract offset (offset + count)) := by
  constructor
  · rw [extract_size inside]
    have fits := rep.fits
    rcases start_cases fits inside with pos | ⟨pos, empty⟩ <;> omega
  · intro index small
    rw [extract_size inside] at small
    rw [extract_byte inside small, rep.byte _ (by omega), addr, UInt32.ofNat_add, ← UInt32.add_assoc]
    rfl

theorem extract_prefix (rep : Represents data base arena) (inside : offset + count ≤ arena.size) :
    PrefixRep data (addr base offset) (arena.extract offset (offset + count)) count :=
  prefix_of_represents (extract_represents rep inside) (Nat.le_of_eq (extract_size inside).symm)

theorem separate_intervals (fits : base.toNat + arena.size ≤ 2^32)
    (inside : offset + count ≤ arena.size) (bounded : other + length ≤ arena.size)
    (apart : offset + count ≤ other ∨ other + length ≤ offset) :
    (addr base offset).toNat + count ≤ (addr base other).toNat ∨
      (addr base other).toNat + length ≤ (addr base offset).toNat := by
  rcases start_cases fits inside with first | ⟨pos, empty⟩
  · rcases start_cases fits bounded with second | ⟨pos, empty⟩
    · exact apart.imp (fun _ => by omega) (fun _ => by omega)
    · right; omega
  · left; omega

theorem extract_bounds (rep : Represents data base arena) (inside : offset + count ≤ arena.size)
    (bounded : other + count ≤ arena.size) (apart : offset + count ≤ other ∨ other + count ≤ offset) :
    Bounds (addr base offset) (addr base other) count := by
  refine ⟨?_, ?_, separate_intervals rep.fits inside bounded apart⟩
  · simpa only [extract_size inside] using (extract_represents rep inside).fits
  · simpa only [extract_size bounded] using (extract_represents rep bounded).fits

theorem extract_frame (rep : Represents data base arena) (inside : offset + count ≤ arena.size)
    (bounded : other + length ≤ arena.size) (apart : offset + count ≤ other ∨ other + length ≤ offset)
    (frame : ∀ address : UInt32, address.toNat < (addr base other).toNat ∨
      (addr base other).toNat + length ≤ address.toNat → final address = data address) :
    Represents final (addr base offset) (arena.extract offset (offset + count)) := by
  have view := extract_represents rep inside
  refine ⟨view.fits, fun index small => ?_⟩
  have pos := addr_nat view.fits small
  rw [extract_size inside] at small
  have disjoint := separate_intervals rep.fits inside bounded apart
  rw [view.byte index (by rwa [extract_size inside]), frame]
  rcases disjoint with before | after
  · left; omega
  · right; omega

end LeanNative.RV32ArenaViews
