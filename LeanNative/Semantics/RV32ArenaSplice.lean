import LeanNative.Semantics.RV32Buffers

set_option autoImplicit false

namespace LeanNative.RV32ArenaViews

open RV32Memory RV32CopyRange RV32Buffers

def splice (arena : ByteArray) (offset : Nat) (replacement : ByteArray) : ByteArray :=
  ⟨(arena.data.toList.take offset ++
    (replacement.data.toList ++ arena.data.toList.drop (offset + replacement.size))).toArray⟩

variable {arena replacement : ByteArray} {offset index : Nat}

theorem splice_size (fits : offset + replacement.size ≤ arena.size) :
    (splice arena offset replacement).size = arena.size := by
  simp only [splice, ByteArray.size, List.size_toArray, List.length_append, List.length_take,
    List.length_drop, Array.length_toList]
  change offset + replacement.data.size ≤ arena.data.size at fits
  omega

theorem splice_byte (fits : offset + replacement.size ≤ arena.size) (index : Nat) :
    (splice arena offset replacement).data[index]? =
      if offset ≤ index ∧ index < offset + replacement.size then replacement.data[index - offset]?
      else arena.data[index]? := by
  have start : (arena.data.toList.take offset).length = offset := by
    rw [List.length_take, Array.length_toList]
    exact Nat.min_eq_left (show offset ≤ arena.data.size from Nat.le_trans (Nat.le_add_right ..) fits)
  simp only [splice, List.getElem?_toArray]
  by_cases below : index < offset
  · rw [List.getElem?_append_left (by rw [start]; exact below), List.getElem?_take,
      ite_eq_left below, Array.getElem?_toList, ite_eq_right (fun h => Nat.not_le_of_lt below h.1)]
  rw [List.getElem?_append_right (by rw [start]; omega), start]
  have length : replacement.data.toList.length = replacement.size := Array.length_toList
  by_cases inside : index < offset + replacement.size
  · rw [List.getElem?_append_left (by rw [length]; omega), Array.getElem?_toList,
      ite_eq_left ⟨Nat.le_of_not_lt below, inside⟩]
  rw [List.getElem?_append_right (by rw [length]; omega), length, List.getElem?_drop,
    show offset + replacement.size + (index - offset - replacement.size) = index by omega,
    Array.getElem?_toList, ite_eq_right (fun h => inside h.2)]

theorem addr_offset (base : UInt32) (offset index : Nat) :
    addr (addr base offset) index = addr base (offset + index) := by
  rw [addr, addr, addr, UInt32.ofNat_add, UInt32.add_assoc]

theorem splice_represents {data final : Bytes} {base : UInt32}
    (initial : Represents data base arena) (fits : offset + replacement.size ≤ arena.size)
    (written : Represents final (addr base offset) replacement)
    (frame : ∀ address, (∀ index < replacement.size, address ≠ addr (addr base offset) index) →
      final address = data address) : Represents final base (splice arena offset replacement) := by
  refine ⟨by rw [splice_size fits]; exact initial.fits, fun index inside => ?_⟩
  rw [splice_size fits] at inside
  rw [splice_byte fits]
  split
  · rw [written.byte _ (by omega), addr_offset, Nat.add_sub_of_le (by omega)]
  · rename_i outside
    rw [initial.byte index inside, frame]
    intro other small same
    rw [addr_offset] at same
    have eq := congrArg UInt32.toNat same
    rw [addr_nat initial.fits inside, addr_nat initial.fits (show offset + other < arena.size by omega)] at eq
    exact outside ⟨by omega, by omega⟩

end LeanNative.RV32ArenaViews
