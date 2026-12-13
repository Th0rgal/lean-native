import LeanNative.Semantics.RV32Checksum
import LeanNative.Tests.RV32Checksum

set_option autoImplicit false

namespace LeanNative.RV32Checksum

theorem get_eq_getD (src : ByteArray) (index : Nat) (hs : index < src.size) :
    src.get index hs = src.data[index]?.getD 0 := by
  rw [Array.getElem?_eq_getElem (show index < src.data.size from hs)]
  rfl

macro "rv32_checksum" fn:ident : tactic => `(tactic| (
  apply source_correct
  · intro src hs
    unfold $fn evalOffsets byte
    rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, UInt32.zero_xor]
    simp only [get_eq_getD]
    first
    | rfl
    | simp only [List.range, List.range.loop, List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil, Nat.reduceSucc]
      ac_rfl
  · decide +kernel
))

theorem coverage_order : covers [5, 2, 7, 0, 3, 6, 1, 4] 8 = true ∧
    covers [5, 2, 7, 0, 3, 6, 1, 5] 8 = false := by decide +kernel

end LeanNative.RV32Checksum
