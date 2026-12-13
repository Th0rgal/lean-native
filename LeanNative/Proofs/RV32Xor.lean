import LeanNative.Semantics.RV32Xor
import LeanNative.Tests.RV32Xor

set_option autoImplicit false

namespace LeanNative.RV32Xor

macro "rv32_xor_spec" fn:ident : tactic => `(tactic| (
  intro dst src hd hs
  cases dst with | mk dst =>
    cases src with | mk src =>
      simp only [ByteArray.size] at hd hs
      constructor
      · change ($fn ⟨dst⟩ ⟨src⟩ hd hs).data.size = dst.size
        simp only [$fn:ident, ByteArray.data_set, Array.size_set]
      · intro index
        simp only [$fn:ident, ByteArray.data_set, Array.getElem?_set, ByteArray.get,
          Array.getElem_set, Nat.reduceEqDiff, ite_false]
        repeat' first | rfl | exact UInt8.xor_comm _ _ | omega | split |
          (subst index; simp (disch := omega) [Array.getElem?_eq_getElem])
))

macro "rv32_xor" fn:ident : tactic => `(tactic| (
  apply source_correct
  · rv32_xor_spec $fn
  · decide +kernel
))

private def swapped (dst src : ByteArray) (hd : 0 < dst.size) (hs : 0 < src.size) :=
  dst.set 0 (src.get 0 hs ^^^ dst.get 0 hd) hd

theorem swapped_spec : Xors 0 swapped := by rv32_xor_spec swapped

end LeanNative.RV32Xor
