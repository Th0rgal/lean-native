import LeanNative.Semantics.RV32Buffers
import LeanNative.Tests.RV32Buffers

set_option autoImplicit false

namespace LeanNative.RV32Buffers

macro "rv32_buffer_spec" fn:ident : tactic => `(tactic| (
  intro dst src hd hs
  cases dst with | mk dst =>
    cases src with | mk src =>
      simp only [ByteArray.size] at hd hs
      constructor
      · change ($fn ⟨dst⟩ ⟨src⟩ hd hs).data.size = dst.size
        simp only [$fn:ident, ByteArray.data_set, Array.size_set]
      · intro index
        simp only [$fn:ident, ByteArray.data_set, Array.getElem?_set, ByteArray.get]
        repeat' first | rfl | omega | split | (subst index; rw [Array.getElem?_eq_getElem (by omega)])
))

macro "rv32_buffer" fn:ident : tactic => `(tactic| (
  first | apply placed_correct | apply source_correct
  · rv32_buffer_spec $fn
  · decide +kernel
))

theorem wrong_source : ¬ Copies 1 (fun dst _ _ _ => dst) := by
  intro same
  have wrong := (same ⟨#[0, 0]⟩ ⟨#[1, 2]⟩ (by decide) (by decide)).2 0
  exact (by decide : ¬((#[0, 0] : Array UInt8)[0]? = (#[1, 2] : Array UInt8)[0]?)) wrong

end LeanNative.RV32Buffers
