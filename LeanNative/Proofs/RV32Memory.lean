import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanNative.RV32Memory

private def image : RV32Leaf.Fetch := fun addr =>
  ([0xa3, 0x0f, 0xb5, 0xfe] : List UInt8)[addr.toNat]?

private def initial : Machine :=
  ⟨⟨0, fun reg => if reg = 10 then 32 else 0x1234⟩, fun _ => 0xff⟩

theorem store_witness :
    (step image (· == 31) initial).map (fun final =>
      (final.cpu.pc, final.data 30, final.data 31, final.data 32)) = some (4, 255, 52, 255) := by
  decide +kernel

theorem store_denied : step image (· == 32) initial = none := by
  exact Option.isNone_iff_eq_none.mp (by decide +kernel)

theorem store_mutant :
    (step (fun addr => if addr = 1 then some 0x1f else image addr) (fun _ => true) initial).isNone = true := by
  decide +kernel

end LeanNative.RV32Memory
