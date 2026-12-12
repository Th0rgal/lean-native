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

private def stackImage : RV32Leaf.Fetch := fun addr =>
  ([0x06, 0xc6, 0x32, 0x44] : List UInt8)[addr.toNat]?

private def stackStart (sp : UInt32) : Machine :=
  ⟨⟨0, fun reg => if reg = 2 then sp else if reg = 1 then 0x12345678 else 0⟩, fun _ => 0xff⟩

theorem stack_roundtrip :
    (run stackImage (fun _ => true) 2 (stackStart 16)).map (fun final =>
      (final.cpu.read 8, final.data 28, final.data 31, final.data 32)) = some (0x12345678, 120, 18, 255) := by
  decide +kernel

theorem stack_reject :
    (step stackImage (· != 31) (stackStart 16)).isNone = true ∧
    (step stackImage (fun _ => true) (stackStart 17)).isNone = true ∧
    stackAt (fun addr => ([2, 64] : List UInt8)[addr.toNat]?) 0 = none := by decide +kernel

theorem stack_offset_mutant :
    (run (fun addr => if addr = 2 then some 0x22 else stackImage addr) (fun _ => true) 2
      (stackStart 16)).map (fun final => final.cpu.read 8) = some 0xffffffff := by decide +kernel

end LeanNative.RV32Memory
