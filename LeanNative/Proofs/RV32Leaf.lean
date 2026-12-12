import LeanNative.Semantics.RV32Leaf

set_option autoImplicit false

namespace LeanNative.RV32Leaf

def compareCode : Code := ⟨0x33, 0xb5, 0xa5, 0, 0x82, 0x80⟩

def exampleState : State := ⟨0, fun reg => if reg = 10 then 0xffffffff else 4⟩

def image (code : Code) : Fetch := fun addr => code.bytes[addr.toNat]?

theorem compare_witness : Returns (image compareCode) 2 exampleState 1 := by
  have valid : Valid compareCode .sltu 11 10 := by decide +kernel
  have loaded : Loaded (image compareCode) exampleState.pc compareCode.bytes := by
    simp only [compareCode, Code.bytes, Loaded]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  exact validate valid _ _ (by decide) loaded

theorem reversed_operands : ¬ Returns (image ⟨0x33, 0x35, 0xb5, 0, 0x82, 0x80⟩) 2 exampleState 1 := by
  let code : Code := ⟨0x33, 0x35, 0xb5, 0, 0x82, 0x80⟩
  have valid : Valid code .sltu 10 11 := by decide +kernel
  have loaded : Loaded (image code) exampleState.pc code.bytes := by
    simp only [code, Code.bytes, Loaded]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨actual, ran, _, value, _⟩ := validate valid _ _ (by decide) loaded
  rintro ⟨claimed, other, _, wrong, _⟩
  have same := Option.some.inj (ran.symm.trans other)
  rw [← same, value] at wrong
  revert wrong
  decide +kernel

theorem invalid_return : ¬ Valid { compareCode with ret1 := 0x90 } .sltu 11 10 := by decide +kernel

theorem missing_byte : run (fun pc => if pc = 5 then none else image compareCode pc) 2 exampleState = none := by
  rfl

end LeanNative.RV32Leaf
