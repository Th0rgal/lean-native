import LeanNative.Proofs.RV32ChecksumImages

set_option autoImplicit false

namespace LeanNative.RV32Checksum

open RV32Leaf RV32Scalar RV32Memory

private def initial : State := ⟨checksumTwoPC, fun reg => if reg = 10 then 0x100 else 0x400⟩
private def memory : Bytes := fun address => if address = 0x100 then 3 else if address = 0x101 then 5 else 7
private def readable : Writable := fun address => address == 0x100 || address == 0x101
private def src : ByteArray := ⟨#[3, 5, 7]⟩

theorem two_runs : Returns (image checksumTwoPC checksumTwoBytes) readable (fun _ => false)
    initial initial memory 4 (checksumTwo src (by decide)) := by
  apply checksumTwo_placed.execution _ checksumTwo_placed.witness initial rfl (by unfold aligned; decide)
  · refine ⟨by decide, ?_⟩
    intro index small
    change index < 3 at small
    rcases (by omega : index = 0 ∨ index = 1 ∨ index = 2) with rfl | rfl | rfl <;> decide +kernel
  · intro index small
    rcases (by omega : index = 0 ∨ index = 1) with rfl | rfl <;> decide +kernel

theorem internal_link : ¬ ∃ final, RV32Permissions.FirstExit (image checksumTwoPC checksumTwoBytes)
    checksumTwoPC checksumTwoBytes readable (fun _ => false) 4
    ⟨⟨checksumTwoPC, fun reg => if reg = 10 then 0x100 else checksumTwoPC + 4⟩, memory⟩ final := by
  rintro ⟨final, _, ret, outside, _⟩
  rw [ret] at outside
  revert outside
  decide +kernel

theorem duplicate_read : ¬ Returns (image checksumTwoPC (checksumTwoBytes.set 6 0x05))
    readable (fun _ => false) initial initial memory 4 (checksumTwo src (by decide)) := by
  rintro ⟨final, ran, _, value, _⟩
  have wrong : (RV32Permissions.run (image checksumTwoPC (checksumTwoBytes.set 6 0x05))
      readable (fun _ => false) 4 ⟨initial, memory⟩).map (fun state => state.cpu.read 10) = some 0 := by
    decide +kernel
  rw [ran, Option.map_some] at wrong
  exact (by decide +kernel : checksumTwo src (by decide) ≠ 0) (value.symm.trans (Option.some.inj wrong))

theorem rejected : checkImage checksumTwoPC (checksumTwoBytes.set 6 0x05) 1 = false ∧
    checkImage checksumTwoPC (checksumTwoBytes.set 9 0x65) 1 = false ∧
    checkImage checksumTwoPC (checksumTwoBytes.set 10 0x55) 1 = false ∧
    checkImage checksumTwoPC (checksumTwoBytes.set 0 0x03) 1 = false := by decide +kernel

end LeanNative.RV32Checksum
