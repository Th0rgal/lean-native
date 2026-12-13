import LeanNative.Proofs.RV32XorImages

set_option autoImplicit false

namespace LeanNative.RV32Xor

open RV32Leaf RV32Scalar RV32Memory RV32Buffers

private def sample : Machine :=
  ⟨⟨xorOnePC, fun reg => if reg = 10 then 0x100 else if reg = 11 then 0x200 else 0x400⟩,
    fun address => if address = 0x100 then 3 else 5⟩

private def observed (bytes : List UInt8) :=
  (RV32Permissions.run (image xorOnePC bytes) (fun address => address == 0x100 || address == 0x200)
    (· == 0x100) 5 sample).map (fun final => final.data 0x100)

theorem concrete {bytes : List UInt8} (checked : Placed xorOnePC bytes 0 xorOne) :
    observed bytes = some 6 := by
  have dst : Represents sample.data (sample.cpu.read 10) ⟨#[3]⟩ := by
    refine ⟨by decide, ?_⟩
    intro index small
    change index < 1 at small
    cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    rfl
  have src : Represents sample.data (sample.cpu.read 11) ⟨#[5]⟩ := by
    refine ⟨by decide, ?_⟩
    intro index small
    change index < 1 at small
    cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    rfl
  obtain ⟨final, ran, _, pointer, _, output, _⟩ := checked.execution _ checked.witness sample rfl
    (by unfold aligned; decide) (fun address => address == 0x100 || address == 0x200) (· == 0x100)
    _ _ (by decide) (by decide) dst src (by unfold Separate; decide)
    (by intro index small; cases Nat.eq_zero_of_le_zero small; decide)
  rw [pointer] at output
  unfold observed
  rw [show 5 = (0 + 1) * 4 + 1 from rfl, ran, Option.map_some]
  exact (output.byte 0 (by decide)).symm

theorem one_runs : observed xorOneBytes = some 6 := concrete xorOne_placed

theorem or_not_xor : ¬ Placed xorOnePC (xorOneBytes.set 9 0xe5) 0 xorOne := by
  intro claimed
  have wrong : observed (xorOneBytes.set 9 0xe5) = some 7 := by decide +kernel
  rw [concrete claimed] at wrong
  contradiction

theorem wrong_source : ¬ Placed xorOnePC xorOneBytes 0 (fun dst _ _ _ => dst) := by
  intro claimed
  have wrong := (claimed.xors ⟨#[3]⟩ ⟨#[5]⟩ (by decide) (by decide)).2 0
  revert wrong
  decide +kernel

end LeanNative.RV32Xor
