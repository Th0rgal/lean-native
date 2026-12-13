import LeanNative.Proofs.RV32FoldBytesImages

set_option autoImplicit false

namespace LeanNative.RV32FoldBytes

open RV32Leaf RV32Scalar RV32Memory

theorem xor_not_sum : ¬ RV32FoldBytes.Placed sumBytesPC (sumBytesBytes.set 21 0x45) sumBytes := by
  intro claimed
  have actual : RV32FoldBytes.Placed sumBytesPC (sumBytesBytes.set 21 0x45) xorBytes := by
    rv32_fold_bytes xorBytes
  have clash := claimed.unique actual 1 1 ⟨#[1]⟩ (by decide) (by decide)
  rw [sumBytes, xorBytes, dite_eq_right (by decide), dite_eq_right (by decide)] at clash
  change sumBytes 2 0 _ _ = xorBytes 0 0 _ _ at clash
  rw [sumBytes, xorBytes] at clash
  exact (by decide : (2 : UInt32) ≠ 0) clash

private def sample (count : UInt32) : Machine :=
  ⟨⟨sumBytesPC, fun reg => if reg = 10 then 17 else if reg = 11 then count else
    if reg = 12 then 0x100 else 0x400⟩, fun _ => 1⟩

theorem zero_no_read :
    (RV32Permissions.run (image sumBytesPC sumBytesBytes) (fun _ => false) (fun _ => false)
      (steps 0) (sample 0)).map (fun final => (final.cpu.pc, final.cpu.read 10)) = some (0x400, 17) := by
  decide +kernel

theorem denied_second_read :
    let run := RV32Permissions.run (image sumBytesPC sumBytesBytes) (· == 0x101) (fun _ => false)
    (run 9 (sample 2)).isSome = true ∧ run 10 (sample 2) = none := by decide +kernel

end LeanNative.RV32FoldBytes
