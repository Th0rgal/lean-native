import LeanNative.Proofs.RV32FoldBytesImages

set_option autoImplicit false

namespace LeanNative.RV32FoldBytes

open RV32Leaf RV32Scalar RV32Memory

theorem xor_not_sum : ¬ RV32FoldBytes.Placed sumBytesPC (sumBytesBytes.set 21 0x45) sumBytes := by
  intro claimed
  have actual : RV32FoldBytes.Placed sumBytesPC (sumBytesBytes.set 21 0x45) xorBytes := by
    rv32_fold_bytes xorBytes
  have clash := claimed.unique actual 1 1 ⟨#[1]⟩ (by decide)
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

private def secondOnly (address : UInt32) : Bool := decide (address = 0x101)

private def bothBytes (address : UInt32) : Bool := decide (address = 0x100 ∨ address = 0x101)

theorem denied_second_read :
    let run := RV32Permissions.run (image sumBytesPC sumBytesBytes) secondOnly (fun _ => false)
    (run 9 (sample 2)).isSome = true ∧ run 10 (sample 2) = none := by
  refine ⟨?_, Option.isNone_iff_eq_none.mp ?_⟩ <;> decide +kernel

theorem mapped_reads {fetch : Fetch} (mapped : Loaded fetch sumBytesPC sumBytesBytes) :
    (RV32Permissions.run fetch bothBytes
      (fun _ => false) (steps 2) (sample 2)).isSome = true := by
  apply Option.isSome_iff_ne_none.mpr
  intro failed
  obtain ⟨index, inside, denied⟩ := (sumBytes_placed.failure mapped (sample 2).cpu.regs
    (sample 2).data bothBytes (fun _ => false)).mp failed
  change index < 2 at inside
  match index with
  | 0 => contradiction
  | 1 => contradiction
  | _ + 2 => omega

theorem mapped_denied {fetch : Fetch} (mapped : Loaded fetch sumBytesPC sumBytesBytes) :
    RV32Permissions.run fetch secondOnly (fun _ => false) (steps 2) (sample 2) = none := by
  exact (sumBytes_placed.failure mapped (sample 2).cpu.regs (sample 2).data secondOnly
    (fun _ => false)).mpr ⟨0, by decide, rfl⟩

private def boundaryRegs (reg : Reg) : UInt32 :=
  if reg = 12 then 0xfffffffe else (sample 2).cpu.regs reg

theorem mapped_prefix {fetch : Fetch} (mapped : Loaded fetch sumBytesPC sumBytesBytes) :
    ∃ final : State, RV32Permissions.run fetch (fun _ => true) (fun _ => false) (steps 2)
      ⟨⟨sumBytesPC, boundaryRegs⟩, fun _ => 1⟩ = some ⟨final, fun _ => 1⟩ ∧ final.read 10 = 19 := by
  let src : ByteArray := ⟨#[1, 1, 99]⟩
  have rep : PrefixRep (fun _ => 1) 0xfffffffe src 2 := by
    refine ⟨by decide, ?_⟩
    intro index inside
    have small : index < 2 := Nat.lt_succ_of_le inside
    match index with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega
  obtain ⟨final, ran, _, answer, _⟩ := sumBytes_placed.execution fetch mapped boundaryRegs
    (fun _ => 1) src (by change 2 ≤ 3; decide) rep (by unfold aligned; decide)
    (fun _ => true) (fun _ => false) (fun _ _ => rfl)
  refine ⟨final, ran, answer.trans ?_⟩
  change sumBytes 17 2 src (by change 2 ≤ 3; decide) = 19
  rw [sumBytes, dite_eq_right (by decide)]
  change sumBytes 18 1 src (by change 1 ≤ 3; decide) = 19
  rw [sumBytes, dite_eq_right (by decide)]
  change sumBytes 19 0 src (by change 0 ≤ 3; decide) = 19
  rw [sumBytes]; rfl

end LeanNative.RV32FoldBytes
