import LeanNative.Proofs.RV32BufferImages

set_option autoImplicit false

namespace LeanNative.RV32Buffers

open RV32Leaf RV32Memory RV32CopyRange RV32Scalar

private def sample : Machine :=
  ⟨⟨copyOnePC, fun reg => if reg = 11 then 0x100 else 0x200⟩,
    fun address => if address = 0x100 then 0x52 else 0⟩

private def writes (address : UInt32) := address == 0x200 || address == 0x201

private theorem observed {bytes : List UInt8} {fn : Kernel 0}
    (verified : Implements copyOnePC bytes 0 fn) :
    (RV32Permissions.run (image copyOnePC bytes) (· == 0x100) writes 3 sample).map
      (fun state => state.data 0x200) =
      (fn ⟨#[0]⟩ ⟨#[0x52]⟩ (by decide) (by decide)).data[0]? := by
  have dst : Represents sample.data (sample.cpu.read 10) ⟨#[0]⟩ := by
    refine ⟨by decide, ?_⟩
    intro index small
    change index < 1 at small
    have : index = 0 := by omega
    subst index
    rfl
  have src : Represents sample.data (sample.cpu.read 11) ⟨#[0x52]⟩ := by
    refine ⟨by decide, ?_⟩
    intro index small
    change index < 1 at small
    have : index = 0 := by omega
    subst index
    rfl
  obtain ⟨final, ran, _, target, _, size, output, _⟩ :=
    verified.2 _ verified.1 sample rfl (· == 0x100) writes _ _ (by decide) (by decide)
      dst src (by unfold Separate; decide) (by intro index small; cases Nat.eq_zero_of_le_zero small; decide)
  rw [target] at output
  rw [show 3 = (0 + 1) * 2 + 1 from rfl, ran, Option.map_some]
  exact (output.byte 0 (by rw [size]; decide)).symm

theorem wrong_store : ¬ Implements copyOnePC (copyOneBytes.set 4 0xa3) 0 copyOne := by
  intro claimed
  have mismatch := observed claimed
  revert mismatch
  decide +kernel

theorem wrong_definition : ¬ Implements copyOnePC copyOneBytes 0 (fun dst _ _ _ => dst) := by
  intro claimed
  have mismatch := observed claimed
  revert mismatch
  decide +kernel

private def pair (pc : UInt32) : Machine :=
  ⟨{sample.cpu with pc}, fun address => if address = 0x200 || address = 0x201 then 0 else 0x52⟩

private theorem second {pc : UInt32} {bytes : List UInt8} {last : Nat} {fn : Kernel last}
    (verified : Implements pc bytes last fn) (small : last < 2) :
    (RV32Permissions.run (image pc bytes) (fun _ => true) writes ((last + 1) * 2 + 1) (pair pc)).map
      (fun state => state.data 0x201) =
      (fn ⟨#[0, 0]⟩ ⟨#[0x52, 0x52]⟩ small small).data[1]? := by
  have dst : Represents (pair pc).data ((pair pc).cpu.read 10) ⟨#[0, 0]⟩ := by
    refine ⟨by change 0x200 + 2 ≤ 2^32; decide, ?_⟩
    intro index bound
    change index < 2 at bound
    rcases (by omega : index = 0 ∨ index = 1) with rfl | rfl <;> rfl
  have src : Represents (pair pc).data ((pair pc).cpu.read 11) ⟨#[0x52, 0x52]⟩ := by
    refine ⟨by change 0x100 + 2 ≤ 2^32; decide, ?_⟩
    intro index bound
    change index < 2 at bound
    rcases (by omega : index = 0 ∨ index = 1) with rfl | rfl <;> rfl
  obtain ⟨final, ran, _, target, _, size, output, _⟩ :=
    verified.2 _ verified.1 (pair pc) rfl (fun _ => true) writes
      ⟨#[0, 0]⟩ ⟨#[0x52, 0x52]⟩ small small dst src
      (Or.inr (by change 0x100 + 2 ≤ 0x200; decide)) (by
        intro index bound
        rcases (by omega : index = 0 ∨ index = 1) with rfl | rfl <;> exact ⟨rfl, rfl⟩)
  rw [target] at output
  rw [ran, Option.map_some]
  exact (output.byte 1 (by rw [size]; decide)).symm

theorem suffix_clobber : ¬ Implements copyOnePC copyOneBytes 0 (fun _ src _ _ => src) := by
  intro claimed
  have mismatch := second claimed (by decide)
  revert mismatch
  decide +kernel

theorem partial_prefix : ¬ Implements copyTwoPC copyTwoBytes 1
    (fun dst src hd hs => copyOne dst src (by omega) (by omega)) := by
  intro claimed
  have mismatch := second claimed (by decide)
  revert mismatch
  decide +kernel

theorem invalid_placement :
    (¬ Placed 2 copyOneBytes 0 copyOne) ∧
    (¬ Placed 0xfffffffc copyOneBytes 0 copyOne) ∧
    (¬ Placed copyOnePC (copyOneBytes ++ [0, 0, 0, 0]) 0 copyOne) ∧
    (¬ Placed copyOnePC (copyOneBytes.take 8 ++ [0x82, 0x80, 0, 0]) 0 copyOne) := by
  refine ⟨fun placed => ?_, fun placed => ?_, fun placed => ?_, fun placed => ?_⟩
  · have := placed.entry; revert this; decide +kernel
  · have := placed.fits; revert this; decide +kernel
  · have := placed.extent; revert this; decide +kernel
  · have := placed.widths; revert this; decide +kernel

theorem rejected_images :
    checkImage copyTwoPC (copyTwoBytes.set 10 5) 1 = false ∧
    checkImage copyFourPC (copyFourBytes.set 33 0) 3 = false ∧
    checkImage copyOnePC (copyOneBytes ++ [0, 0, 0, 0]) 0 = false ∧
    checkImage 0xfffffffc copyOneBytes 0 = false ∧
    checkImage 2 copyOneBytes 0 = false := by decide +kernel

theorem second_store_denied :
    RV32Permissions.run (image copyTwoPC copyTwoBytes) (fun _ => true) (· == 0x200) 5
      (pair copyTwoPC) = none := by
  have bounds : Bounds ((pair copyTwoPC).cpu.read 11) ((pair copyTwoPC).cpu.read 10) 2 := by
    constructor <;> decide +kernel
  apply (copyTwo_placed.failure _ copyTwo_correct.1 (pair copyTwoPC) rfl bounds _ _).mpr
  exact ⟨1, by decide, Or.inr (by decide +kernel)⟩

private def surrounding := image copyOnePC (copyOneBytes ++ [0x13, 0, 0, 0])

private def backedSample : Machine :=
  ⟨⟨copyOnePC, fun reg => if reg = 1 then 0x2000c else sample.cpu.regs reg⟩,
    fun address => (surrounding address).getD (sample.data address)⟩

theorem protected_example :
    ∃ final : Machine, RV32Permissions.run surrounding (· == 0x100) writes 3
      backedSample = some final ∧ final.data 0x200 = 0x52 ∧ final.cpu.pc = 0x2000c ∧
      CodeBacked surrounding writes final.data := by
  have loaded : Loaded surrounding copyOnePC copyOneBytes := by
    simp only [copyOneBytes, Loaded]
    decide +kernel
  have backed : CodeBacked surrounding writes backedSample.data := by
    intro address byte mapped
    constructor
    · by_cases first : address = 0x200
      · subst address; contradiction
      by_cases second : address = 0x201
      · subst address; contradiction
      simp [writes, first, second]
    · simp [backedSample, mapped]
  have dst : Represents backedSample.data (backedSample.cpu.read 10) ⟨#[0]⟩ := by
    refine ⟨by decide, ?_⟩
    intro index small
    change index < 1 at small
    cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    rfl
  have src : Represents backedSample.data (backedSample.cpu.read 11) ⟨#[0x52]⟩ := by
    refine ⟨by decide, ?_⟩
    intro index small
    change index < 1 at small
    cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    rfl
  obtain ⟨final, ran, ret, _, _, _, _, _, copied, preserved, _⟩ :=
    copyOne_correct.protected_run loaded backedSample rfl (by unfold aligned; decide)
      (· == 0x100) writes backed _ _ (by decide) (by decide) dst src (by unfold Separate; decide)
      (by intro index small; cases Nat.eq_zero_of_le_zero small; decide)
  exact ⟨final, ran, copied.copied 0 (by decide), ret, preserved⟩

end LeanNative.RV32Buffers
