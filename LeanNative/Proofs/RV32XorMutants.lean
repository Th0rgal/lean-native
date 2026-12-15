import LeanNative.Proofs.RV32XorImages
import LeanNative.Semantics.RV32XorDenied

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

private def surrounding := image xorTwoPC (xorTwoBytes ++ [0x13, 0, 0, 0])

private def writes (address : UInt32) := address == 0x100 || address == 0x101
private def reads (address : UInt32) := writes address || address == 0x200 || address == 0x201

private def pair : Machine :=
  ⟨⟨xorTwoPC, fun reg => if reg = 10 then 0x100 else if reg = 11 then 0x200 else 0x20024⟩,
    fun address => (surrounding address).getD (
      if address = 0x100 then 3 else if address = 0x101 then 0xa5 else if address = 0x102 then 0x77
      else if address = 0x200 then 5 else if address = 0x201 then 0x3c else 0x88)⟩

theorem partial_write_before_denial :
    let onlyFirst : Writable := (· == 0x100)
    (RV32Permissions.run surrounding reads onlyFirst 7 pair).map
      (fun state => (state.data 0x100, state.data 0x101)) = some (6, 0xa5) ∧
    RV32Permissions.run surrounding reads onlyFirst 8 pair = none ∧
    RV32Permissions.run surrounding reads onlyFirst 9 pair = none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have loaded : Loaded surrounding xorTwoPC xorTwoBytes := by
    simp only [xorTwoBytes, Loaded]
    decide +kernel
  apply (xor_failure (last := 1) (start := pair) loaded rfl (by decide +kernel)).mpr
  intro permitted
  exact Bool.false_ne_true (permitted 1 (by decide)).2.2

theorem protected_two :
    RV32CopyRange.CodeBacked surrounding writes pair.data ∧
    surrounding 0x20024 = some 0x13 ∧
    reads 0x102 = false ∧ reads 0x202 = false ∧ writes 0x102 = false ∧ writes 0x202 = false ∧
    ∃ final : Machine, RV32Permissions.FirstExit surrounding xorTwoPC xorTwoBytes reads writes 9 pair final ∧
      final.cpu.pc = 0x20024 ∧ final.cpu.read 10 = 0x100 ∧
      Represents final.data 0x100 ⟨#[6, 0x99, 0x77]⟩ ∧ Represents final.data 0x200 ⟨#[5, 0x3c, 0x88]⟩ ∧
      final.data 0x102 = pair.data 0x102 ∧ final.data 0x202 = pair.data 0x202 ∧
      RV32CopyRange.CodeBacked surrounding writes final.data := by
  have loaded : Loaded surrounding xorTwoPC xorTwoBytes := by
    simp only [xorTwoBytes, Loaded]
    decide +kernel
  have backed : RV32CopyRange.CodeBacked surrounding writes pair.data := by
    intro address byte mapped
    constructor
    · by_cases first : address = 0x100
      · subst address; contradiction
      by_cases second : address = 0x101
      · subst address; contradiction
      simp [writes, first, second]
    · simp [pair, mapped]
  have dst : Represents pair.data (pair.cpu.read 10) ⟨#[3, 0xa5, 0x77]⟩ := by
    refine ⟨by decide, ?_⟩
    intro index small
    change index < 3 at small
    rcases (by omega : index = 0 ∨ index = 1 ∨ index = 2) with rfl | rfl | rfl <;> decide +kernel
  have src : Represents pair.data (pair.cpu.read 11) ⟨#[5, 0x3c, 0x88]⟩ := by
    refine ⟨by decide, ?_⟩
    intro index small
    change index < 3 at small
    rcases (by omega : index = 0 ∨ index = 1 ∨ index = 2) with rfl | rfl | rfl <;> decide +kernel
  have access : Access pair reads writes 1 := by
    intro index small
    rcases (by omega : index = 0 ∨ index = 1) with rfl | rfl <;> decide +kernel
  obtain ⟨final, exit, pointer, _, output, source, frame, preserve⟩ :=
    xorTwo_placed.firstExit loaded rfl (by unfold aligned; decide) (by decide +kernel)
      (by decide) (by decide) dst src (by unfold Separate; decide) access
  rw [pointer] at output
  exact ⟨backed, by decide +kernel, rfl, rfl, rfl, rfl, final, exit, exit.2.1, pointer,
    output, source, frame _ (by decide), frame _ (by decide), preserve backed⟩

private def scans (code : List UInt8) (expected : RV32Transform.Plan) :=
  RV32Transform.scan (image xorTwoPC code) 2 expected 8 xorTwoPC (fun _ => none) 0

private def staleSource := ((xorTwoBytes.set 8 0xb3).set 9 0xc5).set 14 0xb5

theorem stale_a1 :
    scans ((xorTwoBytes.set 8 0xb3).set 14 0xd5) (plan 2) = true ∧
    scans staleSource (plan 2) = false := by decide +kernel

private def crossIndex (index : Nat) := [0, 2 + index]

private def lateRead := ((xorTwoBytes.set 16 0x83).set 18 0x05).set 26 0xd5

private def earlyRead := lateRead.take 12 ++ (lateRead.drop 16).take 4 ++
  (lateRead.drop 12).take 4 ++ lateRead.drop 20

theorem post_store_read :
    scans earlyRead crossIndex = true ∧
    scans lateRead crossIndex = false := by decide +kernel

end LeanNative.RV32Xor
