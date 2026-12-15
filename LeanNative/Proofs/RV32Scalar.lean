import LeanNative.Proofs.RV32ScalarTactic
import LeanNative.Proofs.RV32Images

set_option autoImplicit false

namespace LeanNative.RV32Kernels

open RV32Scalar

theorem mix_correct : Implements mixPC mixBytes mix := by rv32_scalar
theorem mix2_correct : Implements mix2PC mix2Bytes mix2 := by rv32_scalar
theorem product_correct : Implements productPC productBytes product := by rv32_scalar
theorem minimum_correct : BoundedImplements minimumPC minimumBytes minimum := by rv32_validate
theorem maximum_correct : BoundedImplements maximumPC maximumBytes maximum := by rv32_validate
theorem difference_correct : BoundedImplements differencePC differenceBytes difference := by rv32_validate
theorem cappedSum_correct : BoundedImplements cappedSumPC cappedSumBytes cappedSum := by rv32_validate
theorem mixedMax_correct : BoundedImplements mixedMaxPC mixedMaxBytes mixedMax := by rv32_validate
theorem rotate_correct : BoundedImplements rotatePC rotateBytes rotate := by rv32_validate
theorem maskedRotate_correct : BoundedImplements maskedRotatePC maskedRotateBytes maskedRotate := by rv32_validate
theorem reorder_correct : BoundedImplements reorderPC reorderBytes reorder := by rv32_validate
theorem foldDown_correct : BoundedImplements foldDownPC foldDownBytes foldDown := by rv32_validate
theorem hashDown_correct : BoundedImplements hashDownPC hashDownBytes hashDown := by rv32_validate
theorem seededFold_correct : BoundedImplements seededFoldPC seededFoldBytes seededFold := by rv32_validate
theorem boundedHash_correct : BoundedImplements boundedHashPC boundedHashBytes boundedHash := by rv32_validate

private def shiftedSeed (acc count : UInt32) := foldDown (acc + 18) count

theorem wrong_seed : ¬ FirstExit false seededFoldPC (seededFoldBytes.set 2 0x25) seededFold := by
  intro claimed
  have actual : BoundedImplements seededFoldPC (seededFoldBytes.set 2 0x25) shiftedSeed := by rv32_validate
  have placed : Placed false seededFoldPC (seededFoldBytes.set 2 0x25) shiftedSeed :=
    actual.place (by unfold aligned; decide +kernel) (by decide +kernel) (by decide +kernel)
  have same := claimed.unique placed.firstExit placed.witness (link := 0x400)
    (by unfold aligned; decide) (by decide +kernel)
  have clash := congrFun (congrFun same 0) 0
  simp [seededFold, shiftedSeed, foldDown] at clash

theorem foldDown_placed : Placed imageUsesRVC foldDownPC foldDownBytes foldDown :=
  foldDown_correct.place (by unfold aligned; decide +kernel) (by decide +kernel) (by decide +kernel)

theorem foldDown_firstExit : FirstExit imageUsesRVC foldDownPC foldDownBytes foldDown :=
  foldDown_placed.firstExit

theorem stub_wrong_result : ¬ FirstExit true 0x100 [0x82, 0x80] (fun _ _ => 42) := by
  rintro ⟨_, runs⟩
  let regs : RV32Leaf.Reg → UInt32 := fun reg => if reg = 1 then 0x200 else 0
  let bytes : List UInt8 := [0x82, 0x80]
  let fetch := image 0x100 bytes
  obtain ⟨steps, positive, _, run⟩ := runs regs (by unfold aligned regs; decide) (by unfold regs; decide +kernel)
  obtain ⟨final, ran, _, answer, _, earlier⟩ :=
    run fetch (image_loaded (by decide)) (fun _ => false) (fun _ => 0)
  have first : RV32Memory.run fetch (fun _ => false) 1 ⟨⟨0x100, regs⟩, fun _ => 0⟩ =
      some ⟨⟨0x200, regs⟩, fun _ => 0⟩ := by
    apply RV32Memory.lift_run
    have decoded : RV32Leaf.fetchInst fetch 0x100 = some (.jr 1) := by unfold fetch bytes; decide +kernel
    rw [RV32Leaf.run_next (state := ⟨0x100, regs⟩) decoded]
    simp [RV32Leaf.run, RV32Leaf.execute, RV32Leaf.State.read, regs]
  by_cases more : 1 < steps
  · obtain ⟨middle, _, prefixRun, distinct, _⟩ := earlier 1 more
    cases Option.some.inj (prefixRun.symm.trans first)
    exact distinct rfl
  · have one : steps = 1 := by omega
    rw [one] at ran
    cases Option.some.inj (ran.symm.trans first)
    exact (by decide : (0 : UInt32) ≠ 42) answer

theorem alignment_boundary :
    aligned true 2 ∧ ¬aligned false 2 ∧ ¬aligned true 1 ∧
    widthCheck false [0x2e, 0x85, 0x82, 0x80] = false ∧
    widthCheck false [0x1f, 0, 0, 0] = false ∧
    inferImage 0xfffffffc productBytes = none := by
  unfold aligned
  decide +kernel

theorem rejected_branches :
    inferDecision minimumPC (minimumBytes.set 1 0x68) = none ∧
    inferDecision differencePC (differenceBytes.set 16 0) = none ∧
    branchExtent minimumPC (minimumBytes ++ [0, 0]) 8 = false ∧
    branchExtent differencePC differenceBytes 8 = false := by decide +kernel

theorem wrong_direction :
    (inferDecision minimumPC (minimumBytes.set 1 0x74)).map
      (fun decision => decision.eval (fun reg => if reg = 10 then 1 else 2)) = some 2 ∧
    minimum 1 2 ≠ 2 := by decide +kernel

theorem reversed_minimum : ¬ FirstExit false minimumPC (minimumBytes.set 1 0x74) minimum := by
  intro claimed
  have actual : BoundedImplements minimumPC (minimumBytes.set 1 0x74) maximum := by rv32_validate
  have placed : Placed false minimumPC (minimumBytes.set 1 0x74) maximum :=
    actual.place (by unfold aligned; decide +kernel) (by decide +kernel) (by decide +kernel)
  have same := claimed.unique placed.firstExit placed.witness (link := 0x400)
    (by unfold aligned; decide) (by decide +kernel)
  exact (by decide +kernel : minimum 1 2 ≠ maximum 1 2) (congrFun (congrFun same 1) 2)

theorem loop_extent :
    (inferCounted foldDownPC foldDownBytes).map (checkCounted foldDownPC (foldDownBytes ++ [0, 0])) =
      some false ∧
    (inferCounted foldDownPC foldDownBytes).map (checkCounted foldDownPC foldDownBytes) = some true := by
  decide +kernel

theorem rejected_images :
    inferImage mixPC (mixBytes.set 0 0) = none ∧
    inferImage mixPC (mixBytes.set 0 0x33 |>.set 1 0xc4) = none ∧
    inferImage mixPC (mixBytes.set 13 0x00) = none ∧
    inferImage mixPC (mixBytes.take 15) = none ∧
    inferImage productPC (productBytes ++ [0xff]) = none := by decide +kernel

theorem wrong_operand :
    (inferImage mixPC (mixBytes.set 6 0x65)).map (fun expr => expr.eval (fun reg => if reg = 10 then 1 else 0))
      = some 65 ∧ mix 1 0 ≠ 65 := by decide +kernel

def reroutedPC : UInt32 := 0x20000
def rerouted : List UInt8 := [
  0x63, 0x8c, 0x05, 0x00, 0x33, 0xc5, 0xa5, 0x00, 0x93, 0x82, 0xf5, 0xff,
  0x13, 0x05, 0x75, 0x00, 0x93, 0x85, 0x02, 0x00, 0xe3, 0x98, 0x05, 0xfe,
  0x67, 0x80, 0x00, 0x00]

def minusTwo := rerouted.set 10 0xe5
def plusOneCopy := rerouted.set 18 0x12

theorem rerouted_correct : BoundedImplements reroutedPC rerouted foldDown := by rv32_validate

theorem rejects_mutations :
    (inferCounted reroutedPC rerouted).map (checkCounted reroutedPC rerouted) = some true ∧
    (inferCounted reroutedPC minusTwo).map (countedCode (image reroutedPC minusTwo) reroutedPC) = some true ∧
    (inferCounted reroutedPC minusTwo).map decrements = some false ∧
    (inferCounted reroutedPC minusTwo).map (checkCounted reroutedPC minusTwo) = some false ∧
    (inferCounted reroutedPC plusOneCopy).map decrements = some false := by decide +kernel

end LeanNative.RV32Kernels
