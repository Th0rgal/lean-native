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

theorem foldDown_placed : Placed imageUsesRVC foldDownPC foldDownBytes foldDown :=
  foldDown_correct.place (by unfold aligned; decide +kernel) (by decide +kernel) (by decide +kernel)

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

theorem rejected_images :
    inferImage mixPC (mixBytes.set 0 0) = none ∧
    inferImage mixPC (mixBytes.set 0 0x33 |>.set 1 0xc4) = none ∧
    inferImage mixPC (mixBytes.set 13 0x00) = none ∧
    inferImage mixPC (mixBytes.take 15) = none ∧
    inferImage productPC (productBytes ++ [0xff]) = none := by decide +kernel

theorem wrong_operand :
    (inferImage mixPC (mixBytes.set 6 0x65)).map (fun expr => expr.eval (fun reg => if reg = 10 then 1 else 0))
      = some 65 ∧ mix 1 0 ≠ 65 := by decide +kernel

end LeanNative.RV32Kernels
