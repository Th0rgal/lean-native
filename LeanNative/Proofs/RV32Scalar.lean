import LeanNative.Proofs.RV32ScalarTactic
import LeanNative.Proofs.RV32Images

set_option autoImplicit false

namespace LeanNative.RV32Kernels

open RV32Scalar

theorem mix_correct : Implements mixPC mixBytes mix := by rv32_scalar
theorem mix2_correct : Implements mix2PC mix2Bytes mix2 := by rv32_scalar
theorem product_correct : Implements productPC productBytes product := by rv32_scalar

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
