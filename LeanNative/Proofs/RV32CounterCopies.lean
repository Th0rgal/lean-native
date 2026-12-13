import LeanNative.Proofs.RV32Scalar

set_option autoImplicit false

namespace LeanNative.RV32Kernels

open RV32Scalar

def reroutedMv : List UInt8 :=
  (rerouted.take 16).set 1 0x8b ++ [0x96, 0x85, 0xe3, 0x99, 0x05, 0xfe] ++ rerouted.drop 24

def preCopy : List UInt8 :=
  rerouted.set 10 0x05 |>.set 11 0x00 |>.set 18 0xf2 |>.set 19 0xff

def preCopyMinusTwo := preCopy.set 18 0xe2

theorem reroutedMv_correct : BoundedImplements reroutedPC reroutedMv foldDown := by rv32_validate

theorem preCopy_correct : BoundedImplements reroutedPC preCopy foldDown := by rv32_validate

theorem counter_copy_checks :
    (inferCounted reroutedPC reroutedMv).map (checkCounted reroutedPC reroutedMv) = some true ∧
    (inferCounted reroutedPC preCopy).map (checkCounted reroutedPC preCopy) = some true ∧
    (inferCounted reroutedPC preCopyMinusTwo).map
      (countedCode (image reroutedPC preCopyMinusTwo) reroutedPC) = some true ∧
    (inferCounted reroutedPC preCopyMinusTwo).map decrements = some false ∧
    (inferCounted reroutedPC preCopyMinusTwo).map
      (checkCounted reroutedPC preCopyMinusTwo) = some false := by decide +kernel

end LeanNative.RV32Kernels
