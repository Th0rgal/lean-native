import LeanNative.Proofs.RV32ScalarTactic
import LeanNative.Proofs.RV32Images

set_option autoImplicit false

namespace LeanNative.RV32LoopWrappers

open RV32Kernels RV32Scalar

def foldWith (step acc count : UInt32) : UInt32 :=
  if more : count = 0 then acc else foldWith step ((acc ^^^ count) + step) (count - 1)
termination_by count.toNat
decreasing_by
  have nz : count.toNat ≠ 0 := fun eq => more (UInt32.toNat_inj.mp eq)
  have positive : 1 ≤ count := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ count.toNat; omega)
  rw [UInt32.toNat_sub_of_le _ _ positive]
  change count.toNat - 1 < count.toNat
  omega

def direct (acc count : UInt32) := foldDown acc count
def fixed := foldWith 7
def seeded (acc count : UInt32) := foldWith 7 (acc + 17) count
def bridge (step acc count : UInt32) := foldWith step acc count
def viaBridge (acc count : UInt32) := bridge 7 acc count
def nested (acc count : UInt32) :=
  let initial := acc + 17
  viaBridge initial count
def alias := viaBridge

theorem direct_ok : BoundedImplements foldDownPC foldDownBytes direct := by rv32_validate
theorem fixed_ok : BoundedImplements foldDownPC foldDownBytes fixed := by rv32_validate
theorem seeded_ok : BoundedImplements seededFoldPC seededFoldBytes seeded := by rv32_validate
theorem nested_ok : BoundedImplements seededFoldPC seededFoldBytes nested := by rv32_validate
theorem alias_ok : BoundedImplements foldDownPC foldDownBytes alias := by rv32_validate
example : BoundedImplements seededFoldPC seededFoldBytes nested := by rv32_counted
example : BoundedImplements foldDownPC foldDownBytes alias := by rv32_counted

def wrongStep (acc count : UInt32) := foldWith 8 acc count
def varying (acc count : UInt32) := foldWith count acc count
def natLoop (acc : UInt32) : Nat → UInt32
  | 0 => acc
  | count + 1 => natLoop (acc + 1) count
def wrongType (acc count : UInt32) := natLoop acc count.toNat
def unaryLoop : Nat → UInt32
  | 0 => 0
  | count + 1 => unaryLoop count + 1
def wrongArity (acc count : UInt32) := unaryLoop (acc + count).toNat
def increment := (foldDownBytes.set 10 0x15).set 11 0

example : True := by
  fail_if_success have : BoundedImplements foldDownPC foldDownBytes wrongStep := by rv32_validate
  fail_if_success have : BoundedImplements foldDownPC foldDownBytes varying := by rv32_validate
  fail_if_success have : BoundedImplements foldDownPC foldDownBytes wrongType := by rv32_validate
  fail_if_success have : BoundedImplements foldDownPC foldDownBytes wrongArity := by rv32_validate
  fail_if_success have : BoundedImplements foldDownPC foldDownBytes nested := by rv32_validate
  fail_if_success have : BoundedImplements productPC productBytes alias := by rv32_validate
  fail_if_success have : BoundedImplements foldDownPC increment alias := by rv32_validate
  trivial

end LeanNative.RV32LoopWrappers
