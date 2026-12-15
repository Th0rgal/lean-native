import LeanNative.Proofs.RV32CallImages

set_option autoImplicit false

namespace LeanNative.RV32CallImages

open RV32Leaf RV32Memory RV32CopyRange RV32Call
open LeanNative.RV32CallImages.RV32Calls LeanNative.RV32CallImages.RV32Kernels

private def code := join taggedPC taggedBytes mixPC mixBytes
private def initial : Bytes := fun address => (code address).getD 0
private def stack : Writable := fun address =>
  (code address).isNone && decide (0xffc ≤ address ∧ address < 0x1000)
private def regs : Reg → UInt32 := fun reg =>
  if reg = 1 then 0x400 else if reg = 2 then 0x1000 else if reg = 10 then 3 else 5

theorem protected_call : CodeBacked code stack initial ∧
    ∃ steps final, RV32Permissions.run code stack stack steps ⟨⟨taggedPC, regs⟩, initial⟩ = some final ∧
      final.cpu.pc = 0x400 ∧ final.cpu.read 2 = 0x1000 ∧ final.cpu.read 10 = 788 ∧
      RV32Word.load final.data 0xffc = 0x400 ∧ CodeBacked code stack final.data := by
  have backed : CodeBacked code stack initial := by
    intro address byte found
    simp [initial, stack, found]
  have caller : Loaded code taggedPC taggedBytes := contains_loaded (by decide +kernel)
  have callee : Loaded code mixPC mixBytes := contains_loaded (by decide +kernel)
  obtain ⟨_, runs⟩ := tagged_correct.execution
  obtain ⟨steps, _, _, execute⟩ := runs code caller callee regs (by unfold RV32Scalar.aligned; decide)
    (by decide) (by decide)
  obtain ⟨final, ran, ret, value, frame⟩ := execute initial stack stack (by decide +kernel)
  refine ⟨backed, steps, _, ran, ret, frame 2 (by decide), value.trans ?_, ?_,
    RV32Permissions.code_preserved backed ran⟩
  · decide +kernel
  · exact RV32Word.load_store initial 0xffc 0x400

theorem wrong_spill_not_implements : ¬ RV32Call.Implements taggedPC
    (taggedBytes.modify 5 (· ^^^ 2)) mixPC mixBytes _root_.LeanNative.RV32Calls.tagged := by
  intro bad
  let fetch := join taggedPC (taggedBytes.modify 5 (· ^^^ 2)) mixPC mixBytes
  obtain ⟨_, runs⟩ := bad.execution
  obtain ⟨steps, enough, _, run⟩ := runs fetch (contains_loaded (by decide +kernel))
    (contains_loaded (by decide +kernel)) regs (by unfold RV32Scalar.aligned; decide) (by decide) (by decide)
  obtain ⟨_, ran, _⟩ := run initial stack stack (by decide +kernel)
  have denied : RV32Permissions.run fetch stack stack 2 ⟨⟨taggedPC, regs⟩, initial⟩ = none := by
    decide +kernel
  have failed := RV32Permissions.failed_more denied (steps - 2)
  rw [show 2 + (steps - 2) = steps by omega, ran] at failed
  contradiction

theorem wrapping_callee_not_implements (fn : Fn) :
    ¬ RV32Call.Implements 0 (List.replicate 28 0x13) 0xfffffff8 (List.replicate 16 0x13) fn := by
  intro bad
  exact (by decide +kernel : ¬ (0xfffffff8 : UInt32).toNat + (List.replicate 16 (0x13 : UInt8)).length ≤ 2^32)
    bad.layout.2.2.2.2.1

end LeanNative.RV32CallImages
