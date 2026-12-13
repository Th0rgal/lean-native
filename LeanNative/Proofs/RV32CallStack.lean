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

end LeanNative.RV32CallImages
