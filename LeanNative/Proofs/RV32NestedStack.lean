import LeanNative.Proofs.RV32NestedImages
import LeanNative.Semantics.RV32StackAccess

set_option autoImplicit false

namespace LeanNative.RV32NestedImages

open RV32Leaf RV32Memory RV32CopyRange RV32Call
open LeanNative.RV32NestedImages.RV32Calls LeanNative.RV32NestedImages.RV32Nested

private def fetch := overlay bumpedSections
private def initial : Bytes := fun addr => (fetch addr).getD 0
private def stack : Writable := fun addr =>
  (fetch addr).isNone && decide (0xfec ≤ addr ∧ addr < 0xff0 ∨ 0xffc ≤ addr ∧ addr < 0x1000)
private def regs : Reg → UInt32 := fun reg =>
  if reg = 1 then 0x400 else if reg = 2 then 0x1000 else if reg = 10 then 3 else 5

theorem protected_nested : CodeBacked fetch stack initial ∧
    ∃ steps final, RV32Permissions.run fetch stack stack steps ⟨⟨bumpedPC, regs⟩, initial⟩ = some final ∧
      final.cpu.pc = 0x400 ∧ final.cpu.read 2 = 0x1000 ∧ final.cpu.read 10 = 797 ∧
      CodeBacked fetch stack final.data := by
  have backed : CodeBacked fetch stack initial := by
    intro addr byte found
    simp [initial, stack, found]
  obtain ⟨_, runs⟩ := bumped_correct.execution fetch bumped_correct.witness
  obtain ⟨steps, _, _, execute⟩ := runs regs (by unfold RV32Scalar.aligned; decide) (by decide) (by decide)
  obtain ⟨final, result, ran, ret, value, saved, _, protectedCode⟩ :=
    execute initial stack stack (by
      apply (access_iff_split (by decide) (by decide)).mpr
      decide +kernel)
  exact ⟨backed, steps, _, ran, ret, saved 2 (by decide), value.trans (by decide +kernel), protectedCode backed⟩

theorem inner_spill_denied :
    let outerOnly : Writable := fun addr => decide (0xffc ≤ addr ∧ addr < 0x1000)
    let start : Machine := ⟨⟨bumpedPC, regs⟩, initial⟩
    (RV32Permissions.run fetch stack outerOnly 4 start).isSome = true ∧
    RV32Permissions.run fetch stack outerOnly 5 start = none := by decide +kernel

theorem misdirected_call : RV32Call.check bumpedPC bumpedBytes adjustedPC
    (adjustment bumpedPC bumpedBytes) = false := by decide +kernel

open LeanNative.RV32NestedImages.RV32Kernels

theorem wrong_inner_spill : ¬ Nested bumpedPC
    [(bumpedPC, bumpedBytes), (taggedPC, taggedBytes.modify 5 (· ^^^ 2)), (mixPC, mixBytes)]
    2 _root_.LeanNative.RV32Nested.bumped := by
  intro claimed
  obtain ⟨_, runs⟩ := claimed.execution _ claimed.witness
  obtain ⟨steps, enough, _, execute⟩ := runs regs (by unfold RV32Scalar.aligned; decide) (by decide) (by decide)
  obtain ⟨_, _, ran, _⟩ := execute initial stack stack (by
    apply (access_iff_split (by decide) (by decide)).mpr
    decide +kernel)
  have failed : RV32Permissions.run (overlay [(bumpedPC, bumpedBytes),
      (taggedPC, taggedBytes.modify 5 (· ^^^ 2)), (mixPC, mixBytes)]) stack stack 5
      ⟨⟨bumpedPC, regs⟩, initial⟩ = none := by decide +kernel
  have impossible := RV32Permissions.failed_more failed (steps - 5)
  rw [show 5 + (steps - 5) = steps by omega, ran] at impossible
  contradiction

theorem padded_sections (extra : UInt32 × List UInt8) :
    ¬ Nested bumpedPC (bumpedSections ++ [extra]) 2 _root_.LeanNative.RV32Nested.bumped := by
  intro padded
  have size := padded.length
  simp [bumped_correct.length] at size

theorem wrong_entry : ¬ Nested taggedPC bumpedSections 2 _root_.LeanNative.RV32Nested.bumped := by
  intro wrong
  exact (by decide : bumpedPC ≠ taggedPC) (Option.some.inj (bumped_correct.entry.symm.trans wrong.entry))

theorem invalid_nested_layout (fn : Fn) :
    (¬ Nested bumpedPC [(bumpedPC, [])] 0 fn) ∧
    (¬ Nested bumpedPC [(bumpedPC, bumpedBytes ++ [0])] 0 fn) ∧
    (¬ Nested bumpedPC [(bumpedPC, [0x01, 0, 0x01, 0])] 0 fn) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro claimed
    have layout := claimed.layout
    revert layout
    unfold Layout
    decide +kernel

theorem short_inner_caller (fn : Fn) : ¬ Nested bumpedPC
    [(bumpedPC, bumpedBytes), (taggedPC, taggedBytes.take 24), (mixPC, mixBytes)] 2 fn := by
  intro claimed
  have extent := claimed.caller_lengths (taggedPC, taggedBytes.take 24) (.tail _ (.head _))
  revert extent
  decide +kernel

theorem wrong_outer_result : ¬ Nested bumpedPC
    [(bumpedPC, bumpedBytes.modify 14 (· ^^^ 16)), (taggedPC, taggedBytes), (mixPC, mixBytes)]
    2 _root_.LeanNative.RV32Nested.bumped := by
  intro claimed
  let changed := bumpedBytes.modify 14 (· ^^^ 16)
  have inner := Chain.push (pc := taggedPC) (bytes := taggedBytes)
    (fn := _root_.LeanNative.RV32Calls.tagged) (Chain.leaf mix_placed)
    (by decide +kernel) (by intro left right; rfl)
  have outer := Chain.push (pc := bumpedPC) (bytes := changed)
    (fn := fun left right => _root_.LeanNative.RV32Calls.tagged left right + adjustment bumpedPC changed)
    inner (by decide +kernel) (by intro left right; rfl)
  have actual := nested_correct outer (by unfold Layout; decide +kernel) (by decide +kernel)
  have same := claimed.unique actual (link := 0x400) (sp := 0x1000)
    (by unfold RV32Scalar.aligned; decide) (by decide +kernel) (by decide) (by decide)
  exact bumped_wrong_result (fun left right => congrFun (congrFun same left) right)

theorem wrong_source : ¬ Nested bumpedPC bumpedSections 2 _root_.LeanNative.RV32Nested.lowered := by
  intro wrong
  have same := bumped_correct.unique wrong (link := 0x400) (sp := 0x1000)
    (by unfold RV32Scalar.aligned; decide) (by decide +kernel) (by decide) (by decide)
  have clash := congrFun (congrFun same 0) 0
  revert clash
  decide +kernel

end LeanNative.RV32NestedImages
