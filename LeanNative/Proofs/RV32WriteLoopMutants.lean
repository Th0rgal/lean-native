import LeanNative.Proofs.RV32WriteLoopImages

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory RV32Buffers

private def regs (count : UInt32) (reg : Reg) : UInt32 :=
  if reg = 10 then 0xffffffff else if reg = 11 then count else if reg = 12 then 0 else 0x400

private def ones : Bytes := fun _ => 1

private theorem single (base : UInt32) : Represents ones base ⟨#[1]⟩ := by
  constructor
  · change base.toNat + 1 ≤ 2^32
    exact base.toNat_lt
  intro index inside
  change index < 1 at inside
  have : index = 0 := by omega
  subst index
  rfl

theorem boundary_prefix {fetch : Fetch} (loaded : Loaded fetch xorBytesPC xorBytesBytes) :
    ∃ final : Machine, RV32Permissions.run fetch (fun address => decide (address = 0 ∨ address = 0xffffffff))
      (fun address => decide (address = 0xffffffff)) (steps true 1) ⟨⟨xorBytesPC, regs 1⟩, ones⟩ = some final ∧
      final.data 0xffffffff = 0 ∧ final.data 0 = 1 := by
  have first (base : UInt32) (suffix : UInt8) : RV32FoldBytes.PrefixRep ones base ⟨#[1, suffix]⟩ 1 := by
    refine RV32FoldBytes.prefixRep_iff.mpr ⟨base.toNat_lt, fun index inside => ?_⟩
    have : index = 0 := by omega
    subst index
    rfl
  obtain ⟨final, ran, _, _, _, output, source, _⟩ := xorBytes_placed.prefix_execution loaded (regs 1) ones
    ⟨#[1, 23]⟩ ⟨#[1, 42]⟩ (by decide) (by decide) (first _ _) (first _ _) (by decide) (by rfl)
    (fun address => decide (address = 0 ∨ address = 0xffffffff)) (fun address => decide (address = 0xffffffff))
    (by intro index inside; change index < 1 at inside; have : index = 0 := by omega
        subst index; exact ⟨rfl, rfl, fun _ => rfl⟩)
  have byte := (RV32FoldBytes.prefixRep_iff.mp output).2 0 (by decide)
  rw [(xor_recurrence.result _ _ _ _ _).2] at byte
  exact ⟨final, ran, (Option.some.inj byte).symm,
    (Option.some.inj ((RV32FoldBytes.prefixRep_iff.mp source).2 0 (by decide))).symm⟩

theorem xor_not_copy : ¬ Executes xorBytesPC xorBytesBytes copyBytes false (steps true) := by
  intro claim
  obtain ⟨final, ran, _, _, _, written, _⟩ := claim _ xorBytes_placed.witness (regs 1) ones
    ⟨#[1]⟩ ⟨#[1]⟩ (by decide) (by decide) (single _) (single _) (by unfold Separate; decide) (by rfl)
    (fun _ => true) (fun _ => true) (by intro index inside; exact ⟨rfl, rfl, fun _ => rfl⟩)
  have actual : (RV32Permissions.run (image xorBytesPC xorBytesBytes) (fun _ => true) (fun _ => true)
      (steps true (regs 1 11)) ⟨⟨xorBytesPC, regs 1⟩, ones⟩).map
      (fun result => result.data 0xffffffff) = some 0 := by decide +kernel
  rw [ran, Option.map_some] at actual
  have byte := written.byte 0 (by rw [(copy_recurrence.result _ _ _ _ _).1]; decide)
  rw [(copy_recurrence.result _ _ _ _ _).2] at byte
  change some (1 : UInt8) = some (final.data 0xffffffff) at byte
  exact (by decide : (1 : UInt8) ≠ 0) (Option.some.inj (byte.trans actual))

theorem or_not_xor : ¬ Executes xorBytesPC (xorBytesBytes.set 33 0x65) xorBytes true (steps true) := by
  intro claim
  obtain ⟨final, ran, _, _, _, written, _⟩ := claim _ (image_loaded (by decide +kernel)) (regs 1) ones
    ⟨#[1]⟩ ⟨#[1]⟩ (by decide) (by decide) (single _) (single _) (by unfold Separate; decide) (by rfl)
    (fun _ => true) (fun _ => true) (by intro index inside; exact ⟨rfl, rfl, fun _ => rfl⟩)
  have actual : (RV32Permissions.run (image xorBytesPC (xorBytesBytes.set 33 0x65))
      (fun _ => true) (fun _ => true) (steps true (regs 1 11)) ⟨⟨xorBytesPC, regs 1⟩, ones⟩).map
      (fun result => result.data 0xffffffff) = some 1 := by decide +kernel
  rw [ran, Option.map_some] at actual
  have byte := written.byte 0 (by rw [(xor_recurrence.result _ _ _ _ _).1]; decide)
  rw [(xor_recurrence.result _ _ _ _ _).2] at byte
  change some (0 : UInt8) = some (final.data 0xffffffff) at byte
  exact (by decide : (0 : UInt8) ≠ 1) (Option.some.inj (byte.trans actual))

theorem reversed_xor : Placed xorBytesPC ((xorBytesBytes.set 34 7).set 35 1)
    xorBytesComm true (steps true) 52 := by
  rv32_write_loop xorBytesComm

theorem rejected_images :
    checkImage xorBytesPC (xorBytesBytes.set 34 0xe7) = false ∧
    checkImage xorBytesPC ((xorBytesBytes.set 34 8).set 35 1) = false ∧
    checkImage copyBytesPC (copyBytesBytes.modify 25 (· ^^^ 128)) = false ∧
    checkImage xorBytesPC (xorBytesBytes.modify 21 (· ^^^ 128)) = false ∧
    checkImage xorBytesPC (xorBytesBytes.modify 26 (· ^^^ 1)) = false ∧
    checkImage xorBytesPC (xorBytesBytes.set 33 0x65) = false ∧
    checkImage copyBytesPC (copyBytesBytes ++ [0x67, 0x80, 0, 0]) = false ∧
    checkImage copyBytesPC (copyBytesBytes ++ List.replicate 8 0) = false ∧
    checkImage 2 xorBytesBytes = false ∧ checkImage 0xfffffffc copyBytesBytes = false := by
  decide +kernel

theorem zero_no_access :
    (RV32Permissions.run (image xorBytesPC xorBytesBytes) (fun _ => false) (fun _ => false)
      (steps true 0) ⟨⟨xorBytesPC, regs 0⟩, ones⟩).map (fun final => (final.cpu.pc, final.data 0xffffffff)) =
      some (0x400, 1) := by decide +kernel

private def overlapping (reg : Reg) : UInt32 :=
  if reg = 10 then 0x100 else if reg = 11 then 2 else if reg = 12 then 0x101 else 0x400

theorem overlap_excluded :
    Represents UInt32.toUInt8 0x100 ⟨#[0, 1]⟩ ∧ Represents UInt32.toUInt8 0x101 ⟨#[1, 2]⟩ ∧
    ¬ Separate ⟨#[0, 1]⟩ ⟨#[1, 2]⟩ 0x100 0x101 ∧
    (copyBytes ⟨#[0, 1]⟩ 2 ⟨#[1, 2]⟩ (by decide) (by decide)).data[0]? = some 1 ∧
    (RV32Permissions.run (image copyBytesPC copyBytesBytes) (fun _ => true) (fun _ => true)
      (steps false 2) ⟨⟨copyBytesPC, overlapping⟩, UInt32.toUInt8⟩).map
      (fun final => final.data 0x100) = some 2 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, by unfold Separate; decide, ?_, by decide +kernel⟩
  · intro index inside
    change index < 2 at inside
    have cases : index = 0 ∨ index = 1 := by omega
    rcases cases with rfl | rfl <;> rfl
  · intro index inside
    change index < 2 at inside
    have cases : index = 0 ∨ index = 1 := by omega
    rcases cases with rfl | rfl <;> rfl
  · rw [(copy_recurrence.result _ _ _ _ _).2]
    rfl

private def pairRegs (reg : Reg) : UInt32 :=
  if reg = 10 then 0x100 else if reg = 11 then 2 else if reg = 12 then 0x200 else 0x400

theorem partial_xor {fetch : Fetch} (mapped : Loaded fetch xorBytesPC xorBytesBytes) :
    let run := RV32Permissions.run fetch (fun _ => true) (fun address => decide (address = 0x101))
    let start : Machine := ⟨⟨xorBytesPC, pairRegs⟩, ones⟩
    (run 12 start).map (fun middle => (middle.data 0x100, middle.data 0x101)) = some (1, 0) ∧
      run (steps true 2) start = none := by
  obtain ⟨_, ran, _⟩ := partial_run mapped (by decide +kernel) pairRegs ones (by decide) 1 (by decide)
    (readable := fun _ => true) (writable := fun address => decide (address = 0x101)) (by
      intro index inside low
      change index < 2 at inside
      change 1 ≤ index at low
      have : index = 1 := by omega
      subst index
      exact ⟨rfl, rfl, fun _ => rfl⟩)
  constructor
  · exact (congrArg (Option.map (fun middle : Machine => (middle.data 0x100, middle.data 0x101))) ran).trans rfl
  · apply (xorBytes_placed.failure mapped pairRegs ones (fun _ => true) (fun address => decide (address = 0x101))).mpr
    intro access
    exact Bool.false_ne_true (access 0 (by decide)).2.1

end LeanNative.RV32WriteLoop
