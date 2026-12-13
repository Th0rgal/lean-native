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

theorem xor_not_copy : ¬ Placed xorBytesPC xorBytesBytes copyBytes := by
  intro claim
  obtain ⟨final, ran, _, _, _, written, _⟩ := claim.execution _ claim.witness (regs 1) ones
    ⟨#[1]⟩ ⟨#[1]⟩ (by decide) (by decide) (single _) (single _) (by unfold Separate; decide) (by rfl)
    (fun _ => true) (fun _ => true) (by intro index inside; exact ⟨rfl, rfl, fun _ => rfl⟩)
  have actual : (RV32Permissions.run (image xorBytesPC xorBytesBytes) (fun _ => true) (fun _ => true)
      (steps (mode xorBytesBytes) (regs 1 11)) ⟨⟨xorBytesPC, regs 1⟩, ones⟩).map
      (fun result => result.data 0xffffffff) = some 0 := by decide +kernel
  rw [ran, Option.map_some] at actual
  have byte := written.byte 0 (by rw [(copy_recurrence.result _ _ _ _ _).1]; decide)
  rw [(copy_recurrence.result _ _ _ _ _).2] at byte
  change some (1 : UInt8) = some (final.data 0xffffffff) at byte
  exact (by decide : (1 : UInt8) ≠ 0) (Option.some.inj (byte.trans actual))

theorem zero_no_access :
    (RV32Permissions.run (image xorBytesPC xorBytesBytes) (fun _ => false) (fun _ => false)
      (steps true 0) ⟨⟨xorBytesPC, regs 0⟩, ones⟩).map (fun final => (final.cpu.pc, final.data 0xffffffff)) =
      some (0x400, 1) := by decide +kernel

theorem overlap_excluded : ¬ Separate ⟨#[1, 2]⟩ ⟨#[3, 4]⟩ 0x100 0x101 := by unfold Separate; decide

private def pairRegs (reg : Reg) : UInt32 :=
  if reg = 10 then 0x100 else if reg = 11 then 2 else if reg = 12 then 0x200 else 0x400

theorem partial_xor {fetch : Fetch} (mapped : Loaded fetch xorBytesPC xorBytesBytes) :
    let run := RV32Permissions.run fetch (fun _ => true) (fun address => address == 0x101)
    let start : Machine := ⟨⟨xorBytesPC, pairRegs⟩, ones⟩
    (run 12 start).map (fun middle => (middle.data 0x100, middle.data 0x101)) = some (1, 0) ∧
      run (steps true 2) start = none := by
  obtain ⟨_, ran, _⟩ := partial_run mapped (by decide +kernel) pairRegs ones (by decide) 1 (by decide)
    (readable := fun _ => true) (writable := fun address => address == 0x101) (by
      intro index inside low
      change index < 2 at inside
      change 1 ≤ index at low
      have : index = 1 := by omega
      subst index
      exact ⟨rfl, rfl, fun _ => rfl⟩)
  constructor
  · exact (congrArg (Option.map (fun middle : Machine => (middle.data 0x100, middle.data 0x101))) ran).trans rfl
  · apply (xorBytes_placed.failure mapped pairRegs ones (fun _ => true) (fun address => address == 0x101)).mpr
    intro access
    exact Bool.false_ne_true (access 0 (by decide)).2.1

end LeanNative.RV32WriteLoop
