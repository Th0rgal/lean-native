import LeanNative.Semantics.RV32WriteArena
import LeanNative.Proofs.RV32WriteLoopImages

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory RV32Buffers

private def arenaRegs (reg : Reg) : UInt32 :=
  if reg = 10 then 0xfffffffd else if reg = 11 then 2 else if reg = 12 then 0xfffffffa else 0x400

private def writes (address : UInt32) : Bool := decide (address = 0xfffffffd ∨ address = 0xfffffffe)

private def input : ByteArray := ⟨#[250, 251, 252, 253, 254, 255]⟩

private theorem initial : Represents UInt32.toUInt8 0xfffffffa input := by
  refine ⟨by decide, fun index inside => ?_⟩
  change index < 6 at inside
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem arena_xor {fetch : Fetch} (loaded : Loaded fetch xorBytesPC xorBytesBytes) :
    ∃ final : Machine, RV32Permissions.run fetch (fun _ => true) writes (steps true 2)
      ⟨⟨xorBytesPC, arenaRegs⟩, UInt32.toUInt8⟩ = some final ∧
      Represents final.data 0xfffffffa ⟨#[250, 251, 252, 7, 5, 255]⟩ := by
  obtain ⟨final, ran, _, _, _, output, _⟩ := xorBytes_placed.arena_execution loaded arenaRegs initial
    3 0 rfl rfl (by decide) (by decide) (by decide) (by rfl) (fun _ => true) writes (by
      intro index inside
      change index < 2 at inside
      have cases : index = 0 ∨ index = 1 := by omega
      rcases cases with rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩)
  refine ⟨final, ran, by decide, fun index inside => ?_⟩
  change index < 6 at inside
  have spec := xor_recurrence.arena_result input 3 0 (arenaRegs 11) (by decide) (by decide)
  rw [← output.byte index (by rw [spec.1]; exact inside), spec.2]
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem empty_end_view : Represents UInt32.toUInt8 0 (input.extract 6 6) :=
  RV32ArenaViews.extract_represents initial (offset := 6) (count := 0) (by decide)

end LeanNative.RV32WriteLoop
