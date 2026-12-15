import LeanNative.Semantics.RV32Spill

set_option autoImplicit false

namespace LeanNative.RV32Spill

open RV32Leaf RV32Memory

private def image : Fetch := fun addr =>
  ([0x23, 0x26, 0x11, 0x1a, 0x23, 0x24, 0x81, 0x1a] : List UInt8)[addr.toNat]?

private def frame : List Slot := [⟨1, 428⟩, ⟨8, 424⟩]

theorem spill_witness (regs : Reg → UInt32) (data : Bytes) (top : regs 2 = 16) :
    RV32Memory.run image (fun addr => decide (440 ≤ addr ∧ addr < 448)) 2 ⟨⟨0, regs⟩, data⟩ =
      some ⟨⟨8, regs⟩, RV32Word.store (RV32Word.store data 444 (regs 1)) 440 (regs 8)⟩ := by
  have ran := validate (regs := regs) (allowed := fun addr => decide (440 ≤ addr ∧ addr < 448))
    (by decide +kernel : check image 0 frame = true)
    (by rw [top]; simp only [Permits, frame, List.forall_mem_cons]; decide +kernel) data
  simpa [frame, save, top] using ran

theorem spill_mutants :
    check image 0 [⟨8, 428⟩, ⟨1, 424⟩] = false ∧
    check image 0 [⟨1, 428⟩, ⟨8, 428⟩] = false ∧
    check (fun addr => if addr = 7 then none else image addr) 0 frame = false ∧
    ¬ Permits (fun addr => decide (addr ≠ 441)) 16 frame := by
  simp only [Permits, frame, List.forall_mem_cons]
  decide +kernel

end LeanNative.RV32Spill
