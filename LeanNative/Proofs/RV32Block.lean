import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanNative.RV32Block

open RV32Leaf RV32Memory

private def image : Fetch := fun addr =>
  ([0x32, 0x44, 0x05, 0x04, 0x33, 0x45, 0x94, 0x00] : List UInt8)[addr.toNat]?

private def program : List Assignment :=
  [⟨8, .reload 12⟩, ⟨8, .addi 1⟩, ⟨10, .binary false .xor 8 9⟩]

theorem block_witness (regs : Reg → UInt32) (data : Bytes) (top : regs 2 = 16) :
    (RV32Memory.run image (fun addr => decide (28 ≤ addr ∧ addr < 32)) 3 ⟨⟨0, regs⟩, data⟩).map
      (fun final => (final.cpu.pc, final.cpu.read 10, final.data)) =
      some (8, (RV32Word.load data 28 + 1) ^^^ regs 9, data) := by
  have ran := validate (regs := regs) (allowed := fun addr => decide (28 ≤ addr ∧ addr < 32))
    (by decide +kernel : check image 0 program = true)
    (by rw [top]; simp only [program, Permits]; decide +kernel) data
  change (RV32Memory.run image _ program.length _).map _ = _
  rw [ran]
  simp [program, finish, width, State.read, update, value, Op.eval, top]

theorem block_mutants :
    check (fun addr => ([0x13, 0x06, 0x96, 0xf7] : List UInt8)[addr.toNat]?) 0
      [⟨12, .addWord 12 0xffffff79⟩] = true ∧
    check (fun addr => ([0x13, 0x06, 0x96, 0xf7] : List UInt8)[addr.toNat]?) 0
      [⟨12, .addWord 12 0xf79⟩] = false ∧
    check (fun addr => if addr = 0 then some 0x22 else image addr) 0 program = false ∧
    check (fun addr => if addr = 7 then none else image addr) 0 program = false ∧
    check (fun addr => ([0x05, 0x01] : List UInt8)[addr.toNat]?) 0 [⟨2, .addi 1⟩] = false ∧
    ¬ Permits (fun addr => decide (addr ≠ 31)) 16 program := by
  simp only [program, Permits]
  decide +kernel

end LeanNative.RV32Block
