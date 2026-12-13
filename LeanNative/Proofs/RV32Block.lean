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

private def shifts : Fetch := fun addr =>
  ([0x13, 0x15, 0x84, 0x01, 0x93, 0x55, 0x85, 0x00] : List UInt8)[addr.toNat]?

theorem shift_witness (regs : Reg → UInt32) (data : Bytes) (allowed : Writable) :
    (RV32Memory.run shifts allowed 2 ⟨⟨0, regs⟩, data⟩).map
      (fun final => (final.cpu.pc, final.cpu.read 11, final.data)) =
      some ((8 : UInt32), (regs 8 <<< (24 : UInt32)) >>> (8 : UInt32), data) := by
  let block : List Assignment := [⟨10, .shiftWord true 8 24⟩, ⟨11, .shiftWord false 10 8⟩]
  have ran := validate (regs := regs) (allowed := allowed)
    (by decide +kernel : check shifts 0 block = true) (by simp [block, Permits]) data
  change (RV32Memory.run shifts _ block.length _).map _ = _
  rw [ran]
  rfl

theorem block_mutants :
    check shifts 0 [⟨10, .shiftWord true 10 24⟩] = false ∧
    check shifts 4 [⟨11, .shiftWord true 10 8⟩] = false ∧
    check shifts 4 [⟨11, .shiftWord false 10 7⟩] = false ∧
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

private def mixed : Fetch := fun addr =>
  ([0x03, 0x25, 0xc1, 0x13, 0xb2, 0x45, 0x2d, 0x8d] : List UInt8)[addr.toNat]?

private def reloads : List Assignment :=
  [⟨10, .reloadWord 316⟩, ⟨11, .reload 12⟩, ⟨10, .binary true .xor 10 11⟩]

theorem mixed_reloads (regs : Reg → UInt32) (data : Bytes) (top : regs 2 = 16) :
    (RV32Memory.run mixed (fun _ => true) 3 ⟨⟨0, regs⟩, data⟩).map
      (fun final => (final.cpu.pc, final.cpu.read 10, final.data)) =
      some (8, RV32Word.load data 332 ^^^ RV32Word.load data 28, data) := by
  have ran := validate (regs := regs) (allowed := fun _ => true)
    (by decide +kernel : check mixed 0 reloads = true)
    (by rw [top]; simp only [reloads, Permits]; decide +kernel) data
  change (RV32Memory.run mixed _ reloads.length _).map _ = _
  rw [ran]
  simp [reloads, finish, width, State.read, update, value, Op.eval, top]

theorem reload_mutants :
    check mixed 0 [⟨10, .reload 316⟩] = false ∧
    check mixed 0 [⟨10, .reloadWord 60⟩] = false ∧
    check (fun addr => if addr = 2 then some 0xc2 else mixed addr) 0 reloads = false ∧
    check (fun addr => if addr = 0 then some 0x23 else mixed addr) 0 reloads = false ∧
    ¬ Permits (fun addr => decide (addr ≠ 335)) 16 reloads ∧
    ¬ Permits (fun _ => true) 17 reloads := by
  simp only [reloads, Permits]
  decide +kernel

end LeanNative.RV32Block
