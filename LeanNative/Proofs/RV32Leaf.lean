import LeanNative.Semantics.RV32Leaf

set_option autoImplicit false

namespace LeanNative.RV32Leaf

def compareCode : Code := ⟨0x33, 0xb5, 0xa5, 0, 0x82, 0x80⟩

def exampleState : State := ⟨0, fun reg => if reg = 10 then 0xffffffff else 4⟩

def image (code : Code) : Fetch := fun addr => code.bytes[addr.toNat]?

theorem compare_witness : Returns (image compareCode) 2 exampleState 1 := by
  have valid : Valid compareCode .sltu 11 10 := by decide +kernel
  have loaded : Loaded (image compareCode) exampleState.pc compareCode.bytes := by
    simp only [compareCode, Code.bytes, Loaded]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  exact validate valid _ _ (by decide) loaded

theorem reversed_operands : ¬ Returns (image ⟨0x33, 0x35, 0xb5, 0, 0x82, 0x80⟩) 2 exampleState 1 := by
  let code : Code := ⟨0x33, 0x35, 0xb5, 0, 0x82, 0x80⟩
  have valid : Valid code .sltu 10 11 := by decide +kernel
  have loaded : Loaded (image code) exampleState.pc code.bytes := by
    simp only [code, Code.bytes, Loaded]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨actual, ran, _, value, _⟩ := validate valid _ _ (by decide) loaded
  rintro ⟨claimed, other, _, wrong, _⟩
  have same := Option.some.inj (ran.symm.trans other)
  rw [← same, value] at wrong
  revert wrong
  decide +kernel

theorem invalid_return : ¬ Valid { compareCode with ret1 := 0x90 } .sltu 11 10 := by decide +kernel

theorem missing_byte : run (fun pc => if pc = 5 then none else image compareCode pc) 2 exampleState = none := by
  rfl

def branchImage : Fetch := fun addr =>
  ([0x63, 0x63, 0xb6, 0, 0x85, 0x05, 0x2e, 0x85, 0x82, 0x80] : List UInt8)[addr.toNat]?

theorem branch_taken : (run branchImage 3 ⟨0, fun reg => if reg = 11 then 7 else 2⟩).map
    (fun final => (final.pc, final.read 10)) = some (2, 7) := by decide +kernel

theorem branch_fallthrough : (run branchImage 4 ⟨0, fun _ => 7⟩).map
    (fun final => (final.pc, final.read 10)) = some (6, 8) := by decide +kernel

theorem inverted_branch : (run (fun addr => if addr = 1 then some 0x73 else branchImage addr)
    4 ⟨0, fun reg => if reg = 11 then 7 else 2⟩).map (fun final => final.read 10) ≠ some 7 := by
  decide +kernel

theorem backwards_branch : decode32 0xfeb66ee3 = some (.branch true 12 11 0xfffffffc) := by
  decide +kernel

theorem immediate_fields : decode32 0x00053537 = some (.immediate 10 0 0x53000) ∧
    decode32 0xfff50513 = some (.immediate 10 10 0xffffffff) ∧
    decode16 0xbffd = some (.jump 0xfffffffe) := by decide +kernel

theorem jump_mutant : decode16 0xa029 = some (.jump 10) ∧
    decode16 0xa829 ≠ some (.jump 10) := by decide +kernel

theorem equality_fields : decode32 0x00b50463 = some (.equality false true 10 11 8) ∧
    decode32 0x00b51463 = some (.equality false false 10 11 8) ∧
    decode16 0xdffd = some (.equality true true 15 0 0xfffffffe) ∧
    decode16 0xfffd = some (.equality true false 15 0 0xfffffffe) := by decide +kernel

theorem equality_mutant :
    let start : State := ⟨4, fun _ => 0⟩
    let image := fun (addr : UInt32) => ([0xfd, 0xdf] : List UInt8)[(addr - 4).toNat]?
    (step image start).map State.pc = some 2 ∧
      (step (fun addr => if addr = 5 then some 0xff else image addr) start).map State.pc = some 6 := by
  decide +kernel

private def observeStep (bytes : List UInt8) : Option (UInt32 × UInt32) :=
  let start : State := ⟨0x100, fun reg => if reg = 10 then 8 else 3⟩
  (step (fun addr => bytes[(addr - start.pc).toNat]?) start).map
    (fun final => (final.pc, final.read 10))

theorem cli_witness : observeStep [0x7d, 0x55] = some (0x102, 0xffffffff) := by
  decide +kernel

theorem cli_mutant : observeStep [0x7d, 0x45] ≠ some (0x102, 0xffffffff) := by
  decide +kernel

theorem clui_witness : observeStep [0x7d, 0x75] = some (0x102, 0xfffff000) := by
  decide +kernel

theorem clui_mutant : observeStep [0x7d, 0x65] ≠ some (0x102, 0xfffff000) := by
  decide +kernel

theorem cadd_witness : observeStep [0x2e, 0x95] = some (0x102, 0xb) := by
  decide +kernel

theorem cadd_mutant : observeStep [0x2e, 0x85] ≠ some (0x102, 0xb) := by
  decide +kernel

theorem auipc_witness : observeStep [0x17, 0xf5, 0xff, 0xff] = some (0x104, 0xfffff100) := by
  decide +kernel

theorem auipc_mutant : observeStep [0x37, 0xf5, 0xff, 0xff] ≠ some (0x104, 0xfffff100) := by
  decide +kernel

theorem jal_step {fetch : Fetch} {state : State} {dst : Reg} {offset : UInt32}
    (decoded : fetchInst fetch state.pc = some (.jal dst offset)) :
    step fetch state = some { state.write dst (state.pc + 4) with pc := state.pc + offset } := by
  simp [step, decoded, execute]

theorem jal_fields :
    decode32 0x002000ef = some (.jal 1 2) ∧
    decode32 0x00100fef = some (.jal 31 2048) ∧
    decode32 0x0000106f = some (.jal 0 4096) ∧
    decode32 0x8000006f = some (.jal 0 0xfff00000) ∧
    decode32 0x7ffff06f = some (.jal 0 0xffffe) ∧
    decode32 0x10000006f = none := by decide +kernel

theorem jal_witness :
    observeStep [0x6f, 0xf5, 0xff, 0xff] = some (0xfe, 0x104) ∧
    observeStep [0x6f, 0x00, 0x20, 0x00] = some (0x102, 8) := by decide +kernel

theorem jal_mutants :
    observeStep [0x6f, 0xf0, 0xff, 0xff] ≠ some (0xfe, 0x104) ∧
    observeStep [0x6f, 0xf5, 0xff, 0x7f] ≠ some (0xfe, 0x104) ∧
    observeStep [0x6f, 0xf5, 0xff, 0xff] ≠ some (0xfe, 0x102) := by decide +kernel

theorem jal_zero (state : State) (offset : UInt32) :
    execute state (.jal 0 offset) = { state with pc := state.pc + offset } := by
  simp [execute, State.write]

theorem jalr_alias_witness : observeStep [0x67, 0x05, 0xf5, 0xff] = some (0x6, 0x104) := by
  decide +kernel

theorem jalr_alias_mutant : observeStep [0x67, 0x85, 0xf5, 0xff] ≠ some (0x6, 0x104) := by
  decide +kernel

theorem leaf_reserved_fields :
    decode16 0x4005 = none ∧ decode16 0x6101 = none ∧ decode16 0x6501 = none ∧
    decode16 0x9502 = none ∧ decode16 0x902e = none ∧ decode32 0xfff51567 = none := by
  decide +kernel

theorem caddi16sp_boundaries :
    decode16 0x6141 = some (.addi 2 16) ∧
    decode16 0x617d = some (.addi 2 496) ∧
    decode16 0x7101 = some (.addi 2 0xfffffe00) ∧
    decode16 0x717d = some (.addi 2 0xfffffff0) := by
  decide +kernel

theorem caddi16sp_fields :
    decode16 0x6105 = some (.addi 2 32) ∧
    decode16 0x6121 = some (.addi 2 64) ∧
    decode16 0x6109 = some (.addi 2 128) ∧
    decode16 0x6111 = some (.addi 2 256) := by
  decide +kernel

theorem caddi16sp_reserved_zero : decode16 0x6101 = none := by
  decide +kernel

theorem caddi16sp_field_mutants :
    decode16 0x613d ≠ some (.addi 2 496) ∧
    decode16 0x6179 ≠ some (.addi 2 496) ∧
    decode16 0x615d ≠ some (.addi 2 496) ∧
    decode16 0x6175 ≠ some (.addi 2 496) ∧
    decode16 0x616d ≠ some (.addi 2 496) ∧
    decode16 0x717d ≠ some (.addi 2 496) ∧
    decode16 0x61fd ≠ some (.addi 2 496) ∧
    decode16 0x617c ≠ some (.addi 2 496) ∧
    decode16 0x417d ≠ some (.addi 2 496) := by
  decide +kernel

private def observeSpStep (bytes : List UInt8) : Option (UInt32 × UInt32 × UInt32 × UInt32) :=
  let start : State := ⟨0x100, fun reg => if reg = 2 then 0xfffffff0 else 7⟩
  (step (fun addr => bytes[(addr - start.pc).toNat]?) start).map
    (fun final => (final.pc, final.read 2, final.read 0, final.read 10))

theorem caddi16sp_witness :
    observeSpStep [0x41, 0x61] = some (0x102, 0, 0, 7) ∧
    observeSpStep [0x01, 0x71] = some (0x102, 0xfffffdf0, 0, 7) := by
  decide +kernel

theorem caddi16sp_mutant :
    observeSpStep [0x41, 0x71] ≠ some (0x102, 0, 0, 7) ∧
    observeSpStep [0x01, 0x61] = none := by
  decide +kernel

theorem srli_fields :
    decode32 0x0104d413 = some (.srli 8 9 16) ∧
    decode32 0x0004d413 = some (.srli 8 9 0) ∧
    decode32 0x01f4d413 = some (.srli 8 9 31) ∧
    decode32 0x0104d013 = some (.srli 0 9 16) ∧
    decode32 0x01005413 = some (.srli 8 0 16) := by decide +kernel

theorem srli_invalid :
    decode32 0x4104d413 = none ∧ decode32 0x0304d413 = none ∧
    decode32 0x10104d413 = none ∧ decode32 0x01049413 ≠ some (.srli 8 9 16) := by decide +kernel

private def observeSrli (bytes : List UInt8) : Option (UInt32 × UInt32 × UInt32 × UInt32) :=
  let start : State := ⟨0x100, fun reg => if reg = 9 then 0x8001abcd else 7⟩
  (step (fun addr => bytes[(addr - start.pc).toNat]?) start).map
    (fun final => (final.pc, final.read 8, final.read 9, final.read 0))

theorem srli_witness :
    observeSrli [0x13, 0xd4, 0x04, 0x01] = some (0x104, 0x8001, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xd4, 0x04, 0x00] = some (0x104, 0x8001abcd, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xd4, 0xf4, 0x01] = some (0x104, 1, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xd0, 0x04, 0x01] = some (0x104, 7, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0x54, 0x00, 0x00] = some (0x104, 0, 0x8001abcd, 0) := by
  decide +kernel

theorem srli_mutant :
    observeSrli [0x13, 0xd4, 0x04, 0x01] ≠ some (0x104, 0xffff8001, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xd4, 0x04, 0x41] = none := by decide +kernel

theorem shift_fields :
    decode32 0x01049413 = some (.slli 8 9 16) ∧
    decode16 0x0d8e = some (.cshift true 27 3) ∧
    decode16 0x83fd = some (.cshift false 15 31) ∧
    decode16 0x8005 = some (.cshift false 8 1) := by decide +kernel

theorem shift_invalid :
    decode32 0x03049413 = none ∧ decode32 0x41049413 = none ∧
    decode16 0x1d8e = none ∧ decode16 0x93fd = none ∧ decode16 0x0006 = none ∧
    decode16 0x0482 = none ∧ decode16 0x8081 = none := by decide +kernel

theorem shift_witness :
    observeSrli [0x13, 0x94, 0x04, 0x01] = some (0x104, 0xabcd0000, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0x94, 0xf4, 0x01] = some (0x104, 0x80000000, 0x8001abcd, 0) ∧
    observeSrli [0x86, 0x04] = some (0x102, 7, 0x3579a, 0) ∧
    observeSrli [0xfd, 0x80] = some (0x102, 7, 1, 0) := by decide +kernel

theorem aluImm_witness :
    observeSrli [0x13, 0xf4, 0xf4, 0x0f] = some (0x104, 0xcd, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xf4, 0x04, 0x80] = some (0x104, 0x8001a800, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xb4, 0xf4, 0xff] = some (0x104, 1, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xb4, 0x14, 0x00] = some (0x104, 0, 0x8001abcd, 0) := by decide +kernel

theorem ori_witness :
    observeSrli [0x13, 0xe4, 0x24, 0x00] = some (0x104, 0x8001abcf, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xe4, 0x04, 0x80] = some (0x104, 0xfffffbcd, 0x8001abcd, 0) := by
  decide +kernel

theorem ori_mutants :
    observeSrli [0x13, 0xe4, 0x04, 0x80] ≠ some (0x104, 0x8001abcd, 0x8001abcd, 0) ∧
    observeSrli [0x13, 0xc4, 0x04, 0x80] ≠ some (0x104, 0xfffffbcd, 0x8001abcd, 0) ∧
    decode32 0x8004e467 = none := by decide +kernel

private def branchPC (bytes : List UInt8) (left right : UInt32) : Option UInt32 :=
  let state : State := ⟨0x100, fun r => if r = 9 then left else right⟩
  (step (fun addr => bytes[(addr - state.pc).toNat]?) state).map State.pc

-- BLT/BGE x9, x8, -4. The operands straddle the sign boundary or compare equal.
theorem signedBranch_witness :
    branchPC [0xe3, 0xce, 0x84, 0xfe] 0x80000000 0x7fffffff = some 0xfc ∧
    branchPC [0xe3, 0xde, 0x84, 0xfe] 0x80000000 0x7fffffff = some 0x104 ∧
    branchPC [0xe3, 0xce, 0x84, 0xfe] 0xffffffff 0xffffffff = some 0x104 ∧
    branchPC [0xe3, 0xde, 0x84, 0xfe] 0xffffffff 0xffffffff = some 0xfc := by decide +kernel

theorem signedBranch_mutants :
    branchPC [0xe3, 0xee, 0x84, 0xfe] 0x80000000 0x7fffffff ≠ some 0xfc ∧
    branchPC [0xe3, 0xfe, 0x84, 0xfe] 0x80000000 0x7fffffff ≠ some 0x104 ∧
    decode32 0xfe84aee3 = none ∧ decode32 0xfe84bee3 = none := by decide +kernel

theorem immediate_mutants :
    observeSrli [0x86, 0x04] ≠ some (0x104, 7, 0x3579a, 0) ∧
    observeSrli [0xfd, 0x80] ≠ some (0x102, 7, 0xffffffff, 0) ∧
    observeSrli [0x13, 0xf4, 0x04, 0x80] ≠ some (0x104, 0x800, 0x8001abcd, 0) ∧
    decode32 0xfff4b467 = none ∧ decode32 0x1fff4b413 = none := by decide +kernel

theorem candi_witness :
    decode16 0x8bfd = some (.candi 15 31) ∧
    observeSrli [0x05, 0x88] = some (0x102, 1, 0x8001abcd, 0) ∧
    observeSrli [0x81, 0x98] = some (0x102, 7, 0x8001abc0, 0) ∧
    observeSrli [0x81, 0x88] = some (0x102, 7, 0, 0) := by decide +kernel

theorem candi_mutants :
    observeSrli [0x81, 0x98] ≠ some (0x102, 7, 0, 0) ∧
    observeSrli [0x05, 0x88] ≠ some (0x104, 1, 0x8001abcd, 0) ∧
    decode16 0x8804 = none ∧ decode16 0x8405 = none ∧
    decode16 0x8805 ≠ some (.candi 0 1) := by decide +kernel

private def arithmetic (bytes : List UInt8) (left right : UInt32) : Option (UInt32 × UInt32) :=
  let regs := fun reg : Reg => if reg = 8 then left else if reg = 9 then right else 0
  (step (fun addr => bytes[addr.toNat]?) ⟨0, regs⟩).map fun final => (final.pc, final.read 10)

theorem arithmetic_witness :
    arithmetic [0x33, 0x05, 0x94, 0x02] 0xffffffff 0xffffffff = some (4, 1) ∧
    arithmetic [0x33, 0x35, 0x94, 0x02] 0xffffffff 0xffffffff = some (4, 0xfffffffe) ∧
    arithmetic [0x33, 0x15, 0x94, 0x00] 3 63 = some (4, 0x80000000) ∧
    arithmetic [0x33, 0x55, 0x94, 0x00] 0x80000001 33 = some (4, 0x40000000) ∧
    arithmetic [0x13, 0x45, 0xf4, 0xff] 0x0800 0 = some (4, 0xfffff7ff) := by decide +kernel

theorem arithmetic_mutants :
    arithmetic [0x33, 0x35, 0x94, 0x02] 0x80000000 2 ≠ some (4, 0xffffffff) ∧
    arithmetic [0x33, 0x55, 0x94, 0x00] 0x80000000 32 ≠ some (4, 0) ∧
    arithmetic [0x33, 0x15, 0x94, 0x02] 1 1 = none ∧
    arithmetic [0x33, 0x55, 0x94, 0x40] 1 1 = none ∧
    decode32 0x102943533 = none ∧ decode32 0xfff44567 = none := by decide +kernel

end LeanNative.RV32Leaf
