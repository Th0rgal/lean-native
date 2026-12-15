import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanNative.RV32Block

open RV32Leaf RV32Memory

inductive Action where
  | binary (short : Bool) (op : Op) (left right : Reg)
  | immediate (op : Op) (src : Reg) (imm : UInt32)
  | addWord (src : Reg) (imm : UInt32)
  | addi (imm : UInt32)
  | li (imm : UInt32)
  | candi (imm : UInt32)
  | shift (left : Bool) (amount : Fin 32)
  | shiftWord (left : Bool) (src : Reg) (amount : Fin 32)
  | reload (offset : UInt32)
  | reloadWord (offset : UInt32)

structure Assignment where
  dst : Reg
  action : Action

def width : Action → UInt32
  | .binary false .. | .immediate .. | .addWord .. | .shiftWord .. | .reloadWord .. => 4
  | _ => 2

def matchesAt (fetch : Fetch) (pc : UInt32) (assign : Assignment) : Bool :=
  let dst := assign.dst
  decide (dst ≠ 2) && match assign.action with
  | .binary false op left right => decide (fetchInst fetch pc = some (.alu op dst left right))
  | .binary true op left right => decide (fetchInst fetch pc = some (.compact op dst left right))
  | .immediate op src imm => decide (fetchInst fetch pc = some (.aluImm op dst src imm))
  | .addWord src imm => decide (fetchInst fetch pc = some (.immediate dst src imm))
  | .addi imm => decide (fetchInst fetch pc = some (.addi dst imm))
  | .li imm => decide (fetchInst fetch pc = some (.li dst imm))
  | .candi imm => decide (fetchInst fetch pc = some (.candi dst imm))
  | .shift left amount => decide (fetchInst fetch pc = some (.cshift left dst amount))
  | .shiftWord true src amount => decide (fetchInst fetch pc = some (.slli dst src amount))
  | .shiftWord false src amount => decide (fetchInst fetch pc = some (.srli dst src amount))
  | .reload offset => decide (fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧
      stackAt fetch pc = some ⟨false, dst, offset⟩)
  | .reloadWord offset => decide (fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧
      stackAt fetch pc = none ∧ loadAt fetch pc = none ∧ wordAt fetch pc = some ⟨false, 2, dst, offset⟩)

def check (fetch : Fetch) : UInt32 → List Assignment → Bool
  | _, [] => true
  | pc, assign :: rest => matchesAt fetch pc assign && check fetch (pc + width assign.action) rest

def Permits (allowed : Writable) (sp : UInt32) : List Assignment → Prop
  | [] => True
  | assign :: rest => (match assign.action with
      | .reload offset | .reloadWord offset => wordAllowed allowed (sp + offset) = true
      | _ => True) ∧ Permits allowed sp rest

def value (word : UInt32 → UInt32) (regs : Reg → UInt32) (assign : Assignment) : UInt32 :=
  let read := fun reg => if reg = 0 then 0 else regs reg
  match assign.action with
  | .binary _ op left right => op.eval (read left) (read right)
  | .immediate op src imm => op.eval (read src) imm
  | .addWord src imm => read src + imm
  | .addi imm => read assign.dst + imm
  | .li imm => imm
  | .candi imm => read assign.dst &&& imm
  | .shift left amount =>
    if left then read assign.dst <<< UInt32.ofNat amount.val
    else read assign.dst >>> UInt32.ofNat amount.val
  | .shiftWord left src amount =>
    if left then read src <<< UInt32.ofNat amount.val else read src >>> UInt32.ofNat amount.val
  | .reload offset | .reloadWord offset => word offset

def update (word : UInt32 → UInt32) (regs : Reg → UInt32) (assign : Assignment) (reg : Reg) :=
  if reg ≠ 0 ∧ reg = assign.dst then value word regs assign else regs reg

def finish (pc : UInt32) (block : List Assignment) :=
  block.foldl (fun addr assign => addr + width assign.action) pc

theorem validate {fetch : Fetch} {allowed : Writable} {pc : UInt32} {regs : Reg → UInt32}
    {block : List Assignment} (checked : check fetch pc block = true)
    (access : Permits allowed (regs 2) block) (data : Bytes) :
    let word := fun offset => RV32Word.load data (regs 2 + offset)
    RV32Memory.run fetch allowed block.length ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨finish pc block, block.foldl (update word) regs⟩, data⟩ := by
  induction block generalizing pc regs with
  | nil => rfl
  | cons assign rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
    rw [Permits] at access
    let word := fun offset => RV32Word.load data (regs 2 + offset)
    have stack : update word regs assign 2 = regs 2 := by
      have noSP : assign.dst ≠ 2 := by
        simpa using (Bool.and_eq_true_iff.mp head).1
      simp [update, Ne.symm noSP]
    have later := ih (regs := update word regs assign) tail (by rw [stack]; exact access.2)
    dsimp only at later ⊢
    rw [stack] at later
    have single : RV32Memory.step fetch allowed ⟨⟨pc, regs⟩, data⟩ =
        some ⟨⟨pc + width assign.action, update word regs assign⟩, data⟩ := by
      have permit := access.1
      obtain ⟨dst, action⟩ := assign
      cases action with
      | binary short op left right =>
        cases short <;> simp [matchesAt] at head <;>
          simp [RV32Memory.step, RV32Leaf.step, head.2] <;> rfl
      | shiftWord left src amount =>
        cases left <;> simp [matchesAt] at head <;>
          simp [RV32Memory.step, RV32Leaf.step, head.2] <;> rfl
      | reload offset =>
        simp [matchesAt] at head
        simp [RV32Memory.step, RV32Leaf.step, head.2.1, head.2.2.1, head.2.2.2,
          StackOp.address, State.read, show wordAllowed allowed (regs 2 + offset) = true from permit]
        rfl
      | reloadWord offset =>
        simp [matchesAt] at head
        obtain ⟨_, noReg, noStore, noStack, noByte, load⟩ := head
        simp [RV32Memory.step, RV32Leaf.step, noReg, noStore, noStack, noByte, load,
          WordOp.address, State.read, show wordAllowed allowed (regs 2 + offset) = true from permit]
        rfl
      | _ => simp [matchesAt] at head; simp [RV32Memory.step, RV32Leaf.step, head.2]; rfl
    rw [List.length_cons, RV32Memory.run, single]
    exact later

end LeanNative.RV32Block
