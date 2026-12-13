import LeanNative.Semantics.RV32Block

set_option autoImplicit false

namespace LeanNative.RV32Scalar

open RV32Leaf RV32Block RV32Memory

inductive Expr where
  | input (reg : Reg)
  | literal (value : UInt32)
  | binary (op : Op) (left right : Expr)
  | shift (left : Bool) (source : Expr) (amount : Fin 32)
  deriving DecidableEq, Repr

def Expr.eval (args : Reg → UInt32) : Expr → UInt32
  | .input reg => args reg
  | .literal value => value
  | .binary op left right => op.eval (left.eval args) (right.eval args)
  | .shift left source amount =>
    if left then source.eval args <<< UInt32.ofNat amount.val
    else source.eval args >>> UInt32.ofNat amount.val

def temporary (reg : Reg) : Bool :=
  decide (5 ≤ reg.val ∧ reg.val ≤ 7 ∨ 10 ≤ reg.val ∧ reg.val ≤ 17 ∨ 28 ≤ reg.val)

def scalar (assign : Assignment) : Bool :=
  temporary assign.dst && match assign.action with
  | .reload .. | .reloadWord .. => false
  | _ => true

def symbolic (regs : Reg → Expr) (assign : Assignment) : Reg → Expr :=
  let read := fun reg => if reg = 0 then Expr.literal 0 else regs reg
  let result := match assign.action with
    | .binary _ op left right => Expr.binary op (read left) (read right)
    | .immediate op src imm => .binary op (read src) (.literal imm)
    | .addWord src imm => .binary .add (read src) (.literal imm)
    | .addi imm => .binary .add (read assign.dst) (.literal imm)
    | .li imm => .literal imm
    | .candi imm => .binary .and (read assign.dst) (.literal imm)
    | .shift left amount => .shift left (read assign.dst) amount
    | .shiftWord left src amount => .shift left (read src) amount
    | .reload .. | .reloadWord .. => regs assign.dst
  fun reg => if reg ≠ 0 ∧ reg = assign.dst then result else regs reg

def assign? : Inst → Option Assignment
  | .alu op dst left right => some ⟨dst, .binary false op left right⟩
  | .compact op dst left right => some ⟨dst, .binary true op left right⟩
  | .aluImm op dst src imm => some ⟨dst, .immediate op src imm⟩
  | .immediate dst src imm => some ⟨dst, .addWord src imm⟩
  | .addi dst imm => some ⟨dst, .addi imm⟩
  | .li dst imm => some ⟨dst, .li imm⟩
  | .candi dst imm => some ⟨dst, .candi imm⟩
  | .slli dst src amount => some ⟨dst, .shiftWord true src amount⟩
  | .srli dst src amount => some ⟨dst, .shiftWord false src amount⟩
  | .cshift left dst amount => some ⟨dst, .shift left amount⟩
  | _ => none

def scan (fetch : Fetch) (pc : UInt32) : Nat → Option (List Assignment)
  | 0 => none
  | fuel + 1 => do
    let inst ← fetchInst fetch pc
    if inst = .jalr 0 1 0 ∨ inst = .jr 1 then return []
    let assign ← assign? inst
    return assign :: (← scan fetch (pc + width assign.action) fuel)

def accepts (fetch : Fetch) (pc : UInt32) (block : List Assignment) (source : Expr) : Bool :=
  RV32Block.check fetch pc block && block.all scalar &&
    decide (fetchInst fetch (finish pc block) = some (.jalr 0 1 0) ∨
      fetchInst fetch (finish pc block) = some (.jr 1)) &&
    decide (block.foldl symbolic Expr.input 10 = source)

def validate (fetch : Fetch) (pc : UInt32) (fuel : Nat) (source : Expr) : Bool :=
  match scan fetch pc fuel with
  | none => false
  | some block => accepts fetch pc block source

def image (pc : UInt32) (bytes : List UInt8) : Fetch :=
  fun addr => bytes[(addr - pc).toNat]?

private theorem permits {block : List Assignment} (ok : block.all scalar = true)
    (allowed : Writable) (sp : UInt32) : Permits allowed sp block := by
  induction block with
  | nil => trivial
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨?_, ih rest⟩
    cases action : head.action <;> simp_all [scalar]

private theorem eval_step (args : Reg → UInt32) (word : UInt32 → UInt32)
    (regs : Reg → Expr) (assign : Assignment) (ok : scalar assign = true) :
    update word (fun reg => (regs reg).eval args) assign =
      fun reg => (symbolic regs assign reg).eval args := by
  funext reg
  have read (src : Reg) : (if src = 0 then 0 else (regs src).eval args) =
      (if src = 0 then Expr.literal 0 else regs src).eval args := by
    split <;> rfl
  unfold update symbolic
  split
  · obtain ⟨dst, action⟩ := assign
    cases action <;> simp [scalar] at ok <;> simp only [value, Expr.eval, read] <;> rfl
  · rfl

private theorem fold_sound (args : Reg → UInt32) (word : UInt32 → UInt32)
    (regs : Reg → Expr) {block : List Assignment} (ok : block.all scalar = true) :
    block.foldl (update word) (fun reg => (regs reg).eval args) =
      fun reg => (block.foldl symbolic regs reg).eval args := by
  induction block generalizing regs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.foldl_cons, eval_step args word regs head first, ih _ rest, List.foldl_cons]

private theorem frame (regs : Reg → UInt32) (word : UInt32 → UInt32)
    {block : List Assignment} (ok : block.all scalar = true) (reg : Reg) (saved : temporary reg = false) :
    block.foldl (update word) regs reg = regs reg := by
  induction block generalizing regs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    have different : reg ≠ head.dst := by
      intro same
      rw [same, (Bool.and_eq_true_iff.mp first).1] at saved
      contradiction
    rw [List.foldl_cons, ih _ rest]
    simp [update, different]

def blockRegs (block : List Assignment) (regs : Reg → UInt32) (reg : Reg) : UInt32 :=
  (block.foldl symbolic Expr.input reg).eval regs

theorem scalar_block {fetch : Fetch} {pc : UInt32} {block : List Assignment}
    (code : RV32Block.check fetch pc block = true) (valid : block.all scalar = true)
    (regs : Reg → UInt32) (allowed : Writable) (data : Bytes) :
    RV32Memory.run fetch allowed block.length ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨finish pc block, blockRegs block regs⟩, data⟩ ∧
      ∀ reg, temporary reg = false → blockRegs block regs reg = regs reg := by
  let word := fun offset => RV32Word.load data (regs 2 + offset)
  have eq : block.foldl (update word) regs = blockRegs block regs := fold_sound regs word Expr.input valid
  rw [← eq]
  exact ⟨RV32Block.validate code (permits valid allowed (regs 2)) data, frame regs word valid⟩

def Refines (fetch : Fetch) (pc : UInt32) (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ steps : Nat, 0 < steps ∧ ∀ (regs : Reg → UInt32) (allowed : Writable) (data : Bytes),
    ∃ final : State, RV32Memory.run fetch allowed steps ⟨⟨pc, regs⟩, data⟩ = some ⟨final, data⟩ ∧
      final.pc = regs 1 &&& 0xfffffffe ∧ final.read 10 = result regs ∧
      ∀ reg, temporary reg = false → final.regs reg = regs reg

theorem compile_correct {fetch : Fetch} {pc : UInt32} {fuel : Nat} {source : Expr}
    (checked : validate fetch pc fuel source = true) :
    Refines fetch pc (fun regs => source.eval regs) := by
  unfold validate at checked
  split at checked
  · contradiction
  rename_i block found
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨code, valid⟩, ret⟩, result⟩ := checked
  refine ⟨block.length + 1, Nat.zero_lt_succ _, ?_⟩
  intro regs allowed data
  let word := fun offset => RV32Word.load data (regs 2 + offset)
  let out := block.foldl (update word) regs
  have preserved : ∀ reg, temporary reg = false → out reg = regs reg := frame regs word valid
  have link : out 1 = regs 1 := preserved 1 (by decide)
  have answer : out 10 = source.eval regs := by
    have same := congrFun (fold_sound regs word Expr.input valid) 10
    rw [result] at same
    exact same
  have ran := RV32Block.validate (regs := regs) code (permits valid allowed (regs 2)) data
  refine ⟨⟨regs 1 &&& 0xfffffffe, out⟩, ?_, rfl, answer, preserved⟩
  rw [RV32Memory.run_append ran]
  change RV32Memory.run fetch allowed 1 ⟨⟨finish pc block, out⟩, data⟩ = _
  rcases ret with full | short
  · rw [RV32Memory.reg_next (.jalr 0 1 0) full]
    simp [RV32Memory.run, execute, State.write, State.read, link]
  · rw [RV32Memory.reg_next (.jr 1) short]
    simp [RV32Memory.run, execute, State.read, link]

def inferExpr (fetch : Fetch) (pc : UInt32) (fuel : Nat) : Option Expr := do
  let block ← scan fetch pc fuel
  let source := block.foldl symbolic Expr.input 10
  guard (accepts fetch pc block source)
  return source

theorem infer_correct {fetch : Fetch} {pc : UInt32} {fuel : Nat} {source : Expr}
    (checked : inferExpr fetch pc fuel = some source) :
    Refines fetch pc (fun regs => source.eval regs) := by
  apply compile_correct (fuel := fuel)
  cases found : scan fetch pc fuel with
  | none => simp [inferExpr, found] at checked
  | some block =>
    simp [inferExpr, found, Option.bind_eq_some_iff, guard] at checked
    simp [validate, found, ← checked.2, checked.1]

def Implements (pc : UInt32) (bytes : List UInt8) (source : UInt32 → UInt32 → UInt32) : Prop :=
  Refines (image pc bytes) pc (fun regs => source (regs 10) (regs 11))

def exactExtent (pc : UInt32) (bytes : List UInt8) : Bool :=
  let fetch := image pc bytes
  match scan fetch pc bytes.length with
  | none => false
  | some block =>
    let last := finish pc block
    let size := if fetchInst fetch last = some (.jr 1) then 2 else 4
    decide (pc.toNat + bytes.length ≤ 2 ^ 32 ∧ last.toNat + size = pc.toNat + bytes.length)

def inferImage (pc : UInt32) (bytes : List UInt8) : Option Expr :=
  if exactExtent pc bytes then inferExpr (image pc bytes) pc bytes.length else none

theorem source_correct (pc : UInt32) (bytes : List UInt8) (source : UInt32 → UInt32 → UInt32)
    (expr : Expr) (checked : inferImage pc bytes = some expr)
    (same : ∀ regs, expr.eval regs = source (regs 10) (regs 11)) : Implements pc bytes source := by
  unfold Implements
  simp only [← same]
  apply infer_correct (fuel := bytes.length)
  unfold inferImage at checked
  split at checked <;> first | exact checked | contradiction

end LeanNative.RV32Scalar
