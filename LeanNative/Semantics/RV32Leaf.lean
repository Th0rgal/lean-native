set_option autoImplicit false

namespace LeanNative.RV32Leaf

abbrev Reg := Fin 32
abbrev Fetch := UInt32 → Option UInt8

structure State where
  pc : UInt32
  regs : Reg → UInt32

def State.read (state : State) (reg : Reg) : UInt32 :=
  if reg = 0 then 0 else state.regs reg

def State.write (state : State) (dst : Reg) (value : UInt32) : State :=
  { state with regs := fun reg => if reg ≠ 0 ∧ reg = dst then value else state.regs reg }

inductive Op where
  | add | sub | sltu | xor | or | and
  deriving DecidableEq, Repr

def Op.eval (op : Op) (left right : UInt32) : UInt32 :=
  match op with
  | .add => left + right
  | .sub => left - right
  | .sltu => if left < right then 1 else 0
  | .xor => left ^^^ right
  | .or => left ||| right
  | .and => left &&& right

inductive Inst where
  | alu (op : Op) (dst src1 src2 : Reg)
  | jr (src : Reg)
  deriving DecidableEq, Repr

def regAt (bits shift : Nat) : Reg := ⟨bits / 2 ^ shift % 32, Nat.mod_lt _ (by decide)⟩

def decode32 (word : Nat) : Option Inst := do
  guard (word % 128 = 51)
  let op ← match word / 2 ^ 25, word / 2 ^ 12 % 8 with
    | 0, 0 => some Op.add
    | 32, 0 => some Op.sub
    | 0, 3 => some Op.sltu
    | 0, 4 => some Op.xor
    | 0, 6 => some Op.or
    | 0, 7 => some Op.and
    | _, _ => none
  return .alu op (regAt word 7) (regAt word 15) (regAt word 20)

def decode16 (half : Nat) : Option Inst := do
  let src := regAt half 7
  guard (half / 4096 = 8 ∧ half % 128 = 2 ∧ src ≠ 0)
  return .jr src

def halfword (fetch : Fetch) (pc : UInt32) : Option Nat := do
  let low ← fetch pc
  let high ← fetch (pc + 1)
  return low.toNat + 256 * high.toNat

def fetchInst (fetch : Fetch) (pc : UInt32) : Option Inst := do
  guard (pc.toNat % 2 = 0)
  let low ← halfword fetch pc
  if low % 4 = 3 then
    let high ← halfword fetch (pc + 2)
    decode32 (low + 65536 * high)
  else decode16 low

def step (fetch : Fetch) (state : State) : Option State := do
  let inst ← fetchInst fetch state.pc
  match inst with
  | .alu op dst src1 src2 =>
    let next := state.write dst (op.eval (state.read src1) (state.read src2))
    return { next with pc := state.pc + 4 }
  | .jr src => return { state with pc := state.read src &&& 0xfffffffe }

def run (fetch : Fetch) : Nat → State → Option State
  | 0, state => some state
  | fuel + 1, state => (step fetch state).bind (run fetch fuel)

def Loaded (fetch : Fetch) (pc : UInt32) : List UInt8 → Prop
  | [] => True
  | first :: rest => fetch pc = some first ∧ Loaded fetch (pc + 1) rest

def Returns (fetch : Fetch) (steps : Nat) (state : State) (value : UInt32) : Prop :=
  ∃ final, run fetch steps state = some final ∧ final.pc = state.read 1 &&& 0xfffffffe ∧
    final.read 10 = value ∧ ∀ reg, reg ≠ 10 → final.read reg = state.read reg

theorem alu_return {fetch : Fetch} {state : State} {op : Op} {src1 src2 : Reg}
    (first : fetchInst fetch state.pc = some (.alu op 10 src1 src2))
    (second : fetchInst fetch (state.pc + 4) = some (.jr 1)) :
    Returns fetch 2 state (op.eval (state.read src1) (state.read src2)) := by
  let next := state.write 10 (op.eval (state.read src1) (state.read src2))
  refine ⟨{ next with pc := next.read 1 &&& 0xfffffffe }, ?_, ?_, ?_, ?_⟩
  · simp [run, step, first, second, next, State.read, State.write]
  · simp [next, State.read, State.write]
  · simp [next, State.read, State.write]
  · intro reg different
    simp [next, State.read, State.write, different]

structure Code where
  lo0 : UInt8
  lo1 : UInt8
  hi0 : UInt8
  hi1 : UInt8
  ret0 : UInt8
  ret1 : UInt8

def Code.bytes (code : Code) := [code.lo0, code.lo1, code.hi0, code.hi1, code.ret0, code.ret1]

def Valid (code : Code) (op : Op) (src1 src2 : Reg) : Prop :=
  let low := code.lo0.toNat + 256 * code.lo1.toNat
  let high := code.hi0.toNat + 256 * code.hi1.toNat
  let ret := code.ret0.toNat + 256 * code.ret1.toNat
  low % 4 = 3 ∧ decode32 (low + 65536 * high) = some (.alu op 10 src1 src2) ∧
    ret % 4 ≠ 3 ∧ decode16 ret = some (.jr 1)

instance (code : Code) (op : Op) (src1 src2 : Reg) : Decidable (Valid code op src1 src2) := by
  unfold Valid
  infer_instance

theorem validate {code : Code} {op : Op} {src1 src2 : Reg} (valid : Valid code op src1 src2)
    (fetch : Fetch) (state : State) (aligned : state.pc.toNat % 2 = 0)
    (loaded : Loaded fetch state.pc code.bytes) :
    Returns fetch 2 state (op.eval (state.read src1) (state.read src2)) := by
  obtain ⟨wide, first, narrow, second⟩ := valid
  simp only [Code.bytes, Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
  obtain ⟨lo0, lo1, hi0, hi1, ret0, ret1, _⟩ := loaded
  have next : (state.pc.toNat + 4) % 2 = 0 := by omega
  apply alu_return
  · simp [fetchInst, aligned, halfword, lo0, lo1, hi0, hi1, UInt32.add_assoc, wide, first]
    rfl
  · simp [fetchInst, next, halfword, ret0, ret1, UInt32.add_assoc, narrow, second]
    rfl

end LeanNative.RV32Leaf
