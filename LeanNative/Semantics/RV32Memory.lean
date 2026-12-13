import LeanNative.Semantics.RV32Leaf
import LeanNative.Semantics.RV32Word

set_option autoImplicit false

namespace LeanNative.RV32Memory

open RV32Leaf

abbrev Bytes := UInt32 → UInt8
abbrev Writable := UInt32 → Bool

structure Machine where
  cpu : State
  data : Bytes

structure Store where
  base : Reg
  src : Reg
  displacement : UInt32
  deriving DecidableEq, Repr

def storeAt (fetch : Fetch) (pc : UInt32) : Option Store := do
  guard (pc.toNat % 2 = 0)
  let low ← halfword fetch pc
  guard (low % 128 = 35)
  let high ← halfword fetch (pc + 2)
  let word := low + 65536 * high
  guard (word / 4096 % 8 = 0)
  let imm := word / 128 % 32 + word / 2 ^ 25 % 64 * 32
  let signed := UInt32.ofNat imm - (if word / 2 ^ 31 = 1 then 2048 else 0)
  return ⟨regAt word 15, regAt word 20, signed⟩

def put (data : Bytes) (addr : UInt32) (value : UInt8) : Bytes :=
  fun index => if index = addr then value else data index

def Store.address (store : Store) (cpu : State) := cpu.read store.base + store.displacement

def write (state : Machine) (store : Store) : Machine :=
  ⟨{ state.cpu with pc := state.cpu.pc + 4 },
   put state.data (store.address state.cpu) (state.cpu.read store.src).toUInt8⟩

structure StackOp where
  saving : Bool
  reg : Reg
  offset : UInt32
  deriving DecidableEq, Repr

def stackAt (fetch : Fetch) (pc : UInt32) : Option StackOp := do
  guard (pc.toNat % 2 = 0)
  let half ← halfword fetch pc
  guard (half % 4 = 2)
  if half / 8192 = 6 then
    let offset := half / 512 % 16 * 4 + half / 128 % 4 * 64
    return ⟨true, regAt half 2, UInt32.ofNat offset⟩
  guard (half / 8192 = 2 ∧ regAt half 7 ≠ 0)
  let offset := half / 16 % 8 * 4 + half / 4096 % 2 * 32 + half / 4 % 4 * 64
  return ⟨false, regAt half 7, UInt32.ofNat offset⟩

def StackOp.address (op : StackOp) (cpu : State) := cpu.read 2 + op.offset

def wordAllowed (allowed : Writable) (addr : UInt32) : Bool :=
  addr.toNat % 4 == 0 && allowed addr && allowed (addr + 1) && allowed (addr + 2) && allowed (addr + 3)

def stackExec (state : Machine) (op : StackOp) : Machine :=
  let addr := op.address state.cpu
  let next := { state.cpu with pc := state.cpu.pc + 2 }
  if op.saving then ⟨next, RV32Word.store state.data addr (state.cpu.read op.reg)⟩
  else ⟨next.write op.reg (RV32Word.load state.data addr), state.data⟩

structure Load where
  base : Reg
  dst : Reg
  displacement : UInt32
  deriving DecidableEq, Repr

def loadAt (fetch : Fetch) (pc : UInt32) : Option Load := do
  guard (pc.toNat % 2 = 0)
  let low ← halfword fetch pc
  guard (low % 128 = 3 ∧ low / 4096 % 8 = 4)
  let high ← halfword fetch (pc + 2)
  let word := low + 65536 * high
  let displacement := UInt32.ofNat (word / 2 ^ 20) - (if word / 2 ^ 31 = 1 then 4096 else 0)
  return ⟨regAt word 15, regAt word 7, displacement⟩

def Load.address (load : Load) (cpu : State) := cpu.read load.base + load.displacement

def readByte (state : Machine) (load : Load) : Machine :=
  let next := { state.cpu with pc := state.cpu.pc + 4 }
  ⟨next.write load.dst (state.data (load.address state.cpu)).toUInt32, state.data⟩

structure WordOp where
  saving : Bool
  base : Reg
  reg : Reg
  displacement : UInt32
  deriving DecidableEq, Repr

def wordAt (fetch : Fetch) (pc : UInt32) : Option WordOp := do
  guard (pc.toNat % 2 = 0)
  let low ← halfword fetch pc
  let opcode := low % 128
  guard ((opcode = 3 ∨ opcode = 35) ∧ low / 4096 % 8 = 2)
  let high ← halfword fetch (pc + 2)
  let word := low + 65536 * high
  let saving := decide (opcode = 35)
  let imm := if saving then word / 128 % 32 + word / 2 ^ 25 * 32 else word / 2 ^ 20
  let displacement := UInt32.ofNat imm - (if imm ≥ 2048 then 4096 else 0)
  return ⟨saving, regAt word 15, regAt word (if saving then 20 else 7), displacement⟩

def WordOp.address (op : WordOp) (cpu : State) := cpu.read op.base + op.displacement

def wordExec (state : Machine) (op : WordOp) : Machine :=
  let addr := op.address state.cpu
  let next := { state.cpu with pc := state.cpu.pc + 4 }
  if op.saving then ⟨next, RV32Word.store state.data addr (state.cpu.read op.reg)⟩
  else ⟨next.write op.reg (RV32Word.load state.data addr), state.data⟩

def step (fetch : Fetch) (allowed : Writable) (state : Machine) : Option Machine := do
  if let some next := RV32Leaf.step fetch state.cpu then return ⟨next, state.data⟩
  if let some store := storeAt fetch state.cpu.pc then
    guard (allowed (store.address state.cpu))
    return write state store
  if let some op := stackAt fetch state.cpu.pc then
    guard (wordAllowed allowed (op.address state.cpu))
    return stackExec state op
  if let some load := loadAt fetch state.cpu.pc then
    guard (allowed (load.address state.cpu))
    return readByte state load
  let op ← wordAt fetch state.cpu.pc
  guard (wordAllowed allowed (op.address state.cpu))
  return wordExec state op

def run (fetch : Fetch) (allowed : Writable) : Nat → Machine → Option Machine
  | 0, state => some state
  | fuel + 1, state => (step fetch allowed state).bind (run fetch allowed fuel)

theorem lift_run {fetch : Fetch} {start final : State} {fuel : Nat}
    (ran : RV32Leaf.run fetch fuel start = some final) (allowed : Writable) (data : Bytes) :
    run fetch allowed fuel ⟨start, data⟩ = some ⟨final, data⟩ := by
  induction fuel generalizing start with
  | zero => simp [RV32Leaf.run] at ran; simp [ran, run]
  | succ fuel ih =>
    rw [RV32Leaf.run] at ran
    cases next : RV32Leaf.step fetch start <;> simp [next] at ran
    rw [run]
    simp [step, next, ih ran]

theorem reg_next {fetch : Fetch} {allowed : Writable} {state : Machine} {fuel : Nat}
    (inst : Inst) (decoded : fetchInst fetch state.cpu.pc = some inst) :
    run fetch allowed (fuel + 1) state =
      run fetch allowed fuel ⟨execute state.cpu inst, state.data⟩ := by
  simp [run, step, RV32Leaf.step, decoded]

theorem store_next {fetch : Fetch} {allowed : Writable} {state : Machine} {fuel : Nat}
    (store : Store) (notReg : fetchInst fetch state.cpu.pc = none)
    (decoded : storeAt fetch state.cpu.pc = some store)
    (permitted : allowed (store.address state.cpu) = true) :
    run fetch allowed (fuel + 1) state = run fetch allowed fuel (write state store) := by
  simp [run, step, RV32Leaf.step, notReg, decoded, permitted]
  rfl

theorem stack_next {fetch : Fetch} {allowed : Writable} {state : Machine} {fuel : Nat}
    (op : StackOp) (notReg : fetchInst fetch state.cpu.pc = none)
    (notByte : storeAt fetch state.cpu.pc = none)
    (decoded : stackAt fetch state.cpu.pc = some op)
    (permitted : wordAllowed allowed (op.address state.cpu) = true) :
    run fetch allowed (fuel + 1) state = run fetch allowed fuel (stackExec state op) := by
  simp [run, step, RV32Leaf.step, notReg, notByte, decoded, permitted]
  rfl

theorem load_next {fetch : Fetch} {allowed : Writable} {state : Machine} {fuel : Nat}
    (load : Load) (notReg : fetchInst fetch state.cpu.pc = none)
    (notByte : storeAt fetch state.cpu.pc = none) (notStack : stackAt fetch state.cpu.pc = none)
    (decoded : loadAt fetch state.cpu.pc = some load)
    (permitted : allowed (load.address state.cpu) = true) :
    run fetch allowed (fuel + 1) state = run fetch allowed fuel (readByte state load) := by
  simp [run, step, RV32Leaf.step, notReg, notByte, notStack, decoded, permitted]
  rfl

theorem word_next {fetch : Fetch} {allowed : Writable} {state : Machine} {fuel : Nat}
    (op : WordOp) (notReg : fetchInst fetch state.cpu.pc = none)
    (notByte : storeAt fetch state.cpu.pc = none) (notStack : stackAt fetch state.cpu.pc = none)
    (notLoad : loadAt fetch state.cpu.pc = none) (decoded : wordAt fetch state.cpu.pc = some op)
    (permitted : wordAllowed allowed (op.address state.cpu) = true) :
    run fetch allowed (fuel + 1) state = run fetch allowed fuel (wordExec state op) := by
  simp [run, step, RV32Leaf.step, notReg, notByte, notStack, notLoad, decoded, permitted]
  rfl

theorem run_append {fetch : Fetch} {allowed : Writable} {start middle : Machine} {first : Nat}
    (ran : run fetch allowed first start = some middle) (second : Nat) :
    run fetch allowed (first + second) start = run fetch allowed second middle := by
  induction first generalizing start with
  | zero => simp [run] at ran; simp [ran]
  | succ first ih =>
    rw [Nat.succ_add, run]
    rw [run] at ran
    cases next : step fetch allowed start <;> simp [next] at ran ⊢
    exact ih ran

theorem write_frame (state : Machine) (store : Store) (index : UInt32) :
    (write state store).data index = if index = store.address state.cpu then
      (state.cpu.read store.src).toUInt8 else state.data index := by rfl

def compactAt (fetch : Fetch) (pc : UInt32) : Option Load := do
  guard (pc.toNat % 2 = 0)
  let half ← halfword fetch pc
  guard (half % 4 = 0 ∧ half / 8192 = 2)
  let offset := half / 64 % 2 * 4 + half / 1024 % 8 * 8 + half / 32 % 2 * 64
  return ⟨regAt (8 + half / 128 % 8) 0, regAt (8 + half / 4 % 8) 0, UInt32.ofNat offset⟩

def readOnlyWord (rom : Fetch) (allowed : Writable) (addr : UInt32) : Option UInt32 := do
  guard (wordAllowed (fun pos => !allowed pos) addr)
  let low ← halfword rom addr
  let high ← halfword rom (addr + 2)
  return UInt32.ofNat (low + 65536 * high)

def mappedStep (fetch rom : Fetch) (allowed : Writable) (state : Machine) : Option Machine := do
  if let some next := step fetch allowed state then return next
  let load ← compactAt fetch state.cpu.pc
  let word ← readOnlyWord rom allowed (load.address state.cpu)
  return ⟨{ state.cpu.write load.dst word with pc := state.cpu.pc + 2 }, state.data⟩

def mappedRun (fetch rom : Fetch) (allowed : Writable) : Nat → Machine → Option Machine
  | 0, state => some state
  | fuel + 1, state => (mappedStep fetch rom allowed state).bind (mappedRun fetch rom allowed fuel)

theorem lift_mapped {fetch : Fetch} {allowed : Writable} {start final : Machine} {fuel : Nat}
    (ran : run fetch allowed fuel start = some final) (rom : Fetch) :
    mappedRun fetch rom allowed fuel start = some final := by
  induction fuel generalizing start with
  | zero => exact ran
  | succ fuel ih =>
    rw [run] at ran
    cases next : step fetch allowed start <;> simp [next] at ran
    simp [mappedRun, mappedStep, next, ih ran]

theorem mapped_append {fetch rom : Fetch} {allowed : Writable} {start middle : Machine} {first : Nat}
    (ran : mappedRun fetch rom allowed first start = some middle) (second : Nat) :
    mappedRun fetch rom allowed (first + second) start = mappedRun fetch rom allowed second middle := by
  induction first generalizing start with
  | zero => simp [mappedRun] at ran; simp [ran, mappedRun]
  | succ first ih =>
    rw [Nat.succ_add, mappedRun]
    rw [mappedRun] at ran
    cases next : mappedStep fetch rom allowed start <;> simp [next] at ran ⊢
    exact ih ran

theorem compact_next {fetch rom : Fetch} {allowed : Writable} {state : Machine} {fuel : Nat}
    (load : Load) (word : UInt32) (other : step fetch allowed state = none)
    (decoded : compactAt fetch state.cpu.pc = some load)
    (read : readOnlyWord rom allowed (load.address state.cpu) = some word) :
    mappedRun fetch rom allowed (fuel + 1) state = mappedRun fetch rom allowed fuel
      ⟨{ state.cpu.write load.dst word with pc := state.cpu.pc + 2 }, state.data⟩ := by
  simp [mappedRun, mappedStep, other, decoded, read]

end LeanNative.RV32Memory
