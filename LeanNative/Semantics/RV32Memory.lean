import LeanNative.Semantics.RV32Leaf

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
  let high ← halfword fetch (pc + 2)
  let word := low + 65536 * high
  guard (word % 128 = 35 ∧ word / 4096 % 8 = 0)
  let imm := word / 128 % 32 + word / 2 ^ 25 % 64 * 32
  let signed := UInt32.ofNat imm - (if word / 2 ^ 31 = 1 then 2048 else 0)
  return ⟨regAt word 15, regAt word 20, signed⟩

def put (data : Bytes) (addr : UInt32) (value : UInt8) : Bytes :=
  fun index => if index = addr then value else data index

def Store.address (store : Store) (cpu : State) := cpu.read store.base + store.displacement

def write (state : Machine) (store : Store) : Machine :=
  ⟨{ state.cpu with pc := state.cpu.pc + 4 },
   put state.data (store.address state.cpu) (state.cpu.read store.src).toUInt8⟩

def step (fetch : Fetch) (allowed : Writable) (state : Machine) : Option Machine := do
  if let some next := RV32Leaf.step fetch state.cpu then return ⟨next, state.data⟩
  let store ← storeAt fetch state.cpu.pc
  guard (allowed (store.address state.cpu))
  return write state store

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

end LeanNative.RV32Memory
