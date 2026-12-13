import LeanNative.Semantics.RV32ByteCopy

set_option autoImplicit false

namespace LeanNative.RV32Permissions

open RV32Leaf RV32Memory RV32ByteCopy

def step (fetch : Fetch) (readable writable : Writable) (state : Machine) : Option Machine := do
  if let some next := RV32Leaf.step fetch state.cpu then return ⟨next, state.data⟩
  if let some store := storeAt fetch state.cpu.pc then
    guard (writable (store.address state.cpu))
    return write state store
  if let some op := stackAt fetch state.cpu.pc then
    guard (wordAllowed (if op.saving then writable else readable) (op.address state.cpu))
    return stackExec state op
  if let some load := loadAt fetch state.cpu.pc then
    guard (readable (load.address state.cpu))
    return readByte state load
  let op ← wordAt fetch state.cpu.pc
  guard (wordAllowed (if op.saving then writable else readable) (op.address state.cpu))
  return wordExec state op

def run (fetch : Fetch) (readable writable : Writable) : Nat → Machine → Option Machine
  | 0, state => some state
  | fuel + 1, state => (step fetch readable writable state).bind (run fetch readable writable fuel)

theorem step_same (fetch : Fetch) (allowed : Writable) (state : Machine) :
    step fetch allowed allowed state = RV32Memory.step fetch allowed state := by
  simp only [step, RV32Memory.step, ite_self]
  rfl

theorem run_same (fetch : Fetch) (allowed : Writable) (fuel : Nat) (state : Machine) :
    run fetch allowed allowed fuel state = RV32Memory.run fetch allowed fuel state := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih => rw [run, RV32Memory.run, step_same, funext ih]

variable {fetch : Fetch} {readable writable : Writable} {start : Machine}
  {load : Load} {store : Store} {src dst : UInt32}

theorem run_append {middle : Machine} {first : Nat}
    (ran : run fetch readable writable first start = some middle) (second : Nat) :
    run fetch readable writable (first + second) start = run fetch readable writable second middle := by
  induction first generalizing start with
  | zero => simp [run] at ran; simp [ran]
  | succ first ih =>
    rw [Nat.succ_add, run]
    rw [run] at ran
    cases next : step fetch readable writable start <;> simp [next] at ran ⊢
    exact ih ran

theorem failed_more {count : Nat} (failed : run fetch readable writable count start = none) (extra : Nat) :
    run fetch readable writable (count + extra) start = none := by
  induction count generalizing start with
  | zero => simp [run] at failed
  | succ count ih =>
    rw [Nat.succ_add, run]
    rw [run] at failed
    cases next : step fetch readable writable start <;> simp [next] at failed ⊢
    exact ih failed

theorem copy_exact (checked : check fetch start.cpu.pc load store = true)
    (source : load.address start.cpu = src) (target : destination start load store = dst) :
    run fetch readable writable 2 start =
      if readable src && writable dst then some (result start load.dst src dst) else none := by
  obtain ⟨nonzero, link, noReg, noStore, noStack, decodedLoad, noReg', decodedStore⟩ :=
    of_decide_eq_true checked
  have first : step fetch readable writable start =
      if readable src then some (readByte start load) else none := by
    cases access : readable src <;>
      simp [step, RV32Leaf.step, noReg, noStore, noStack, decodedLoad, source, access, guard]
  have second : step fetch readable writable (readByte start load) =
      if writable dst then some (write (readByte start load) store) else none := by
    have pc : (readByte start load).cpu.pc = start.cpu.pc + 4 := rfl
    unfold destination at target
    cases access : writable dst <;>
      simp [step, RV32Leaf.step, pc, noReg', decodedStore, target, access, guard]
  have effect : write (readByte start load) store = result start load.dst src dst := by
    subst src dst
    simp [write, readByte, result, destination, link, State.read, State.write, nonzero,
      UInt32.add_assoc]
  cases readOK : readable src <;> cases writeOK : writable dst <;>
    simp [run, first, second, effect, readOK, writeOK]

theorem validate (checked : check fetch start.cpu.pc load store = true)
    (source : load.address start.cpu = src) (target : destination start load store = dst)
    (readOK : readable src = true) (writeOK : writable dst = true) :
    run fetch readable writable 2 start = some (result start load.dst src dst) := by
  rw [copy_exact checked source target, readOK, writeOK]
  rfl

theorem copy_failure (checked : check fetch start.cpu.pc load store = true)
    (source : load.address start.cpu = src) (target : destination start load store = dst) :
    run fetch readable writable 2 start = none ↔ readable src = false ∨ writable dst = false := by
  rw [copy_exact checked source target]
  cases readable src <;> cases writable dst <;> simp

theorem return_run {pc : UInt32} (regs : Reg → UInt32) (data : Bytes)
    (ret : fetchInst fetch pc = some (.jalr 0 1 0) ∨ fetchInst fetch pc = some (.jr 1)) :
    run fetch readable writable 1 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, data⟩ := by
  rcases ret with ret | ret <;> simp [run, step, RV32Leaf.step, ret, execute, State.write, State.read]

end LeanNative.RV32Permissions
