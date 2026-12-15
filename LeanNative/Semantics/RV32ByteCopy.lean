import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanNative.RV32ByteCopy

open RV32Leaf RV32Memory

def check (fetch : Fetch) (pc : UInt32) (load : Load) (store : Store) : Bool :=
  decide (load.dst ≠ 0 ∧ store.src = load.dst ∧
    fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
    loadAt fetch pc = some load ∧ fetchInst fetch (pc + 4) = none ∧
    storeAt fetch (pc + 4) = some store)

def inferPair (fetch : Fetch) (pc : UInt32) : Option (Load × Store) := do
  let load ← loadAt fetch pc
  let store ← storeAt fetch (pc + 4)
  guard (check fetch pc load store)
  return (load, store)

def destination (start : Machine) (load : Load) (store : Store) : UInt32 :=
  store.address (readByte start load).cpu

theorem destination_eq (start : Machine) (load : Load) (store : Store)
    (nonzero : load.dst ≠ 0) :
    destination start load store = if store.base = load.dst then
      (start.data (load.address start.cpu)).toUInt32 + store.displacement
    else store.address start.cpu := by
  by_cases same : store.base = load.dst <;>
    simp [destination, Store.address, readByte, State.read, State.write, same, nonzero]

def result (start : Machine) (tmp : Reg) (src dst : UInt32) : Machine :=
  ⟨({ start.cpu with pc := start.cpu.pc + 8 } : State).write tmp (start.data src).toUInt32,
    put start.data dst (start.data src)⟩

theorem frame (start : Machine) (tmp : Reg) (src dst index : UInt32) :
    (result start tmp src dst).data index =
      if index = dst then start.data src else start.data index := rfl

theorem reg_frame (start : Machine) (tmp : Reg) (src dst : UInt32)
    (reg : Reg) (other : reg ≠ tmp) :
    (result start tmp src dst).cpu.read reg = start.cpu.read reg := by
  simp [result, State.read, State.write, other]

theorem validate {fetch : Fetch} {allowed : Writable} {start : Machine}
    {load : Load} {store : Store} {src dst : UInt32}
    (checked : check fetch start.cpu.pc load store = true)
    (source : load.address start.cpu = src) (target : destination start load store = dst)
    (readOK : allowed src = true) (writeOK : allowed dst = true) :
    RV32Memory.run fetch allowed 2 start = some (result start load.dst src dst) := by
  obtain ⟨nonzero, link, noReg, noStore, noStack, decodedLoad, noReg', decodedStore⟩ :=
    of_decide_eq_true checked
  subst src dst
  rw [load_next load noReg noStore noStack decodedLoad readOK,
    store_next store noReg' decodedStore writeOK, RV32Memory.run]
  simp [write, readByte, result, destination, link, State.read, State.write, nonzero,
    UInt32.add_assoc]

theorem infer_correct {fetch : Fetch} (allowed : Writable) (start : Machine)
    {load : Load} {store : Store} (found : inferPair fetch start.cpu.pc = some (load, store)) :
    RV32Memory.run fetch allowed 2 start =
      if allowed (load.address start.cpu) && allowed (destination start load store) then
        some (result start load.dst (load.address start.cpu) (destination start load store))
      else none := by
  have checked : check fetch start.cpu.pc load store = true := by
    simp [inferPair, Option.bind_eq_some_iff, guard] at found
    obtain ⟨_, _, _, _, ok, rfl, rfl⟩ := found
    exact ok
  obtain ⟨_, _, noReg, noStore, noStack, decodedLoad, noReg', decodedStore⟩ :=
    of_decide_eq_true checked
  split
  · rename_i permitted
    obtain ⟨readOK, writeOK⟩ := Bool.and_eq_true_iff.mp permitted
    exact validate checked rfl rfl readOK writeOK
  · rename_i denied
    by_cases readOK : allowed (load.address start.cpu) = true
    · have writeDenied : allowed (destination start load store) = false := by simpa [readOK] using denied
      rw [load_next load noReg noStore noStack decodedLoad readOK]
      have pc : (readByte start load).cpu.pc = start.cpu.pc + 4 := rfl
      unfold destination at writeDenied
      simp [RV32Memory.run, RV32Memory.step, RV32Leaf.step, pc, noReg',
        decodedStore, guard, writeDenied, failure, Alternative.failure, Option.bind]
    · simp [RV32Memory.run, RV32Memory.step, RV32Leaf.step, noReg, noStore, noStack,
        decodedLoad, readOK, guard, failure, Alternative.failure, Option.bind]

end LeanNative.RV32ByteCopy
