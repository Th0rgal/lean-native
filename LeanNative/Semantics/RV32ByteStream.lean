import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32ByteStream

open RV32Leaf RV32Scalar RV32Memory

inductive Value where
  | literal (word : UInt32)
  | byte (address : UInt32)
  deriving DecidableEq

def eval (data : Bytes) : Value → UInt32
  | .literal word => word
  | .byte loc => (data loc).toUInt32

structure Trace where
  regs : Reg → Option Value
  mem : UInt32 → Option Value

def Trace.read (trace : Trace) (reg : Reg) := if reg = 0 then some (.literal 0) else trace.regs reg

def Trace.constant (trace : Trace) (reg : Reg) := match trace.read reg with
  | some (.literal word) => some word
  | _ => none

def Trace.assign (trace : Trace) (dst : Reg) (value : Value) : Trace :=
  { trace with regs := fun reg => if reg ≠ 0 ∧ reg = dst then some value else trace.regs reg }

def Trace.store (trace : Trace) (loc : UInt32) (value : Value) : Trace :=
  { trace with mem := fun index => if index = loc then some value else trace.mem index }

def Trace.state (trace : Trace) (pc : UInt32) (initial : Reg → UInt32) (data : Bytes) : Machine :=
  ⟨⟨pc, fun reg => ((trace.regs reg).map (eval data)).getD (initial reg)⟩,
   fun loc => ((trace.mem loc).map (fun value => (eval data value).toUInt8)).getD (data loc)⟩

def advance (code : Fetch) (readable writable : Writable) (pc : UInt32) (trace : Trace) : Option Trace :=
  match fetchInst code pc with
  | some (.immediate dst src imm) => do
    let word ← trace.constant src
    return trace.assign dst (.literal (word + imm))
  | some _ => none
  | none => match storeAt code pc with
    | some store => do
      let base ← trace.constant store.base
      let value ← trace.read store.src
      if writable (base + store.displacement) then some (trace.store (base + store.displacement) value) else none
    | none => do
      if (stackAt code pc).isSome then none else do
        let load ← loadAt code pc
        let base ← trace.constant load.base
        let loc := base + load.displacement
        if readable loc && (trace.mem loc).isNone then some (trace.assign load.dst (.byte loc)) else none

variable {code : Fetch} {readable writable : Writable} {pc : UInt32} {trace next : Trace}
  {reg : Reg} (initial : Reg → UInt32) (data : Bytes)

theorem read_sound {value : Value} (found : trace.read reg = some value) :
    (trace.state pc initial data).cpu.read reg = eval data value := by
  by_cases zero : reg = 0
  · simp [Trace.read, zero] at found; subst value; simp [State.read, zero, eval]
  · simp [Trace.read, zero] at found; simp [Trace.state, State.read, zero, found]

theorem constant_sound {word : UInt32} (found : trace.constant reg = some word) :
    (trace.state pc initial data).cpu.read reg = word := by
  unfold Trace.constant at found
  split at found
  · rename_i value hit; cases found; exact read_sound initial data hit
  · contradiction

theorem advance_sound (ok : advance code readable writable pc trace = some next) :
    RV32Permissions.step code readable writable (trace.state pc initial data) =
      some (next.state (pc + 4) initial data) := by
  have here : (trace.state pc initial data).cpu.pc = pc := rfl
  unfold advance at ok
  split at ok
  · rename_i dst src imm decoded
    obtain ⟨word, hit, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp [RV32Permissions.step, RV32Leaf.step, here, decoded, execute, constant_sound initial data hit, State.write]
    simp only [Trace.state, Trace.assign, Machine.mk.injEq, State.mk.injEq, true_and, and_true]
    funext index; split <;> rfl
  · contradiction
  · rename_i noInst
    split at ok
    · rename_i store decoded
      obtain ⟨base, baseHit, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨value, hit, rest⟩ := Option.bind_eq_some_iff.mp rest
      split at rest <;> try contradiction
      rename_i allowed
      cases rest
      simp [RV32Permissions.step, RV32Leaf.step, here, noInst, decoded, Store.address,
        constant_sound initial data baseHit, read_sound initial data hit, allowed, guard, write]
      simp only [Trace.state, Trace.store, Machine.mk.injEq, true_and]
      funext index; unfold put; split <;> rfl
    · rename_i noStore
      cases stack : stackAt code pc with
      | some op => simp [stack] at ok
      | none =>
        simp only [stack, Option.isSome_none, Bool.false_eq_true, ite_false] at ok
        obtain ⟨load, decoded, rest⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨base, baseHit, rest⟩ := Option.bind_eq_some_iff.mp rest
        split at rest <;> try contradiction
        rename_i accepted
        simp at accepted
        obtain ⟨allowed, fresh⟩ := accepted
        cases rest
        have same : (trace.state pc initial data).data (base + load.displacement) =
            data (base + load.displacement) := by simp [Trace.state, fresh]
        simp [RV32Permissions.step, RV32Leaf.step, here, noInst, noStore, stack, decoded, Load.address,
          constant_sound initial data baseHit, allowed, guard, readByte, same, State.write]
        simp only [Trace.state, Trace.assign, Machine.mk.injEq, State.mk.injEq, true_and, and_true]
        funext index; split <;> rfl

def scan (code : Fetch) (readable writable : Writable) : Nat → UInt32 → Trace → Option Trace
  | 0, _, trace => some trace
  | fuel + 1, pc, trace => do
    let next ← advance code readable writable pc trace
    scan code readable writable fuel (pc + 4) next

theorem scan_sound {fuel : Nat} (ok : scan code readable writable fuel pc trace = some next) :
    RV32Permissions.run code readable writable fuel (trace.state pc initial data) =
      some (next.state (pc + UInt32.ofNat fuel * 4) initial data) := by
  induction fuel generalizing trace pc with
  | zero => cases ok; simp [RV32Permissions.run]
  | succ fuel ih =>
    rw [scan] at ok
    obtain ⟨mid, step, tail⟩ := Option.bind_eq_some_iff.mp ok
    have add : pc + UInt32.ofNat (fuel + 1) * 4 = pc + 4 + UInt32.ofNat fuel * 4 := by
      rw [UInt32.ofNat_add, UInt32.add_mul, UInt32.add_comm (UInt32.ofNat fuel * 4), UInt32.add_assoc]; rfl
    rw [add, RV32Permissions.run, advance_sound initial data step, Option.bind_some]; exact ih tail

theorem loaded_run {fuel : Nat} {bytes : List UInt8} (loaded : Loaded code pc bytes)
    (ok : scan (image pc bytes) readable writable fuel pc trace = some next) :
    RV32Permissions.run code readable writable fuel (trace.state pc initial data) =
      some (next.state (pc + UInt32.ofNat fuel * 4) initial data) :=
  (RV32Permissions.run_loaded loaded (scan_sound initial data ok)).1

end LeanNative.RV32ByteStream
