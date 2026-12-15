import LeanNative.Semantics.RV32Checksum
import LeanNative.Semantics.RV32WriteLoaded

set_option autoImplicit false

namespace LeanNative.RV32Transform

open RV32Leaf RV32Memory RV32Scalar RV32CopyRange RV32Checksum

abbrev Plan := Nat → List Nat

def value (read : Nat → UInt32) (plan : Plan) (index : Nat) : UInt8 :=
  (evalOffsets read (plan index)).toUInt8

structure Inputs (start : Machine) (readable writable : Writable) (read : Nat → UInt32)
    (count : Nat) : Prop where
  bounds : Bounds (start.cpu.read 11) (start.cpu.read 10) count
  source : ∀ index < count, readable (addr (start.cpu.read 11) index) = true ∧
    (start.data (addr (start.cpu.read 11) index)).toUInt32 = read (count + index)
  target : ∀ index < count, readable (addr (start.cpu.read 10) index) = true ∧
    (start.data (addr (start.cpu.read 10) index)).toUInt32 = read index ∧
    writable (addr (start.cpu.read 10) index) = true

structure Invariant (start current : Machine) (read : Nat → UInt32) (plan : Plan)
    (symbols : Symbols) (written : Nat) : Prop where
  regs : Tracks start.cpu current.cpu read symbols
  memory : MappedPrefix start.data current.data (start.cpu.read 10) written (value read plan)

variable {start current : Machine} {fetch : Fetch} {base : UInt32} {bytes : List UInt8}
  {readable writable : Writable} {read : Nat → UInt32} {plan : Plan} {symbols : Symbols}
  {count written : Nat}

def Advances (fetch : Fetch) (readable writable : Writable) (start current : Machine)
    (read : Nat → UInt32) (plan : Plan) (next : Symbols) (written : Nat) : Prop :=
  ∃ after, RV32Permissions.step fetch readable writable current = some after ∧
    after.cpu.pc = current.cpu.pc + 4 ∧ Invariant start after read plan next written

def slot (count : Nat) (op : Load) :=
  if op.base = 10 then op.displacement.toNat else count + op.displacement.toNat

theorem load_step (loaded : Loaded fetch base bytes) (input : Inputs start readable writable read count)
    (inv : Invariant start current read plan symbols written) {op : Load}
    (decoded : RV32ReadLoaded.check (image base bytes) current.cpu.pc op = true)
    (scratch : temporary op.dst = true) (pointer : symbols op.base = none)
    (inside : op.displacement.toNat < count) (within : written ≤ count)
    (safe : op.base = 11 ∨ (op.base = 10 ∧ written ≤ op.displacement.toNat)) :
    Advances fetch readable writable start current read plan
      (RV32Checksum.put symbols op.dst [slot count op]) written := by
  have address : op.address current.cpu = addr (start.cpu.read op.base) op.displacement.toNat := by
    simp [Load.address, addr, inv.regs.original _ pointer]
  have facts : readable (op.address current.cpu) = true ∧
      (current.data (op.address current.cpu)).toUInt32 = read (slot count op) := by
    rw [address, slot]
    rcases safe with src | ⟨dst, later⟩
    · rw [src, ite_eq_right (by decide), inv.memory.frame _ (by
        rw [addr_nat input.bounds.srcEnd inside]; have apart := input.bounds.disjoint; omega)]
      exact input.source _ inside
    · rw [dst, ite_eq_left rfl, inv.memory.frame _ (by rw [addr_nat input.bounds.dstEnd inside]; omega)]
      exact ⟨(input.target _ inside).1, (input.target _ inside).2.1⟩
  refine ⟨readByte current op, RV32ReadLoaded.step_loaded loaded decoded facts.1, rfl,
    inv.regs.write scratch ?_, inv.memory⟩
  simp [evalOffsets, facts.2]

theorem store_step (loaded : Loaded fetch base bytes) (input : Inputs start readable writable read count)
    (inv : Invariant start current read plan symbols written) {src : Reg} {indices : List Nat}
    (decoded : RV32WriteLoaded.check (image base bytes) current.cpu.pc ⟨10, src, UInt32.ofNat written⟩ = true)
    (pointer : symbols 10 = none) (inside : written < count) (known : symbols src = some indices)
    (correct : matchesOffsets indices (plan written) = true) :
    Advances fetch readable writable start current read plan symbols (written + 1) := by
  have address : Store.address ⟨10, src, UInt32.ofNat written⟩ current.cpu = addr (start.cpu.read 10) written := by
    simp [Store.address, addr, inv.regs.original _ pointer]
  refine ⟨_, RV32WriteLoaded.step_loaded loaded decoded (by rw [address]; exact (input.target _ inside).2.2),
    rfl, ⟨inv.regs.original, inv.regs.known, inv.regs.saved⟩, ?_⟩
  simp only [write, address, inv.regs.known src indices known, matches_correct read correct]
  exact inv.memory.extend input.bounds.dstEnd inside

def scan (code : Fetch) (count : Nat) (plan : Plan) : Nat → UInt32 → Symbols → Nat → Bool
  | 0, here, symbols, done =>
    decide (done = count ∧ symbols 10 = none ∧ fetchInst code here = some (.jalr 0 1 0))
  | fuel + 1, here, symbols, done =>
    match fetchInst code here with
    | some (.alu .xor dst left right) =>
      match symbols left, symbols right with
      | some first, some second =>
        temporary dst && scan code count plan fuel (here + 4)
          (RV32Checksum.put symbols dst (first ++ second)) done
      | _, _ => false
    | _ =>
      match storeAt code here with
      | some op =>
        match symbols op.src with
        | some indices =>
          RV32WriteLoaded.check code here ⟨10, op.src, UInt32.ofNat done⟩ &&
          decide (symbols 10 = none ∧ done < count) && matchesOffsets indices (plan done) &&
          scan code count plan fuel (here + 4) symbols (done + 1)
        | none => false
      | none =>
        match loadAt code here with
        | none => false
        | some op =>
          RV32ReadLoaded.check code here op && temporary op.dst &&
          decide (symbols op.base = none ∧ op.displacement.toNat < count ∧
            (op.base = 11 ∨ (op.base = 10 ∧ done ≤ op.displacement.toNat))) &&
          scan code count plan fuel (here + 4) (RV32Checksum.put symbols op.dst [slot count op]) done

def Returns (fetch : Fetch) (readable writable : Writable) (start current : Machine)
    (steps count : Nat) (expected : Nat → UInt8) : Prop :=
  ∃ final, RV32Permissions.run fetch readable writable steps current = some final ∧
    final.cpu.pc = start.cpu.read 1 ∧ final.cpu.read 10 = start.cpu.read 10 ∧
    (∀ reg, temporary reg = false → final.cpu.read reg = start.cpu.read reg) ∧
    MappedPrefix start.data final.data (start.cpu.read 10) count expected

theorem scan_correct (loaded : Loaded fetch base bytes) (input : Inputs start readable writable read count)
    (link : aligned false (start.cpu.read 1)) (inv : Invariant start current read plan symbols written)
    (within : written ≤ count) {fuel : Nat}
    (valid : scan (image base bytes) count plan fuel current.cpu.pc symbols written = true) :
    Returns fetch readable writable start current (fuel + 1) count (value read plan) := by
  induction fuel generalizing current symbols written with
  | zero =>
    rw [scan, decide_eq_true_eq] at valid
    obtain ⟨rfl, pointer, ret⟩ := valid
    refine ⟨⟨execute current.cpu (.jalr 0 1 0), current.data⟩, ?_, ?_, ?_, ?_, inv.memory⟩
    · simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, fetch_loaded loaded ret]
    · simp [execute, State.write, inv.regs.original 1 (inv.regs.saved 1 (by decide)), aligned_mask link]
    · simpa [execute, State.write, State.read] using inv.regs.original 10 pointer
    · intro reg keep
      simpa [execute, State.write, State.read] using inv.regs.original reg (inv.regs.saved reg keep)
  | succ fuel ih =>
    suffices ∃ next done, Advances fetch readable writable start current read plan next done ∧
        done ≤ count ∧ scan (image base bytes) count plan fuel (current.cpu.pc + 4) next done = true by
      obtain ⟨next, done, ⟨after, stepped, advanced, invariant⟩, bound, tail⟩ := this
      rw [← advanced] at tail
      obtain ⟨final, ran, post⟩ := ih invariant bound tail
      exact ⟨final, by rw [RV32Permissions.run, stepped, Option.bind_some]; exact ran, post⟩
    rw [scan] at valid
    split at valid
    · split at valid
      · obtain ⟨scratch, tail⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨after, stepped, advanced, tracks⟩ := RV32Checksum.xor_step
          (readable := readable) (writable := writable) (data := current.data) loaded inv.regs
          (by assumption) scratch (by assumption) (by assumption)
        exact ⟨_, written, ⟨⟨after, current.data⟩, stepped, advanced, tracks, inv.memory⟩, within, tail⟩
      · contradiction
    · split at valid
      · split at valid
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
          obtain ⟨⟨⟨decoded, pointer, inside⟩, result⟩, tail⟩ := valid
          exact ⟨_, _, store_step loaded input inv decoded pointer inside (by assumption) result, inside, tail⟩
        · contradiction
      · split at valid
        · contradiction
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
          obtain ⟨⟨⟨decoded, scratch⟩, pointer, inside, safe⟩, tail⟩ := valid
          exact ⟨_, _, load_step loaded input inv decoded scratch pointer inside within safe, within, tail⟩

end LeanNative.RV32Transform
