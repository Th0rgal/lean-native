import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32BoundedPair

open RV32Leaf RV32Scalar RV32Memory

def accepts (limit left right : UInt32) : Bool :=
  left ≤ limit && right ≤ limit &&
    ((left = 0 && right = 0) || left + 1 = right || right + 1 = left)

def upper (limit : UInt32) := (limit + 2048) &&& 0xfffff000

def check (pc : UInt32) (bytes : List UInt8) (limit accept : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 38 ∧ pc.toNat + 38 < 2^32 ∧
    accept.toNat % 2 = 0 ∧ pc.toNat + 38 < accept.toNat ∧ limit < 0xffffffff ∧
    fetchInst code pc = some (.immediate 9 0 (upper limit)) ∧
    fetchInst code (pc + 4) = some (.immediate 9 9 (limit - upper limit)) ∧
    fetchInst code (pc + 8) = some (.branch true 9 12 30) ∧
    fetchInst code (pc + 12) = some (.branch true 9 13 26) ∧
    fetchInst code (pc + 16) = some (.alu .or 9 12 13) ∧
    fetchInst code (pc + 20) = some (.equality true true 9 0 (accept - (pc + 20))) ∧
    fetchInst code (pc + 22) = some (.immediate 9 12 1) ∧
    fetchInst code (pc + 26) = some (.equality false true 9 13 (accept - (pc + 26))) ∧
    fetchInst code (pc + 30) = some (.immediate 9 13 1) ∧
    fetchInst code (pc + 34) = some (.equality false true 9 12 (accept - (pc + 34))))

def fuel (limit left right : UInt32) : Nat :=
  if limit < left then 3 else if limit < right then 4 else
  if left = 0 ∧ right = 0 then 6 else if left + 1 = right then 8 else 10

def after (regs : Reg → UInt32) (limit : UInt32) (reg : Reg) : UInt32 :=
  if reg ≠ 9 then regs reg else
  if limit < regs 12 ∨ limit < regs 13 then limit else
  if regs 12 = 0 ∧ regs 13 = 0 then 0 else
  if regs 12 + 1 = regs 13 then regs 13 else regs 13 + 1

private def bounded (regs : Reg → UInt32) (limit : UInt32) (reg : Reg) :=
  if reg = 9 then limit else regs reg

private theorem bounds {pc bytes limit accept} (valid : check pc bytes limit accept = true)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run (image pc bytes) readable writable (if limit < regs 12 then 3 else 4)
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨if limit < regs 12 ∨ limit < regs 13 then pc + 38 else pc + 16,
        bounded regs limit⟩, data⟩ := by
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, _, hi, lo, first, second, _⟩ := valid
  have sum : upper limit + (limit - upper limit) = limit := by
    rw [UInt32.add_comm, UInt32.sub_add_cancel]
  by_cases left : limit < regs 12
  · simp [left, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, hi, lo, sum, first,
      execute, State.read, State.write, UInt32.add_assoc]
    funext reg; by_cases scratch : reg = 9 <;> simp [bounded, scratch]
  by_cases right : limit < regs 13 <;>
    simp [left, right, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, hi, lo, sum,
      first, second, execute, State.read, State.write, UInt32.add_assoc] <;>
    funext reg <;> by_cases scratch : reg = 9 <;> simp [bounded, scratch]

theorem checked_run {pc bytes limit accept} (valid : check pc bytes limit accept = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable (fuel limit (regs 12) (regs 13)) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if accepts limit (regs 12) (regs 13) then accept else pc + 38, after regs limit⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  have start := bounds valid regs data readable writable
  have early (fail : limit < regs 12 ∨ limit < regs 13) : after regs limit = bounded regs limit := by
    funext reg; by_cases scratch : reg = 9 <;> simp [scratch, after, bounded, fail]
  by_cases left : limit < regs 12
  · simpa [left, fuel, accepts, UInt32.not_le.mpr left, early (.inl left)] using start
  by_cases right : limit < regs 13
  · simpa [left, right, fuel, accepts, UInt32.not_le.mpr right, early (.inr right)] using start
  simp only [left, right, or_self, ite_false] at start
  have lbound := UInt32.not_lt.mp left
  have rbound := UInt32.not_lt.mp right
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, combine, zero, inc, eq, inc', eq'⟩ := valid
  have target (off : UInt32) : pc + (off + (accept - (pc + off))) = accept := by
    rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  simp only [fuel, left, right, ite_false, accepts, lbound, rbound, decide_true, Bool.true_and]
  by_cases empty : regs 12 = 0 ∧ regs 13 = 0
  · rw [ite_eq_left empty, show 6 = 4 + 2 by rfl, RV32Permissions.run_append start]
    simp [empty.1, empty.2, RV32Permissions.run, RV32Permissions.step, bounded,
      RV32Leaf.step, combine, zero, execute, State.read, State.write, Op.eval, UInt32.add_assoc, target]
    funext reg; by_cases scratch : reg = 9 <;> simp [after, scratch, empty.1, empty.2]
  rw [ite_eq_right empty]
  by_cases adjacent : regs 12 + 1 = regs 13
  · rw [ite_eq_left adjacent, show 8 = 4 + 4 by rfl, RV32Permissions.run_append start]
    simp [empty, adjacent, bounded, RV32Permissions.run,
      RV32Permissions.step, RV32Leaf.step, combine, zero, inc, eq,
      execute, State.read, State.write, Op.eval, UInt32.or_eq_zero_iff, UInt32.add_assoc, target]
    funext reg; by_cases scratch : reg = 9 <;> simp [after, scratch, left, right, empty, adjacent]
  rw [ite_eq_right adjacent, show 10 = 4 + 6 by rfl, RV32Permissions.run_append start]
  simp [empty, adjacent, bounded, RV32Permissions.run,
    RV32Permissions.step, RV32Leaf.step, combine, zero, inc, eq, inc', eq',
    execute, State.read, State.write, Op.eval, UInt32.or_eq_zero_iff, UInt32.add_assoc]
  constructor
  · by_cases last : regs 13 + 1 = regs 12 <;> simp [last, target]
  · funext reg; by_cases scratch : reg = 9 <;> simp [after, scratch, left, right, empty, adjacent]

end LeanNative.RV32BoundedPair
