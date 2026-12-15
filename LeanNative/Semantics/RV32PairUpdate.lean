import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32PairUpdate

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (reject : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 28 ∧ pc.toNat + 28 < 2^32 ∧
    reject.toNat % 2 = 0 ∧ reject < pc ∧
    fetchInst code pc = some (.immediate 9 16 1) ∧
    fetchInst code (pc + 4) = some (.equality true true 9 0 (reject - (pc + 4))) ∧
    fetchInst code (pc + 6) = some (.branch false 13 12 14) ∧
    fetchInst code (pc + 10) = some (.equality false false 14 12 (reject - (pc + 10))) ∧
    fetchInst code (pc + 14) = some (.equality false true 9 15 14) ∧
    fetchInst code (pc + 18) = some (.jump (reject - (pc + 18))) ∧
    fetchInst code (pc + 20) = some (.equality false false 9 14 (reject - (pc + 20))) ∧
    fetchInst code (pc + 24) = some (.equality false false 15 13 (reject - (pc + 24))))

def agrees (left right newLeft newRight next : UInt32) : Bool :=
  if next = 0 then false else if left ≤ right then next = newLeft && newRight = right
  else newLeft = left && next = newRight

def fuel (regs : Reg → UInt32) : Nat :=
  let next := regs 16 + 1
  if next = 0 then 2 else if regs 12 ≤ regs 13 then
    if next = regs 14 then 5 else 4
  else if regs 14 = regs 12 then if next = regs 15 then 5 else 6 else 4

def after (regs : Reg → UInt32) (reg : Reg) := if reg = 9 then regs 16 + 1 else regs reg

theorem checked_run {pc bytes reject} (valid : check pc bytes reject = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable (fuel regs) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if agrees (regs 12) (regs 13) (regs 14) (regs 15) (regs 16 + 1) then pc + 28 else reject,
        after regs⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, inc, zero, choose, first, second, jump, third, fourth⟩ := valid
  have target (off : UInt32) : pc + (off + (reject - (pc + off))) = reject := by
    rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  have update : (fun reg : Reg => if ¬reg = 0 ∧ reg = 9 then regs 16 + 1 else regs reg) = after regs := by
    funext reg; by_cases hit : reg = 9 <;> simp [hit, after]
  by_cases wrap : regs 16 + 1 = 0
  · simp [fuel, agrees, wrap, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      inc, zero, execute, State.read, State.write, UInt32.add_assoc, target]
    simpa [wrap] using update
  by_cases side : regs 12 ≤ regs 13
  · have ge := UInt32.not_lt.mpr side
    by_cases changed : regs 16 + 1 = regs 14
    · by_cases kept : regs 15 = regs 13 <;>
        simp [fuel, agrees, side, ge, changed, kept, RV32Permissions.run, RV32Permissions.step,
          RV32Leaf.step, inc, zero, choose, third, fourth, execute, State.read, State.write,
          UInt32.add_assoc, target, show regs 14 ≠ 0 from changed ▸ wrap] <;> simpa [changed] using update
    · simp [fuel, agrees, wrap, side, ge, changed, RV32Permissions.run, RV32Permissions.step,
        RV32Leaf.step, inc, zero, choose, third, execute, State.read, State.write,
        UInt32.add_assoc, target]
      exact update
  · have lt := UInt32.not_le.mp side
    by_cases kept : regs 14 = regs 12
    · by_cases changed : regs 16 + 1 = regs 15
      · simp [fuel, agrees, side, lt, changed, kept, RV32Permissions.run, RV32Permissions.step,
          RV32Leaf.step, inc, zero, choose, first, second, execute, State.read, State.write,
          UInt32.add_assoc, show regs 15 ≠ 0 from changed ▸ wrap]
        simpa [changed] using update
      · simp [fuel, agrees, wrap, side, lt, changed, kept, RV32Permissions.run, RV32Permissions.step,
          RV32Leaf.step, inc, zero, choose, first, second, jump, execute, State.read, State.write,
          UInt32.add_assoc, target]
        exact update
    · simp [fuel, agrees, wrap, side, lt, kept, RV32Permissions.run, RV32Permissions.step,
        RV32Leaf.step, inc, zero, choose, first, execute, State.read, State.write,
        UInt32.add_assoc, target]
      exact update

end LeanNative.RV32PairUpdate
