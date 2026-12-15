import LeanNative.Semantics.RV32BoundedPair

set_option autoImplicit false

namespace LeanNative.RV32MaxGuard

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (expected flag limit reject : UInt32) : Bool :=
  let code := image pc bytes
  let high := RV32BoundedPair.upper (limit - 1)
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 32 ∧ pc.toNat + 32 < 2^32 ∧
    reject.toNat % 2 = 0 ∧ reject < pc ∧ 0 < limit ∧
    fetchInst code pc = some (.compact .add 16 0 12) ∧
    fetchInst code (pc + 2) = some (.branch true 13 12 6) ∧
    fetchInst code (pc + 6) = some (.compact .add 16 0 13) ∧
    fetchInst code (pc + 8) = some (.immediate 9 0 expected) ∧
    fetchInst code (pc + 12) = some (.equality false false 10 9 (reject - (pc + 12))) ∧
    fetchInst code (pc + 16) = some (.li 10 flag) ∧
    fetchInst code (pc + 18) = some (.equality false false 11 10 (reject - (pc + 18))) ∧
    fetchInst code (pc + 22) = some (.immediate 10 0 high) ∧
    fetchInst code (pc + 26) = some (.addi 10 (limit - 1 - high)) ∧
    fetchInst code (pc + 28) = some (.branch true 10 16 (reject - (pc + 28))))

def maximum (left right : UInt32) := if left < right then right else left

def selected (regs : Reg → UInt32) (reg : Reg) :=
  if reg = 16 then maximum (regs 12) (regs 13) else regs reg

def selectFuel (regs : Reg → UInt32) := if regs 13 < regs 12 then 2 else 3

def guardFuel (regs : Reg → UInt32) (expected flag : UInt32) :=
  if regs 10 ≠ expected then 2 else if regs 11 ≠ flag then 4 else 7

def after (regs : Reg → UInt32) (expected flag limit : UInt32) (reg : Reg) :=
  if reg = 9 then expected else if reg = 10 ∧ regs 10 = expected then
    if regs 11 = flag then limit - 1 else flag
  else selected regs reg

private theorem select_run {pc bytes expected flag limit reject}
    (valid : check pc bytes expected flag limit reject = true)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run (image pc bytes) readable writable (selectFuel regs) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 8, selected regs⟩, data⟩ := by
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, _, move, branch, other, _⟩ := valid
  by_cases less : regs 13 < regs 12
  · have ge := UInt32.lt_asymm less
    simp [selectFuel, less, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      move, branch, execute, Op.eval, State.read, State.write, UInt32.add_assoc]
    funext reg; by_cases hit : reg = 16 <;> simp [selected, maximum, ge, hit]
  · have eq : maximum (regs 12) (regs 13) = regs 13 := by
      unfold maximum
      split
      · rfl
      · rename_i other
        exact UInt32.le_antisymm (UInt32.not_lt.mp less) (UInt32.not_lt.mp other)
    simp [selectFuel, less, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      move, branch, other, execute, Op.eval, State.read, State.write, UInt32.add_assoc]
    funext reg; by_cases hit : reg = 16 <;> simp [selected, hit, eq]

theorem checked_run {pc bytes expected flag limit reject}
    (valid : check pc bytes expected flag limit reject = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable (selectFuel regs + guardFuel regs expected flag)
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨if regs 10 = expected ∧ regs 11 = flag ∧
        maximum (regs 12) (regs 13) < limit then pc + 32 else reject,
        after regs expected flag limit⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  rw [RV32Permissions.run_append (select_run valid regs data readable writable)]
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, positive, _, _, _, load, first, set, second, hi, lo, last⟩ := valid
  have target (off : UInt32) : pc + (off + (reject - (pc + off))) = reject := by
    rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  by_cases same : regs 10 = expected
  · by_cases matchesFlag : regs 11 = flag
    · have sum (high : UInt32) : high + (limit - 1 - high) = limit - 1 := by
        rw [UInt32.add_comm, UInt32.sub_add_cancel]
      have threshold (value : UInt32) : limit - 1 < value ↔ ¬value < limit := by
        have pos := UInt32.lt_iff_toNat_lt.mp positive
        have one : (1 : UInt32).toNat = 1 := rfl
        rw [UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _
          (UInt32.le_iff_toNat_le.mpr (by omega))]
        constructor <;> intro bound <;> omega
      simp [guardFuel, same, matchesFlag, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
        load, first, set, second, hi, lo, last, execute, State.read, State.write, selected,
        UInt32.add_assoc, sum, threshold]
      constructor
      · by_cases small : maximum (regs 12) (regs 13) < limit
        · simp [small, UInt32.not_le.mpr small]
        · simp [small, UInt32.not_lt.mp small, target]
      · funext reg; by_cases arg : reg = 10 <;> by_cases tmp : reg = 9 <;>
          simp [after, selected, same, matchesFlag, arg, tmp] <;> omega
    · simp [guardFuel, same, matchesFlag, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
        load, first, set, second, execute, State.read, State.write, selected, UInt32.add_assoc, target]
      funext reg; by_cases arg : reg = 10 <;> by_cases tmp : reg = 9 <;>
        simp [after, selected, same, matchesFlag, arg, tmp] <;> omega
  · simp [guardFuel, same, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      load, first, execute, State.read, State.write, selected, UInt32.add_assoc, target]
    funext reg; by_cases tmp : reg = 9 <;> simp [after, selected, same, tmp]

end LeanNative.RV32MaxGuard
