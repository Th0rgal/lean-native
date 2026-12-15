import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32AffineMatch

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (offset bias reject : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 30 ∧ pc.toNat + 30 < 2^32 ∧
    reject.toNat % 2 = 0 ∧ reject < pc ∧
    fetchInst code pc = some (.alu .add 10 11 9) ∧
    fetchInst code (pc + 4) = none ∧ storeAt code (pc + 4) = none ∧ stackAt code (pc + 4) = none ∧
    loadAt code (pc + 4) = some ⟨10, 10, offset⟩ ∧
    fetchInst code (pc + 8) = some (.immediate 8 9 bias) ∧
    fetchInst code (pc + 12) = some (.aluImm .and 8 8 255) ∧
    fetchInst code (pc + 16) = some (.equality false true 9 17 10) ∧
    fetchInst code (pc + 20) = some (.addi 9 1) ∧
    fetchInst code (pc + 22) = some (.equality false true 10 8 (0 - 22)) ∧
    fetchInst code (pc + 26) = some (.equality false false 10 8 (reject - (pc + 26))))

def agrees (data : Bytes) (base offset bias : UInt32) (index : Nat) : Prop :=
  (data (base + (UInt32.ofNat index + offset))).toUInt32 = (UInt32.ofNat index + bias) &&& 255

def compared (regs : Reg → UInt32) (data : Bytes) (offset bias : UInt32) (reg : Reg) :=
  if reg = 8 then (regs 9 + bias) &&& 255 else if reg = 10 then
    (data (regs 11 + (regs 9 + offset))).toUInt32 else regs reg

def advance (regs : Reg → UInt32) (reg : Reg) := if reg = 9 then regs 9 + 1 else regs reg

variable {pc offset bias reject : UInt32} {bytes : List UInt8}

theorem compare_run (valid : check pc bytes offset bias reject = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (access : readable (regs 11 + (regs 9 + offset)) = true) :
    RV32Permissions.run fetch readable writable 4 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 16, compared regs data offset bias⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, add, noReg, noStore, noStack, load, plus, mask, _⟩ := valid
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, add, noReg, noStore, noStack,
    load, plus, mask, execute, Op.eval, State.read, State.write, UInt32.add_assoc, Load.address,
    access, guard, readByte]
  funext reg
  by_cases first : reg = 8 <;> by_cases second : reg = 10 <;> simp [first, second, compared] <;> omega

theorem branch_run (valid : check pc bytes offset bias reject = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable
      (if regs 9 = regs 17 then 2 else if regs 10 = regs 8 then 3 else 4)
      ⟨⟨pc + 16, regs⟩, data⟩ = some ⟨⟨if regs 10 = regs 8 then
        (if regs 9 = regs 17 then pc + 30 else pc) else reject,
        if regs 9 = regs 17 then regs else advance regs⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, last, inc, back, fail⟩ := valid
  have target : pc + (26 + (reject - (pc + 26))) = reject := by
    rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  by_cases stop : regs 9 = regs 17
  · by_cases same : regs 10 = regs 8 <;>
      simp [stop, same, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, last, fail,
        execute, State.read, UInt32.add_assoc, target]
  by_cases same : regs 10 = regs 8
  · simp [stop, same, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, last, inc, back,
      execute, State.read, State.write, UInt32.add_assoc]
    refine ⟨by decide, ?_⟩
    funext reg; by_cases hit : reg = 9 <;> simp [advance, hit]
  · simp [stop, same, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, last, inc, back,
      fail, execute, State.read, State.write, UInt32.add_assoc, target]
    funext reg; by_cases hit : reg = 9 <;> simp [advance, hit]

def Kept (before result : Reg → UInt32) : Prop :=
  ∀ reg, reg ≠ 8 → reg ≠ 9 → reg ≠ 10 → result reg = before reg

theorem checked_run (valid : check pc bytes offset bias reject = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (index last : Nat) (small : last < 2^32) (le : index ≤ last)
    (start : regs 9 = UInt32.ofNat index) (stop : regs 17 = UInt32.ofNat last)
    (access : ∀ pos, index ≤ pos → pos ≤ last → readable (regs 11 + (UInt32.ofNat pos + offset)) = true) :
    ∃ steps result exit, RV32Permissions.run fetch readable writable steps ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨exit, result⟩, data⟩ ∧ Kept regs result ∧
      ((exit = pc + 30 ∧ ∀ pos, index ≤ pos → pos ≤ last → agrees data (regs 11) offset bias pos) ∨
       (exit = reject ∧ ∃ pos, index ≤ pos ∧ pos ≤ last ∧ ¬agrees data (regs 11) offset bias pos)) := by
  let mid := compared regs data offset bias
  have ran := compare_run valid loaded regs data readable writable (by rw [start]; exact access index (Nat.le_refl _) le)
  have branch := branch_run valid loaded mid data readable writable
  have equal : mid 10 = mid 8 ↔ agrees data (regs 11) offset bias index := by
    simp [mid, compared, start, agrees]
  have preserved : Kept regs mid := by
    intro reg first _ third; simp [mid, compared, first, third]
  have kept : Kept regs (advance mid) := by
    intro reg first second third
    simpa [advance, second] using preserved reg first second third
  by_cases done : index = last
  · have final : mid 9 = mid 17 := by simp [mid, compared, start, stop, done]
    rw [ite_eq_left final, ite_eq_left final, ite_eq_left final] at branch
    refine ⟨4 + 2, mid, _, by rw [RV32Permissions.run_append ran]; exact branch, preserved, ?_⟩
    by_cases same : mid 10 = mid 8
    · refine .inl ⟨ite_eq_left same, ?_⟩
      intro pos lower upper
      rw [show pos = index by omega]; exact equal.mp same
    · exact .inr ⟨ite_eq_right same, index, Nat.le_refl _, le, fun ok => same (equal.mpr ok)⟩
  have more : mid 9 ≠ mid 17 := by
    simp only [show mid 9 = regs 9 by rfl, show mid 17 = regs 17 by rfl, start, stop]
    intro eq
    have same := congrArg UInt32.toNat eq
    rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt small] at same
    contradiction
  rw [ite_eq_right more, ite_eq_right more, ite_eq_right more] at branch
  by_cases same : mid 10 = mid 8
  · rw [ite_eq_left same, ite_eq_left same] at branch
    have next : advance mid 9 = UInt32.ofNat (index + 1) := by
      change regs 9 + 1 = _
      rw [start, UInt32.ofNat_add]; rfl
    obtain ⟨steps, result, exit, tail, frame, outcome⟩ := checked_run valid loaded (advance mid) data
      readable writable (index + 1) last small (by omega) next stop (fun pos lower => access pos (by omega))
    refine ⟨4 + (3 + steps), result, exit, ?_, ?_, ?_⟩
    · rw [RV32Permissions.run_append ran, RV32Permissions.run_append branch]; exact tail
    · intro reg first second third
      exact (frame reg first second third).trans (kept reg first second third)
    · rcases outcome with ⟨hit, all⟩ | ⟨miss, pos, lower, upper, bad⟩
      · refine .inl ⟨hit, ?_⟩
        intro pos lower upper
        by_cases here : pos = index
        · subst pos; exact equal.mp same
        · exact all pos (by omega) upper
      · exact .inr ⟨miss, pos, by omega, upper, bad⟩
  · rw [ite_eq_right same, ite_eq_right same] at branch
    exact ⟨4 + 4, advance mid, reject, by rw [RV32Permissions.run_append ran]; exact branch,
      kept, .inr ⟨rfl, index, Nat.le_refl _, le, fun ok => same (equal.mpr ok)⟩⟩
termination_by last - index

end LeanNative.RV32AffineMatch
