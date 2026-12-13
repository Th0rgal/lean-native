import LeanNative.Semantics.RV32ForwardPeel

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory

def checkSetup (code : Fetch) (pc lower : UInt32) : Bool :=
  decide (fetchInst code (pc + 78) = some (.immediate 10 10 lower) ∧
    fetchInst code (pc + 82) = some (.jr 1) ∧
    fetchInst code (pc + 124) = some (.immediate 6 13 (-1)) ∧
    fetchInst code (pc + 128) = some (.immediate 13 11 1) ∧
    fetchInst code (pc + 132) = some (.immediate 10 10 lower) ∧
    fetchInst code (pc + 136) = some (.alu .add 16 10 13) ∧
    fetchInst code (pc + 140) = some (.addi 12 1) ∧
    fetchInst code (pc + 142) = some (.alu .add 5 10 12) ∧
    fetchInst code (pc + 146) = some (.li 17 1) ∧
    fetchInst code (pc + 148) = some (.jump 12))

def prepared (regs : Reg → UInt32) (reg : Reg) : UInt32 :=
  if reg = 17 then 1 else if reg = 5 then regs 10 + (regs 12 + 1) else
  if reg = 12 then regs 12 + 1 else if reg = 16 then regs 10 + (regs 11 + 1) else
  if reg = 13 then regs 11 + 1 else if reg = 6 then regs 13 + (-1) else
  if reg = 15 then regs 14 + 1 else regs reg

def CallerFrame (before after : Reg → UInt32) : Prop :=
  ∀ reg, reg ≠ 5 → reg ≠ 6 → reg ≠ 11 → reg ≠ 12 → reg ≠ 13 → reg ≠ 14 →
    reg ≠ 15 → reg ≠ 16 → reg ≠ 17 → after reg = before reg

variable {code : Fetch} {pc upper lower : UInt32} {regs : Reg → UInt32}
  {bits : Fin 32} {readable writable : Writable}

theorem prepared_cursor (regs : Reg → UInt32) :
    Cursor (prepared regs) (regs 10) (regs 11) (regs 12) (regs 14 + 1) (regs 13) 1 := by
  constructor
  · change regs 11 + 1 + regs 14 = _
    rw [UInt32.add_assoc, UInt32.add_comm 1 (regs 14)]
  · change regs 12 + 1 + regs 14 = _
    rw [UInt32.add_assoc, UInt32.add_comm 1 (regs 14)]
  · rfl
  · rfl
  · rfl
  · change regs 13 + (-1) + 1 = _
    rw [UInt32.add_assoc, show (-1 : UInt32) + 1 = 0 by decide, UInt32.add_zero]

theorem prepared_frame {out : Reg → UInt32} (kept : Preserved (prepared regs) out) :
    CallerFrame regs out := by
  intro reg target limit tmp dst src index byte fromPtr last
  rw [kept reg tmp index byte]
  simp [prepared, target, limit, dst, src, byte, fromPtr, last]

theorem setup_run (checked : checkSetup code pc lower = true) (ptr : upper + lower = regs 10)
    (data : Bytes) (byte : UInt8) :
    RV32Permissions.run code readable writable 8 ⟨⟨pc + 124, peeled regs upper byte⟩, data⟩ =
      some ⟨⟨pc + 160, prepared regs⟩, data⟩ := by
  simp only [checkSetup, decide_eq_true_eq] at checked
  obtain ⟨_, _, limit, src, base, fromPtr, dst, toPtr, marker, jump⟩ := checked
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval, State.read,
    State.write, limit, src, base, fromPtr, dst, toPtr, marker, jump, UInt32.add_assoc, ptr,
    peeled, staged]
  funext reg
  by_cases null : reg = 0
  · subst reg; simp [prepared]
  by_cases out : reg = 10
  · subst reg; simp [prepared]
  by_cases target : reg = 5
  · subst reg; simp [prepared]
  by_cases source : reg = 16
  · subst reg; simp [prepared]
  by_cases last : reg = 17
  · subst reg; simp [prepared]
  by_cases tmp : reg = 15
  · subst reg; simp [prepared]
  simp [prepared, null, out, target, source, last, tmp]

theorem short_return (checked : checkSetup code pc lower = true) (ptr : upper + lower = regs 10)
    (data : Bytes) (byte : UInt8) :
    ∃ out, RV32Permissions.run code readable writable 2 ⟨⟨pc + 78, peeled regs upper byte⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, out⟩, data⟩ ∧ CallerFrame regs out := by
  simp only [checkSetup, decide_eq_true_eq] at checked
  obtain ⟨addi, ret, _⟩ := checked
  refine ⟨peeled regs (regs 10) byte, ?_, ?_⟩
  · simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
      State.write, addi, ret, UInt32.add_assoc, ptr, peeled, staged]
    funext reg
    by_cases out : reg = 10
    · subst reg; rfl
    simp [out, peeled, staged]
  · intro reg target _ _ _ _ _ tmp source last
    by_cases out : reg = 10
    · subst reg; rfl
    simp [peeled, staged, target, tmp, source, last, out]

theorem empty_return (checked : checkPeel code pc upper lower bits = true)
    (body : checkBody code (pc + 160) bits = true) (data : Bytes) (done : ¬regs 14 < regs 13) :
    RV32Permissions.run code readable writable 2 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, data⟩ := by
  simp only [checkPeel, checkBody, Bool.and_eq_true, decide_eq_true_eq] at checked body
  obtain ⟨⟨⟨entry, _⟩, _⟩, _⟩ := checked
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, ret⟩, _⟩, _⟩ := body
  simp [UInt32.add_assoc] at ret
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, entry, ret, execute, State.read, done]

end LeanNative.RV32ForwardBytes
