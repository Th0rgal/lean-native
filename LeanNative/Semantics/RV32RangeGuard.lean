import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32RangeGuard

open RV32Leaf RV32Scalar RV32Memory

def Fits (capacity src dst len : UInt32) : Prop :=
  src.toNat + len.toNat ≤ capacity.toNat ∧ dst.toNat + len.toNat ≤ capacity.toNat

instance (capacity src dst len : UInt32) : Decidable (Fits capacity src dst len) :=
  inferInstanceAs (Decidable (_ ∧ _))

def accepts (capacity src dst len : UInt32) : Bool :=
  src ≤ capacity && dst ≤ capacity && len ≤ capacity - src && len ≤ capacity - dst

theorem accepts_iff (capacity src dst len : UInt32) :
    accepts capacity src dst len = true ↔ Fits capacity src dst len := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, Fits]
  constructor
  · rintro ⟨⟨⟨hs, hd⟩, left⟩, right⟩
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ hs] at left
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ hd] at right
    rw [UInt32.le_iff_toNat_le] at hs hd
    exact ⟨by omega, by omega⟩
  · rintro ⟨left, right⟩
    have hs : src ≤ capacity := by rw [UInt32.le_iff_toNat_le]; omega
    have hd : dst ≤ capacity := by rw [UInt32.le_iff_toNat_le]; omega
    refine ⟨⟨⟨hs, hd⟩, ?_⟩, ?_⟩
    · rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ hs]; omega
    · rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ hd]; omega

def check (code : Fetch) (pc capacity reject : UInt32) : Bool :=
  decide (pc.toNat % 2 = 0 ∧ pc.toNat + 26 ≤ 2^32 ∧ reject ≠ 26 ∧
    fetchInst code pc = some (.li 15 capacity) ∧
    fetchInst code (pc + 2) = some (.compact .add 14 0 10) ∧
    fetchInst code (pc + 4) = some (.branch true 15 11 (reject - 4)) ∧
    fetchInst code (pc + 8) = some (.branch true 15 12 (reject - 8)) ∧
    fetchInst code (pc + 12) = some (.alu .sub 10 15 11) ∧
    fetchInst code (pc + 16) = some (.branch true 10 13 (reject - 16)) ∧
    fetchInst code (pc + 20) = some (.compact .sub 15 15 12) ∧
    fetchInst code (pc + 22) = some (.branch true 15 13 (reject - 22)))

def steps (capacity src dst len : UInt32) : Nat :=
  if capacity < src then 3 else if capacity < dst then 4 else if capacity - src < len then 6 else 8

def after (regs : Reg → UInt32) (capacity : UInt32) (reg : Reg) : UInt32 :=
  if reg = 14 then regs 10 else
  if reg = 10 then if capacity < regs 11 ∨ capacity < regs 12 then regs 10 else capacity - regs 11 else
  if reg = 15 then if capacity < regs 11 ∨ capacity < regs 12 ∨ capacity - regs 11 < regs 13 then
    capacity else capacity - regs 12 else regs reg

private theorem offset (reject delta : UInt32) : delta + (reject - delta) = reject := by
  rw [UInt32.add_comm, UInt32.sub_add_cancel]

theorem guard_run {code : Fetch} {pc capacity reject : UInt32} (checked : check code pc capacity reject = true)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run code readable writable (steps capacity (regs 11) (regs 12) (regs 13))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨pc + (if Fits capacity (regs 11) (regs 12) (regs 13) then 26 else reject),
        after regs capacity⟩, data⟩ := by
  simp only [check, decide_eq_true_eq] at checked
  obtain ⟨_, _, _, li, save, src, dst, subS, testS, subD, testD⟩ := checked
  simp only [← accepts_iff]
  by_cases first : capacity < regs 11
  · have denied := UInt32.not_le.mpr first
    simp [steps, first, accepts, denied, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      execute, State.read, State.write, Op.eval, li, save, src, UInt32.add_assoc, offset]
    funext reg
    by_cases null : reg = 0
    · subst reg; rfl
    by_cases tmp : reg = 10
    · subst reg; simp [after, first]
    simp [after, first, null, tmp]
  by_cases second : capacity < regs 12
  · have denied := UInt32.not_le.mpr second
    simp [steps, first, second, accepts, denied, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      execute, State.read, State.write, Op.eval, li, save, src, dst, UInt32.add_assoc, offset]
    funext reg
    by_cases null : reg = 0
    · subst reg; rfl
    by_cases tmp : reg = 10
    · subst reg; simp [after, second]
    simp [after, second, null, tmp]
  by_cases third : capacity - regs 11 < regs 13
  · have denied := UInt32.not_le.mpr third
    simp [steps, first, second, third, accepts, denied, RV32Permissions.run, RV32Permissions.step,
      RV32Leaf.step, execute, State.read, State.write, Op.eval, li, save, src, dst, subS, testS,
      UInt32.add_assoc, offset]
    funext reg
    by_cases null : reg = 0
    · subst reg; rfl
    by_cases tmp : reg = 10
    · subst reg; simp [after, first, second]
    simp [after, first, second, third, null, tmp]
  simp [steps, first, second, third, accepts, UInt32.not_lt.mp first, UInt32.not_lt.mp second,
    UInt32.not_lt.mp third, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute,
    State.read, State.write, Op.eval, li, save, src, dst, subS, testS, subD, testD, UInt32.add_assoc]
  constructor
  · by_cases fourth : capacity - regs 12 < regs 13
    · simp [fourth, UInt32.not_le.mpr fourth, offset]
    · simp [fourth, UInt32.not_lt.mp fourth]
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases tmp : reg = 15
  · subst reg; simp [after, first, second, third]
  by_cases out : reg = 10
  · subst reg; simp [after, first, second]
  simp [after, null, tmp, out]

end LeanNative.RV32RangeGuard
