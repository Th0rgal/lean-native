import LeanNative.Semantics.RV32FillSetup
import LeanNative.Semantics.RV32FillLoop

set_option autoImplicit false

namespace LeanNative.RV32PartialFill

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange

def checkCall (pc : UInt32) (bytes : List UInt8) (target : UInt32) (src : Reg)
    (count : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 12 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    src ≠ 0 ∧ src ≠ 12 ∧
    fetchInst code pc = some (.immediate 12 0 count) ∧
    fetchInst code (pc + 4) = some (.compact .add 10 0 src) ∧
    fetchInst code (pc + 6) = some (.li 11 0) ∧
    fetchInst code (pc + 8) = some (.jal 1 (target - (pc + 8))))

def checkGuard (target : UInt32) (bytes : List UInt8) (base capacity count : UInt32) : Bool :=
  RV32FillSetup.checkGuard target bytes base capacity && decide (count ≠ 0 ∧ count ≤ capacity)

def afterCall (regs : Reg → UInt32) (pc base count : UInt32) (reg : Reg) : UInt32 :=
  if reg = 1 then pc + 12 else if reg = 11 then 0 else if reg = 10 then base else
  if reg = 12 then count else regs reg

def after (regs : Reg → UInt32) (pc base capacity count : UInt32) (reg : Reg) : UInt32 :=
  if reg = 13 then base else if reg = 14 then capacity else afterCall regs pc base count reg

variable {pc target base capacity count : UInt32} {src : Reg} {fetch : Fetch}
  {callBytes guardBytes loopBytes : List UInt8}

theorem call_run (valid : checkCall pc callBytes target src count = true)
    (loaded : Loaded fetch pc callBytes) (regs : Reg → UInt32) (source : regs src = base)
    (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 4 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨target, afterCall regs pc base count⟩, data⟩ := by
  obtain ⟨_, _, _, live, distinct, size, move, zero, jump⟩ := of_decide_eq_true valid
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, Op.eval, UInt32.add_assoc, live, distinct, source, fetch_loaded loaded size,
    fetch_loaded loaded move, fetch_loaded loaded zero, fetch_loaded loaded jump]
  constructor
  · rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  · funext reg
    by_cases null : reg = 0
    · subst reg; rfl
    simp [afterCall, null]

theorem guard_run (valid : checkGuard target guardBytes base capacity count = true)
    (loaded : Loaded fetch target guardBytes) (regs : Reg → UInt32) (pc : UInt32)
    (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 9 ⟨⟨target, afterCall regs pc base count⟩, data⟩ =
      some ⟨⟨target + 28, after regs pc base capacity count⟩, data⟩ := by
  simp only [checkGuard, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨guard, nonzero, fits⟩ := valid
  have enough : ¬ capacity < count := Nat.not_lt_of_ge (show count.toNat ≤ capacity.toNat from fits)
  obtain ⟨_, _, _, _, _, upper, move, diff, limit, offset, remaining, bound, dst,
    empty⟩ := of_decide_eq_true guard
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, Op.eval, afterCall, UInt32.add_assoc, nonzero, enough,
    fetch_loaded loaded upper, fetch_loaded loaded move, fetch_loaded loaded diff,
    fetch_loaded loaded limit, fetch_loaded loaded offset, fetch_loaded loaded remaining,
    fetch_loaded loaded bound, fetch_loaded loaded dst, fetch_loaded loaded empty]
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases ptr : reg = 13
  · subst reg; rfl
  by_cases cap : reg = 14 <;> simp [after, afterCall, null, ptr, cap]

theorem checked_run (call : checkCall pc callBytes target src count = true)
    (guard : checkGuard target guardBytes base capacity count = true)
    (loadedCall : Loaded fetch pc callBytes) (loadedGuard : Loaded fetch target guardBytes)
    (regs : Reg → UInt32) (source : regs src = base) (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 13 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨target + 28, after regs pc base capacity count⟩, data⟩ := by
  exact (RV32Permissions.run_append (call_run call loadedCall regs source data readable writable) 9).trans
    (guard_run guard loadedGuard regs pc data readable writable)

theorem checked_fill (call : checkCall pc callBytes target src count = true)
    (guard : checkGuard target guardBytes base capacity count = true)
    (loop : RV32FillLoop.check (target + 28) loopBytes = true)
    (loadedCall : Loaded fetch pc callBytes) (loadedGuard : Loaded fetch target guardBytes)
    (loadedLoop : Loaded fetch (target + 28) loopBytes)
    (regs : Reg → UInt32) (source : regs src = base) (data : Bytes) (readable writable : Writable)
    (access : ∀ pos, pos < count.toNat → writable (addr base pos) = true) :
    ∃ result final, RV32Permissions.run fetch readable writable (13 + (4 * count.toNat + 1))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨(pc + 12) &&& 0xfffffffe, result⟩, final⟩ ∧
      (∀ reg, reg ≠ 12 → reg ≠ 13 → result reg = after regs pc base capacity count reg) ∧
      result 12 = 0 ∧ (∀ pos, pos < count.toNat → final (addr base pos) = 0) ∧
      ∀ loc : UInt32, loc.toNat < base.toNat ∨ base.toNat + count.toNat ≤ loc.toNat →
        final loc = data loc := by
  have setup := checked_run call guard loadedCall loadedGuard regs source data readable writable
  simp only [checkGuard, Bool.and_eq_true, decide_eq_true_eq] at guard
  obtain ⟨valid, nonzero, bound⟩ := guard
  change count.toNat ≤ capacity.toNat at bound
  have positive : 0 < count.toNat := Nat.pos_of_ne_zero fun eq =>
    nonzero (UInt32.toNat_inj.mp eq)
  obtain ⟨_, _, _, _, fits, _⟩ := of_decide_eq_true valid
  rw [RV32Permissions.run_append setup]
  exact RV32FillLoop.checked_run loop loadedLoop (after regs pc base capacity count) data
    readable writable count.toNat positive count.toNat_lt (UInt32.ofNat_toNat.symm)
    (show base.toNat + count.toNat ≤ 2^32 by omega) access

end LeanNative.RV32PartialFill
