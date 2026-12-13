import LeanNative.Semantics.RV32RangeGuard
import LeanNative.Semantics.RV32ArenaSource

set_option autoImplicit false

namespace LeanNative.RV32RangeGuard

open RV32Leaf RV32Scalar RV32Memory RV32Buffers

def checkExits (pc : UInt32) (bytes : List UInt8) (base upper lower capacity flag : UInt32)
    (marker : UInt8) : Bool :=
  let code := image pc bytes
  check code pc capacity 54 &&
    decide (78 ≤ bytes.length ∧ pc.toNat + bytes.length ≤ 2^32 ∧ upper + lower = base ∧
      base.toNat + capacity.toNat ≤ 2^32 ∧ flag.toNat < capacity.toNat ∧
      fetchInst code (pc + 26) = some (.equality true true 13 0 48) ∧
      fetchInst code (pc + 54) = some (.immediate 10 0 upper) ∧
      fetchInst code (pc + 58) = some (.immediate 10 10 lower) ∧
      fetchInst code (pc + 62) = some (.equality false false 14 10 174) ∧
      fetchInst code (pc + 66) = some (.li 11 marker.toUInt32) ∧
      fetchInst code (pc + 72) = some (.jr 1) ∧
      fetchInst code (pc + 74) = some (.compact .add 10 0 14) ∧
      fetchInst code (pc + 76) = some (.jr 1)) &&
    RV32WriteLoaded.check code (pc + 68) ⟨10, 11, flag⟩

variable {pc base upper lower capacity flag : UInt32} {marker : UInt8} {bytes : List UInt8}
  {regs : Reg → UInt32} {fetch : Fetch} {data : Bytes} {readable writable : Writable}

def returned (regs : Reg → UInt32) (capacity : UInt32) (replacement : Option UInt8) (reg : Reg) : UInt32 :=
  if reg = 10 then regs 10 else if reg = 11 then (replacement.map UInt8.toUInt32).getD (regs 11)
  else after regs capacity reg

theorem reject_run (checked : checkExits pc bytes base upper lower capacity flag marker = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 = base)
    (invalid : ¬Fits capacity (regs 11) (regs 12) (regs 13)) (access : writable (base + flag) = true)
    (readable : Writable) (data : Bytes) :
    RV32Permissions.run fetch readable writable (steps capacity (regs 11) (regs 12) (regs 13) + 6)
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨regs 1 &&& 0xfffffffe, returned regs capacity (some marker)⟩,
        put data (base + flag) marker⟩ := by
  simp only [checkExits, Bool.and_eq_true, decide_eq_true_eq, RV32WriteLoaded.check] at checked
  obtain ⟨⟨entry, _, _, sum, _, _, _, hi, lo, test, li, ret, _, _⟩, absent, store⟩ := checked
  have ran := guard_run entry regs data readable writable
  rw [ite_eq_right invalid] at ran
  refine (RV32Permissions.run_loaded loaded ?_).1
  rw [RV32Permissions.run_append ran]
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, UInt32.add_assoc, hi, lo, test, li, absent, store, ret, sum, after, ptr,
    write, Store.address, guard, access]
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases out : reg = 10
  · subst reg; simp [returned, ptr]
  by_cases arg : reg = 11
  · subst reg; simp [returned]
  simp [returned, after, null, out, arg, ptr]

theorem reject_denied (checked : checkExits pc bytes base upper lower capacity flag marker = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 = base)
    (invalid : ¬Fits capacity (regs 11) (regs 12) (regs 13)) (access : writable (base + flag) = false)
    (readable : Writable) (data : Bytes) :
    RV32Permissions.run fetch readable writable (steps capacity (regs 11) (regs 12) (regs 13) + 5)
      ⟨⟨pc, regs⟩, data⟩ = none := by
  simp only [checkExits, Bool.and_eq_true, decide_eq_true_eq, RV32WriteLoaded.check] at checked
  obtain ⟨⟨entry, _, _, sum, _, _, _, hi, lo, test, li, _, _, _⟩, absent, store⟩ := checked
  have ran := guard_run entry regs data readable writable
  rw [ite_eq_right invalid] at ran
  rw [RV32Permissions.run_append (RV32Permissions.run_loaded loaded ran).1]
  have setup : RV32Permissions.run (image pc bytes) readable writable 4
      ⟨⟨pc + 54, after regs capacity⟩, data⟩ =
      some ⟨⟨pc + 68, returned regs capacity (some marker)⟩, data⟩ := by
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
      State.write, UInt32.add_assoc, hi, lo, test, li, sum, after, ptr]
    funext reg
    by_cases null : reg = 0
    · subst reg; rfl
    by_cases out : reg = 10
    · subst reg; simp [returned, ptr]
    by_cases arg : reg = 11
    · subst reg; simp [returned]
    simp [returned, after, null, out, arg, ptr]
  rw [show 5 = 4 + 1 from rfl, RV32Permissions.run_append (RV32Permissions.run_loaded loaded setup).1]
  obtain ⟨same, sameStore, _⟩ := RV32CopyRange.decoders_loaded loaded (.inr ⟨_, store⟩)
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, returned, State.read,
    Store.address, ptr, access, same, sameStore, absent, store, guard]

theorem reject_wrong_base (checked : checkExits pc bytes base upper lower capacity flag marker = true)
    (loaded : Loaded fetch pc bytes) (ptr : regs 10 ≠ base)
    (invalid : ¬Fits capacity (regs 11) (regs 12) (regs 13)) (readable writable : Writable) (data : Bytes) :
    RV32Permissions.run fetch readable writable (steps capacity (regs 11) (regs 12) (regs 13) + 3)
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨pc + 236, fun reg => if reg = 10 then base else after regs capacity reg⟩, data⟩ := by
  simp only [checkExits, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨entry, _, _, sum, _, _, _, hi, lo, test, _⟩, _⟩ := checked
  have ran := guard_run entry regs data readable writable
  rw [ite_eq_right invalid] at ran
  refine (RV32Permissions.run_loaded loaded ?_).1
  rw [RV32Permissions.run_append ran]
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, UInt32.add_assoc, hi, lo, test, sum, after, ptr]
  funext reg
  by_cases hit : reg = 10 <;> simp [hit]

theorem empty_run (checked : checkExits pc bytes base upper lower capacity flag marker = true)
    (loaded : Loaded fetch pc bytes) (valid : Fits capacity (regs 11) (regs 12) (regs 13))
    (empty : regs 13 = 0) (readable writable : Writable) (data : Bytes) :
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, returned regs capacity none⟩, data⟩ := by
  simp only [checkExits, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨entry, _, _, _, _, _, test, _, _, _, _, _, move, ret⟩, _⟩ := checked
  have ran := guard_run entry regs data readable writable
  rw [ite_eq_left valid] at ran
  rw [← accepts_iff] at valid
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨src, dst⟩, len⟩, _⟩ := valid
  simp only [steps, UInt32.not_lt.mpr src, UInt32.not_lt.mpr dst, UInt32.not_lt.mpr len, ite_false] at ran
  refine (RV32Permissions.run_loaded loaded ?_).1
  rw [show 11 = 8 + 3 by rfl, RV32Permissions.run_append ran]
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval, State.read,
    State.write, UInt32.add_assoc, test, move, ret, after, empty]
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases out : reg = 10
  · subst reg; rfl
  by_cases arg : reg = 11
  · subst reg; rfl
  simp [returned, after, null, out, arg, empty]

end LeanNative.RV32RangeGuard
