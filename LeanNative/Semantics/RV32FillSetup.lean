import LeanNative.Semantics.RV32Permissions
import LeanNative.Semantics.RV32ScalarLoaded

set_option autoImplicit false

namespace LeanNative.RV32FillSetup

open RV32Leaf RV32Scalar RV32Memory

def checkCall (pc : UInt32) (bytes : List UInt8) (target base size : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 16 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    fetchInst code pc = some (.immediate 10 0 base) ∧
    fetchInst code (pc + 4) = some (.immediate 10 10 0) ∧
    fetchInst code (pc + 8) = some (.li 12 size) ∧
    fetchInst code (pc + 10) = some (.li 11 0) ∧
    fetchInst code (pc + 12) = some (.jal 1 (target - (pc + 12))))

def checkGuard (target : UInt32) (bytes : List UInt8) (base size : UInt32) : Bool :=
  let code := image target bytes
  decide (target.toNat % 2 = 0 ∧ bytes.length = 28 ∧ target.toNat + bytes.length ≤ 2^32 ∧
    size ≠ 0 ∧ base.toNat + size.toNat ≤ 2^32 ∧
    fetchInst code target = some (.immediate 13 0 base) ∧
    fetchInst code (target + 4) = some (.immediate 13 13 0) ∧
    fetchInst code (target + 8) = some (.alu .sub 13 10 13) ∧
    fetchInst code (target + 12) = some (.li 14 size) ∧
    fetchInst code (target + 14) = some (.branch true 14 13 26) ∧
    fetchInst code (target + 18) = some (.compact .sub 14 14 13) ∧
    fetchInst code (target + 20) = some (.branch true 14 12 20) ∧
    fetchInst code (target + 24) = some (.compact .add 13 0 10) ∧
    fetchInst code (target + 26) = some (.equality true true 12 0 12))

def afterCall (regs : Reg → UInt32) (pc base size : UInt32) (reg : Reg) : UInt32 :=
  if reg = 1 then pc + 16 else if reg = 11 then 0 else if reg = 12 then size else
  if reg = 10 then base else regs reg

def after (regs : Reg → UInt32) (pc base size : UInt32) (reg : Reg) : UInt32 :=
  if reg = 13 then base else if reg = 14 then size else afterCall regs pc base size reg

variable {pc target base size : UInt32} {callBytes guardBytes : List UInt8} {fetch : Fetch}

theorem call_run (valid : checkCall pc callBytes target base size = true)
    (loaded : Loaded fetch pc callBytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 5 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨target, afterCall regs pc base size⟩, data⟩ := by
  obtain ⟨_, _, _, upper, move, count, zero, jump⟩ := of_decide_eq_true valid
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, UInt32.add_assoc, fetch_loaded loaded upper, fetch_loaded loaded move,
    fetch_loaded loaded count, fetch_loaded loaded zero, fetch_loaded loaded jump]
  constructor
  · rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  · funext reg
    by_cases null : reg = 0
    · subst reg; rfl
    by_cases dst : reg = 10 <;> simp [afterCall, null, dst]

theorem guard_run (valid : checkGuard target guardBytes base size = true)
    (loaded : Loaded fetch target guardBytes) (regs : Reg → UInt32) (pc : UInt32)
    (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 9 ⟨⟨target, afterCall regs pc base size⟩, data⟩ =
      some ⟨⟨target + 28, after regs pc base size⟩, data⟩ := by
  obtain ⟨_, _, _, nonzero, _, upper, move, diff, capacity, offset, remaining, bound, dst,
    empty⟩ := of_decide_eq_true valid
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, Op.eval, afterCall, UInt32.add_assoc, nonzero, fetch_loaded loaded upper,
    fetch_loaded loaded move, fetch_loaded loaded diff, fetch_loaded loaded capacity,
    fetch_loaded loaded offset, fetch_loaded loaded remaining, fetch_loaded loaded bound,
    fetch_loaded loaded dst, fetch_loaded loaded empty]
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases ptr : reg = 13
  · subst reg; rfl
  by_cases limit : reg = 14 <;> simp [after, afterCall, null, ptr, limit]

theorem checked_run (call : checkCall pc callBytes target base size = true)
    (guard : checkGuard target guardBytes base size = true)
    (loadedCall : Loaded fetch pc callBytes) (loadedGuard : Loaded fetch target guardBytes)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 14 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨target + 28, after regs pc base size⟩, data⟩ := by
  exact (RV32Permissions.run_append (call_run call loadedCall regs data readable writable) 9).trans
    (guard_run guard loadedGuard regs pc data readable writable)

end LeanNative.RV32FillSetup
