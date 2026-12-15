import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32FixedCall

open RV32Leaf RV32Scalar RV32Memory

private def upper (ptr : UInt32) := (ptr + 2048) &&& 0xfffff000

def checkCall (pc : UInt32) (bytes : List UInt8) (target ptr : UInt32) : Bool :=
  let code := image pc bytes
  decide (bytes.length = 12 ∧ pc.toNat + 12 < 2^32 ∧
    (pc + 12) &&& 0xfffffffe = pc + 12 ∧ target.toNat % 2 = 0 ∧
    fetchInst code pc = some (.immediate 10 0 (upper ptr)) ∧
    fetchInst code (pc + 4) = some (.immediate 10 10 (ptr - upper ptr)) ∧
    fetchInst code (pc + 8) = some (.jal 1 (target - (pc + 8))))

def checkGuard (target : UInt32) (bytes : List UInt8) (ptr : UInt32) : Bool :=
  let code := image target bytes
  decide (target.toNat % 2 = 0 ∧ bytes.length = 16 ∧ target.toNat + 16 ≤ 2^32 ∧
    fetchInst code target = some (.immediate 11 0 (upper ptr)) ∧
    fetchInst code (target + 4) = some (.immediate 11 11 (ptr - upper ptr)) ∧
    fetchInst code (target + 8) = some (.equality false false 10 11 6) ∧
    fetchInst code (target + 12) = some (.jr 1) ∧ bytes.drop 14 = [0, 0])

def after (regs : Reg → UInt32) (pc ptr : UInt32) (reg : Reg) : UInt32 :=
  if reg = 1 then pc + 12 else if reg = 10 ∨ reg = 11 then ptr else regs reg

theorem checked_run {pc callBytes target ptr guardBytes}
    (call : checkCall pc callBytes target ptr = true)
    (guard : checkGuard target guardBytes ptr = true)
    {fetch : Fetch} (loadedCall : Loaded fetch pc callBytes)
    (loadedGuard : Loaded fetch target guardBytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable 7 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 12, after regs pc ptr⟩, data⟩ := by
  simp only [checkCall, checkGuard, decide_eq_true_eq] at call guard
  obtain ⟨_, _, link, _, high, low, jump⟩ := call
  obtain ⟨_, _, _, highGuard, lowGuard, branch, ret, _⟩ := guard
  have pointer : upper ptr + (ptr - upper ptr) = ptr := by
    rw [UInt32.add_comm, UInt32.sub_add_cancel]
  let args := fun reg : Reg => if reg = 1 then pc + 12 else if reg = 10 then ptr else regs reg
  have first : RV32Permissions.run fetch readable writable 3 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨target, args⟩, data⟩ := by
    apply (RV32Permissions.run_loaded loadedCall ?_).1
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, high, low, jump,
      execute, State.read, State.write, UInt32.add_assoc, pointer]
    constructor
    · rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
    funext reg
    by_cases arg : reg = 10 <;> by_cases zero : reg = 0 <;> simp [args, arg, zero]
  rw [show 7 = 3 + 4 from rfl, RV32Permissions.run_append first]
  apply (RV32Permissions.run_loaded loadedGuard ?_).1
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, highGuard, lowGuard,
    branch, ret, execute, State.read, State.write, UInt32.add_assoc, pointer, args, link]
  funext reg
  by_cases hit : reg = 11 <;> simp [after, hit]

end LeanNative.RV32FixedCall
