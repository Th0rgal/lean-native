import LeanNative.Semantics.RV32PairIteration
import LeanNative.Semantics.RV32ReadLoaded
import LeanNative.Semantics.RV32WriteLoaded

set_option autoImplicit false

namespace LeanNative.RV32PairIteration

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32PairIndex RV32PairWindow

def bodyCheck (code : Fetch) (pc base : UInt32) (isXor steady : Bool) : Bool :=
  let start := pc + offset isXor steady + 68
  let tmp : Reg := if isXor then 5 else 6
  let ptr := destination isXor steady
  let flag : Reg := if steady then 6 else 7
  let here := if steady then start else start + 8
  let tailPC := if isXor then here + 20 else here + 12
  (steady || decide (fetchInst code start = some (.immediate tmp 0 base) ∧
    fetchInst code (start + 4) = some (.immediate 10 tmp 0))) &&
  (if isXor then
    decide (fetchInst code here = some (.alu .add ptr 10 ptr) ∧
      fetchInst code (here + 8) = some (.alu .add 17 10 17) ∧
      fetchInst code (here + 16) = some (.alu .xor 17 flag 17)) &&
    RV32ReadLoaded.check code (here + 4) ⟨ptr, flag, 0⟩ &&
    RV32ReadLoaded.check code (here + 12) ⟨17, 17, 0⟩
  else
    decide (fetchInst code here = some (.alu .add 17 10 17) ∧
      fetchInst code (here + 8) = some (.alu .add ptr 10 ptr)) &&
    RV32ReadLoaded.check code (here + 4) ⟨17, 17, 0⟩) &&
  decide (fetchInst code tailPC = some (.alu .or flag 15 16)) &&
  RV32WriteLoaded.check code (tailPC + 4) ⟨ptr, 17, 0⟩ &&
  (if steady then decide (fetchInst code (tailPC + 8) = some
      (.equality false false flag 0 (if isXor then 0xffffffa0 else 0xffffffa8)))
   else decide (fetchInst code (tailPC + 8) = some (.equality false true flag 0 (if isXor then 108 else 100)) ∧
      fetchInst code (tailPC + 12) = some (.immediate 10 tmp 0)))

def bodyCost (isXor steady : Bool) (remaining : Nat) : Nat :=
  (if isXor then 8 else 6) + (if steady then 0 else if remaining = 0 then 2 else 3)

def Preserved (before out : Reg → UInt32) : Prop :=
  ∀ reg, reg ≠ 5 → reg ≠ 6 → reg ≠ 7 → reg ≠ 10 → reg ≠ 17 → out reg = before reg

variable {code : Fetch} {pc base : UInt32} {isXor steady : Bool} {regs : Reg → UInt32}
  {readable writable : Writable} {remaining : Nat}

def Body (isXor steady : Bool) (code : Fetch) (pc base : UInt32) : Prop :=
  ∀ {regs : Reg → UInt32} {readable writable : Writable} {remaining : Nat},
    bodyCheck code pc base isXor steady = true →
    value (regs 15) (regs 16) = remaining → (steady = true → regs 10 = base) →
    ∀ data : Bytes, readable (base + regs 17) = true →
    writable (base + regs (destination isXor steady)) = true →
    (isXor = true → readable (base + regs (destination isXor steady)) = true) →
    ∃ out, RV32Permissions.run code readable writable (bodyCost isXor steady remaining)
      ⟨⟨pc + offset isXor steady + 68, regs⟩, data⟩ =
      some ⟨⟨head pc isXor true remaining, out⟩,
        put data (base + regs (destination isXor steady))
          (RV32WriteLoop.combine isXor (data (base + regs 17)) (data (base + regs (destination isXor steady))))⟩ ∧
      out 10 = base ∧ Preserved regs out

local macro "proveBody" : tactic => `(tactic| (
  intro regs readable writable remaining checked counter ptr data load store extra
  have zero : regs 15 ||| regs 16 = 0 ↔ remaining = 0 := (zero_test ..).trans (by rw [counter])
  simp [bodyCheck, destination, offset, UInt32.add_assoc, RV32ReadLoaded.check, RV32WriteLoaded.check] at checked
  simp [destination] at ptr extra store
  by_cases done : remaining = 0
  all_goals
    simp [*, bodyCost, offset, destination, RV32Permissions.run, RV32Permissions.step,
      RV32Leaf.step, execute, State.read, State.write, readByte, write, Load.address, Store.address,
      Op.eval, guard, UInt32.add_assoc, head, RV32PairPrologue.exitOffset, RV32WriteLoop.combine]
    try simp [UInt8.xor_comm, ptr]
    intro reg five six seven ten seventeen
    simp [five, six, seven, ten, seventeen]))

private theorem copyFirst : Body false false code pc base := by proveBody
private theorem copyNext : Body false true code pc base := by proveBody
private theorem xorFirst : Body true false code pc base := by proveBody
private theorem xorNext : Body true true code pc base := by proveBody

theorem body_run (isXor steady : Bool) : Body isXor steady code pc base := by
  cases isXor <;> cases steady
  · exact copyFirst
  · exact copyNext
  · exact xorFirst
  · exact xorNext

end LeanNative.RV32PairIteration
