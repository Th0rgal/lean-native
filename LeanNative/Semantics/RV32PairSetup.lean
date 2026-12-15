import LeanNative.Semantics.RV32PairPeel
import LeanNative.Semantics.RV32ForwardSetup

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory RV32RangeGuard

def checkPairSetup (code : Fetch) (pc lower : UInt32) : Bool :=
  decide (fetchInst code (pc + 72) = some (.jr 1) ∧
    fetchInst code (pc + 116) = some (.immediate 15 11 1) ∧
    fetchInst code (pc + 120) = some (.addi 12 1) ∧
    fetchInst code (pc + 122) = some (.compact .add 11 11 13) ∧
    fetchInst code (pc + 124) = some (.immediate 10 10 lower) ∧
    fetchInst code (pc + 128) = some (.jump 14) ∧
    fetchInst code (pc + 182) = some (.jump (-110)) ∧
    fetchInst code (pc + 230) = some (.immediate 10 10 lower) ∧
    fetchInst code (pc + 234) = some (.jr 1))

variable {code : Fetch} {pc upper lower : UInt32} {regs : Reg → UInt32}
  {bits : Fin 32} {readable writable : Writable}

theorem pair_setup (checked : checkPairSetup code pc lower = true) (ptr : upper + lower = regs 10)
    (bits : Fin 32) (readable writable : Writable) (data : Bytes) :
    ∃ state, RV32Permissions.run code readable writable 5 ⟨⟨pc + 116, pairPeel regs upper bits⟩, data⟩ =
      some ⟨⟨pc + 142, state⟩, data⟩ ∧ PairCursor state (regs 10) (regs 11) (regs 12) 1 (regs 13) ∧
      CallerFrame regs state := by
  obtain ⟨_, src, dst, limit, restore, jump, _⟩ := of_decide_eq_true checked
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval, State.read,
    State.write, src, dst, limit, restore, jump, UInt32.add_assoc, ptr, pairPeel, pairStage, after]
  constructor
  · constructor <;> rfl
  intro reg _ _ arg target _ tmp cursor one _
  by_cases out : reg = 10
  · subst reg; rfl
  simp [arg, target, tmp, cursor, one, out]

theorem pair_short (checked : checkPairSetup code pc lower = true) (ptr : upper + lower = regs 10)
    (bits : Fin 32) (readable writable : Writable) (data : Bytes) :
    ∃ state, RV32Permissions.run code readable writable 2 ⟨⟨pc + 230, pairPeel regs upper bits⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, state⟩, data⟩ ∧ CallerFrame regs state := by
  obtain ⟨_, _, _, _, _, _, _, restore, ret⟩ := of_decide_eq_true checked
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, restore, ret, UInt32.add_assoc, ptr, pairPeel, pairStage, after]
  intro reg _ _ _ _ _ tmp cursor one _
  by_cases out : reg = 10
  · subst reg; rfl
  simp [tmp, cursor, one, out]

theorem pair_return (checked : checkPairSetup code pc lower = true) (body : checkPair code (pc + 142) bits = true)
    (ptr : upper + lower = regs 10) (data : Bytes)
    (range : Range (regs 10) (regs 11) (regs 12) 1 (regs 13) bits readable writable)
    (more : 1 < regs 13) :
    ∃ out, RV32Permissions.run code readable writable (5 + (11 * ((regs 13).toNat - 1) + 2))
      ⟨⟨pc + 116, pairPeel regs upper bits⟩, data⟩ = some ⟨⟨regs 1 &&& 0xfffffffe, out⟩,
        forward data (regs 10) (regs 11) (regs 12) 1 ((regs 13).toNat - 1)⟩ ∧ CallerFrame regs out := by
  obtain ⟨state, setup, cursor, frame⟩ := pair_setup checked ptr bits readable writable data
  obtain ⟨out, ran, _, kept⟩ := pair_run body cursor data range more
  obtain ⟨ret, _, _, _, _, _, jump, _⟩ := of_decide_eq_true checked
  have preserved : CallerFrame regs out := fun reg first second arg target len tmp source one last =>
    (kept reg target len tmp source).trans (frame reg first second arg target len tmp source one last)
  have link : out 1 = regs 1 := preserved 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨out, ?_, preserved⟩
  rw [UInt32.toNat_one] at ran
  rw [RV32Permissions.run_append setup, RV32Permissions.run_append ran]
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    UInt32.add_assoc, jump, show (182 : UInt32) + (-110) = 72 by decide, ret, link]

end LeanNative.RV32ForwardBytes
