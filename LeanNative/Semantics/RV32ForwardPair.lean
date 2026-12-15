import LeanNative.Semantics.RV32ForwardRun

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory

def checkPair (code : Fetch) (pc : UInt32) (bits : Fin 32) : Bool :=
  decide (pc.toNat % 2 = 0 ∧ pc.toNat + 40 ≤ 2^32 ∧
    fetchInst code pc = some (.srli 14 15 bits) ∧
    fetchInst code (pc + 4) = some (.srli 13 12 bits) ∧
    fetchInst code (pc + 8) = some (.equality true true 14 0 6) ∧
    fetchInst code (pc + 14) = some (.equality true false 13 0 (-26)) ∧
    fetchInst code (pc + 16) = some (.alu .add 13 10 15) ∧
    fetchInst code (pc + 24) = some (.alu .add 14 10 12) ∧
    fetchInst code (pc + 32) = some (.addi 15 1) ∧
    fetchInst code (pc + 34) = some (.addi 12 1) ∧
    fetchInst code (pc + 36) = some (.equality false false 15 11 (-36))) &&
    RV32ReadLoaded.check code (pc + 20) ⟨13, 13, 0⟩ &&
    RV32WriteLoaded.check code (pc + 28) ⟨14, 13, 0⟩

structure PairCursor (regs : Reg → UInt32) (base src dst index len : UInt32) : Prop where
  arena : regs 10 = base
  source : regs 15 = src + index
  target : regs 12 = dst + index
  limit : regs 11 = src + len

def PairFrame (before after : Reg → UInt32) : Prop :=
  ∀ reg, reg ≠ 12 → reg ≠ 13 → reg ≠ 14 → reg ≠ 15 → after reg = before reg

variable {code : Fetch} {pc base src dst index len : UInt32} {regs : Reg → UInt32}
  {bits : Fin 32} {readable writable : Writable}

theorem pair_step (checked : checkPair code pc bits = true)
    (cursor : PairCursor regs base src dst index len) (data : Bytes)
    (range : Range base src dst index len bits readable writable) (more : index < len) :
    ∃ out, RV32Permissions.run code readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if index + 1 = len then pc + 40 else pc, out⟩,
        put data (base + (dst + index)) (data (base + (src + index)))⟩ ∧
      PairCursor out base src dst (index + 1) len ∧ PairFrame regs out := by
  simp only [checkPair, Bool.and_eq_true, RV32ReadLoaded.check, RV32WriteLoaded.check,
    decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_, _, shiftS, shiftD, guardS, guardD, addrS, addrD, incS, incD, back⟩,
    scalar, rest⟩, noScalar, store⟩ := checked
  obtain ⟨hs, hd⟩ := range.bounds more
  obtain ⟨read, writeOK⟩ := range.access index (UInt32.le_refl _) more
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval,
    State.read, State.write, shiftS, shiftD, guardS, guardD, addrS, addrD, incS, incD, back,
    scalar, rest, noScalar, store, cursor.arena, cursor.limit, UInt32.add_assoc,
    cursor.source, cursor.target, shift_zero hs, shift_zero hd, read, writeOK, guard,
    readByte, write, Load.address, Store.address, UInt32.add_right_inj]
  refine ⟨_, ⟨?_, rfl⟩, ?_, ?_⟩
  · by_cases done : index + 1 = len <;> simp [done] <;> decide
  · constructor <;> simp [cursor.arena, cursor.limit]
  intro reg target value address source
  simp [target, value, address, source]

theorem pair_run (checked : checkPair code pc bits = true)
    (cursor : PairCursor regs base src dst index len) (data : Bytes)
    (range : Range base src dst index len bits readable writable) (more : index < len) :
    ∃ out, RV32Permissions.run code readable writable (11 * (len.toNat - index.toNat))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨pc + 40, out⟩, forward data base src dst index (len.toNat - index.toNat)⟩ ∧
      PairCursor out base src dst len len ∧ PairFrame regs out := by
  refine iterate_forward (fun pos state => PairCursor state base src dst pos len ∧ PairFrame regs state)
    ?_ ⟨cursor, fun _ _ _ _ _ => rfl⟩ data range more
  intro pos state memory current below bounds
  obtain ⟨out, ran, next, kept⟩ := pair_step checked current.1 memory bounds below
  exact ⟨out, ran, next, fun reg target value address source =>
    (kept reg target value address source).trans (current.2 reg target value address source)⟩

end LeanNative.RV32ForwardBytes
