import LeanNative.Semantics.RV32ForwardPair
import LeanNative.Semantics.RV32RangeGuard

set_option autoImplicit false

namespace LeanNative.RV32ForwardBytes

open RV32Leaf RV32Scalar RV32Memory RV32RangeGuard

def checkPairPeel (code : Fetch) (pc upper lower : UInt32) (bits : Fin 32) : Bool :=
  RV32RangeGuard.check code pc (UInt32.ofNat (2^bits.val)) 54 &&
  decide (fetchInst code (pc + 26) = some (.equality true true 13 0 48) ∧
    fetchInst code (pc + 28) = some (.srli 10 11 bits) ∧
    fetchInst code (pc + 32) = some (.equality true true 10 0 46) ∧
    fetchInst code (pc + 78) = some (.immediate 10 0 upper) ∧
    fetchInst code (pc + 82) = some (.immediate 10 10 lower) ∧
    fetchInst code (pc + 86) = some (.equality false false 14 10 150) ∧
    fetchInst code (pc + 90) = some (.srli 14 12 bits) ∧
    fetchInst code (pc + 94) = some (.equality true true 14 0 106) ∧
    fetchInst code (pc + 200) = some (.compact .add 10 10 11) ∧
    fetchInst code (pc + 206) = some (.immediate 14 0 upper) ∧
    fetchInst code (pc + 210) = some (.immediate 14 14 lower) ∧
    fetchInst code (pc + 214) = some (.compact .add 14 14 12) ∧
    fetchInst code (pc + 220) = some (.li 16 1) ∧
    fetchInst code (pc + 222) = some (.immediate 10 0 upper) ∧
    fetchInst code (pc + 226) = some (.equality false false 13 16 (-110))) &&
    RV32ReadLoaded.check code (pc + 202) ⟨10, 10, 0⟩ &&
    RV32WriteLoaded.check code (pc + 216) ⟨14, 10, 0⟩

def pairStage (regs : Reg → UInt32) (bits : Fin 32) (reg : Reg) : UInt32 :=
  if reg = 14 then 0 else if reg = 10 then regs 10 else after regs (UInt32.ofNat (2^bits.val)) reg

def pairPeel (regs : Reg → UInt32) (upper : UInt32) (bits : Fin 32) (reg : Reg) : UInt32 :=
  if reg = 10 then upper else if reg = 16 then 1 else if reg = 14 then regs 10 + regs 12
  else pairStage regs bits reg

variable {code : Fetch} {pc upper lower : UInt32} {regs : Reg → UInt32}
  {bits : Fin 32} {readable writable : Writable}

theorem pair_stage_bounds (checked : checkPairPeel code pc upper lower bits = true)
    (ptr : upper + lower = regs 10) (data : Bytes)
    (range : Range (regs 10) (regs 11) (regs 12) 0 (regs 13) bits (fun _ => true) (fun _ => true))
    (more : 0 < regs 13) :
    RV32Permissions.run code readable writable 16 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 200, pairStage regs bits⟩, data⟩ := by
  simp only [checkPairPeel, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨entry, zero, shiftS, testS, hi, lo, test, shiftD, testD, _⟩, _⟩, _⟩ := checked
  have ran := guard_run entry regs data readable writable
  have bound : 2^bits.val < 2^32 := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (show bits.val ≤ 31 from Nat.le_of_lt_succ bits.isLt)) (by decide)
  have valid : Fits (UInt32.ofNat (2^bits.val)) (regs 11) (regs 12) (regs 13) := by
    simp only [Fits, UInt32.toNat_ofNat', Nat.mod_eq_of_lt bound]
    exact ⟨range.srcEnd, range.dstEnd⟩
  rw [ite_eq_left valid] at ran
  rw [← accepts_iff] at valid
  simp only [RV32RangeGuard.accepts, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨src, dst⟩, len⟩, _⟩ := valid
  simp only [steps, UInt32.not_lt.mpr src, UInt32.not_lt.mpr dst, UInt32.not_lt.mpr len, ite_false] at ran
  rw [show 16 = 8 + 8 by rfl, RV32Permissions.run_append ran]
  obtain ⟨hs, hd⟩ := range.bounds more
  simp only [UInt32.add_zero] at hs hd
  have nonzero : regs 13 ≠ 0 := (UInt32.ne_of_lt more).symm
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read, State.write,
    zero, shiftS, testS, hi, lo, test, shiftD, testD, UInt32.add_assoc, after, ptr, nonzero,
    shift_zero hs, shift_zero hd]
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases tmp : reg = 10
  · subst reg; rfl
  simp [null, tmp, pairStage, after]

theorem pair_stage (checked : checkPairPeel code pc upper lower bits = true)
    (ptr : upper + lower = regs 10) (data : Bytes)
    (range : Range (regs 10) (regs 11) (regs 12) 0 (regs 13) bits readable writable)
    (more : 0 < regs 13) :
    RV32Permissions.run code readable writable 16 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 200, pairStage regs bits⟩, data⟩ :=
  pair_stage_bounds checked ptr data ⟨range.srcEnd, range.dstEnd, fun _ _ _ => ⟨rfl, rfl⟩⟩ more

theorem pair_peel_first (checked : checkPairPeel code pc upper lower bits = true)
    (ptr : upper + lower = regs 10) (data : Bytes)
    (srcEnd : (regs 11).toNat + (regs 13).toNat ≤ 2^bits.val)
    (dstEnd : (regs 12).toNat + (regs 13).toNat ≤ 2^bits.val)
    (read : readable (regs 10 + regs 11) = true) (writeOK : writable (regs 10 + regs 12) = true)
    (more : 0 < regs 13) :
    RV32Permissions.run code readable writable 25 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if regs 13 = 1 then pc + 230 else pc + 116, pairPeel regs upper bits⟩,
        put data (regs 10 + regs 12) (data (regs 10 + regs 11))⟩ := by
  rw [RV32Permissions.run_append (pair_stage_bounds checked ptr data
    ⟨srcEnd, dstEnd, fun _ _ _ => ⟨rfl, rfl⟩⟩ more) 9]
  simp only [checkPairPeel, Bool.and_eq_true, decide_eq_true_eq, RV32ReadLoaded.check,
    RV32WriteLoaded.check] at checked
  obtain ⟨⟨⟨_, _, _, _, _, _, _, _, _, source, hi, lo, target, one, base, test⟩, scalar, load⟩,
    noScalar, store⟩ := checked
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, Op.eval, State.read,
    State.write, source, hi, lo, target, one, base, test, scalar, load, noScalar, store,
    UInt32.add_assoc, ptr, pairStage, after, read, writeOK, guard, readByte, write, Load.address,
    Store.address]
  constructor
  · by_cases done : regs 13 = 1 <;> simp [done] <;> decide
  funext reg
  by_cases null : reg = 0
  · subst reg; rfl
  by_cases tmp : reg = 10
  · subst reg; rfl
  by_cases counter : reg = 16
  · subst reg; rfl
  by_cases targetReg : reg = 14
  · subst reg; rfl
  simp [null, tmp, counter, targetReg, pairPeel, pairStage, after]

theorem pair_peel (checked : checkPairPeel code pc upper lower bits = true)
    (ptr : upper + lower = regs 10) (data : Bytes)
    (range : Range (regs 10) (regs 11) (regs 12) 0 (regs 13) bits readable writable)
    (more : 0 < regs 13) :
    RV32Permissions.run code readable writable 25 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if regs 13 = 1 then pc + 230 else pc + 116, pairPeel regs upper bits⟩,
        put data (regs 10 + regs 12) (data (regs 10 + regs 11))⟩ := by
  obtain ⟨read, writeOK⟩ := range.access 0 (UInt32.le_refl _) more
  simp only [UInt32.add_zero] at read writeOK
  exact pair_peel_first checked ptr data range.srcEnd range.dstEnd read writeOK more

end LeanNative.RV32ForwardBytes
