import LeanNative.Semantics.RV32WriteSetup

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange

def bodySteps (isXor : Bool) : Nat := if isXor then 9 else 7

def steps (isXor : Bool) (count : UInt32) :=
  if count = 0 then 2 else bodySteps isXor * count.toNat + 4

def headPC (pc : UInt32) (isXor : Bool) (count : UInt32) :=
  if count = 0 then pc + exitOffset isXor else pc + 12

def Access (isXor : Bool) (readable writable : Writable) (target source : UInt32) (length : Nat) : Prop :=
  ∀ index < length, readable (addr source index) = true ∧ writable (addr target index) = true ∧
    (isXor = true → readable (addr target index) = true)

def BodyStep (pc : UInt32) (bytes : List UInt8) (isXor : Bool) : Prop :=
  ∀ (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable),
    readable (regs 12 + regs 11) = true → writable (regs 13 + regs 11) = true →
    (isXor = true → readable (regs 13 + regs 11) = true) →
    ∃ after : Reg → UInt32,
      RV32Permissions.run (image pc bytes) readable writable (bodySteps isXor) ⟨⟨pc + 12, regs⟩, data⟩ =
        some ⟨⟨headPC pc isXor (regs 11 - 1), after⟩,
          put data (regs 13 + regs 11) (combine isXor (data (regs 12 + regs 11)) (data (regs 13 + regs 11)))⟩ ∧
      after 11 = regs 11 - 1 ∧ after 12 = regs 12 ∧ after 13 = regs 13 ∧
      after 10 = regs 10 ∧ after 1 = regs 1 ∧ ∀ reg, temporary reg = false → after reg = regs reg

variable {pc : UInt32} {bytes : List UInt8} {isXor : Bool} {readable writable : Writable}

private theorem biased {base pointer : UInt32} (eq : pointer = base - 1) (count : UInt32) :
    pointer + count = addr base (count - 1).toNat := by
  rw [addr, UInt32.ofNat_toNat, eq, UInt32.sub_eq_add_neg, UInt32.sub_eq_add_neg,
    UInt32.add_assoc, UInt32.add_comm (-(1 : UInt32))]

private theorem loop_run (valid : setupCheck pc bytes isXor = true) (body : BodyStep pc bytes isXor)
    {target source : UInt32} (regs : Reg → UInt32) (data : Bytes)
    (src : regs 12 = source - 1) (dst : regs 13 = target - 1)
    (access : Access isXor readable writable target source (regs 11).toNat) :
    ∃ final : State, RV32Permissions.run (image pc bytes) readable writable
        (bodySteps isXor * (regs 11).toNat + 1) ⟨⟨headPC pc isXor (regs 11), regs⟩, data⟩ =
        some ⟨final, stores isXor target source (regs 11).toNat data⟩ ∧
      final.pc = regs 1 &&& 0xfffffffe ∧ final.regs 10 = regs 10 ∧
      ∀ reg, temporary reg = false → final.regs reg = regs reg := by
  generalize size : (regs 11).toNat = length
  induction length generalizing regs data with
  | zero =>
    have zero : regs 11 = 0 := UInt32.toNat_inj.mp size
    refine ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, ?_, rfl, rfl, fun _ _ => rfl⟩
    rw [headPC, ite_eq_left zero, Nat.mul_zero, stores]
    exact finish_run valid regs data
  | succ length ih =>
    have nonzero : regs 11 ≠ 0 := fun eq => Nat.noConfusion (show 0 = length + 1 by rw [← size, eq]; rfl)
    have positive : 1 ≤ regs 11 := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ (regs 11).toNat; omega)
    have prev : (regs 11 - 1).toNat = length := by rw [UInt32.toNat_sub_of_le _ _ positive, size]; rfl
    have permitted := access (regs 11 - 1).toNat (by omega)
    rw [← biased src, ← biased dst] at permitted
    obtain ⟨after, ran, dec, src', dst', returned, link, saved⟩ :=
      body regs data readable writable permitted.1 permitted.2.1 permitted.2.2
    rw [biased src, biased dst, prev, ← dec] at ran
    have smaller : (after 11).toNat = length := by rw [dec, prev]
    obtain ⟨final, rest, ret, value, kept⟩ := ih after (storeByte isXor data target source length)
      (src'.trans src) (dst'.trans dst) (fun index ok => access index (by omega)) smaller
    refine ⟨final, ?_, by rw [ret, link], value.trans returned, fun reg ok => (kept reg ok).trans (saved reg ok)⟩
    rw [headPC, ite_eq_right nonzero, stores, Nat.mul_succ, Nat.add_comm _ (bodySteps isXor),
      Nat.add_assoc, RV32Permissions.run_append ran]
    exact rest

theorem run_isolated (valid : setupCheck pc bytes isXor = true) (body : BodyStep pc bytes isXor)
    (regs : Reg → UInt32) (data : Bytes)
    (access : Access isXor readable writable (regs 10) (regs 12) (regs 11).toNat) :
    ∃ final : State, RV32Permissions.run (image pc bytes) readable writable (steps isXor (regs 11))
        ⟨⟨pc, regs⟩, data⟩ = some ⟨final, stores isXor (regs 10) (regs 12) (regs 11).toNat data⟩ ∧
      final.pc = regs 1 &&& 0xfffffffe ∧ final.regs 10 = regs 10 ∧
      ∀ reg, temporary reg = false → final.regs reg = regs reg := by
  by_cases zero : regs 11 = 0
  · refine ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, ?_, rfl, rfl, fun _ _ => rfl⟩
    rw [steps, ite_eq_left zero, zero_run valid regs data zero, zero]
    rfl
  obtain ⟨final, ran, ret, value, kept⟩ := loop_run valid body (adjusted regs) data
    (source := regs 12) (target := regs 10) rfl rfl access
  refine ⟨final, ?_, ret, value, ?_⟩
  · have more : adjusted regs 11 ≠ 0 := zero
    rw [headPC, ite_eq_right more] at ran
    rw [steps, ite_eq_right zero, show bodySteps isXor * (regs 11).toNat + 4 =
      3 + (bodySteps isXor * (regs 11).toNat + 1) by omega, RV32Permissions.run_append (setup_run valid regs data zero)]
    exact ran
  intro reg ok
  have first : reg ≠ 12 := by intro eq; subst reg; exact (by decide : temporary 12 ≠ false) ok
  have second : reg ≠ 13 := by intro eq; subst reg; exact (by decide : temporary 13 ≠ false) ok
  rw [kept reg ok]
  simp [adjusted, first, second]

end LeanNative.RV32WriteLoop
