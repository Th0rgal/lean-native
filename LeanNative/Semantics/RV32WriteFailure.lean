import LeanNative.Semantics.RV32WriteBody
import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange

def mode (bytes : List UInt8) : Bool := bytes.length == 52

def checkImage (pc : UInt32) (bytes : List UInt8) : Bool :=
  setupCheck pc bytes (mode bytes) && widthCheck false bytes && bodyCheck pc bytes (mode bytes)

variable {pc : UInt32} {bytes : List UInt8} {isXor : Bool} {readable writable : Writable}

private theorem blocked_body (checked : bodyCheck pc bytes isXor = true)
    (regs : Reg → UInt32) (data : Bytes)
    (blocked : ¬ (readable (regs 12 + regs 11) = true ∧ writable (regs 13 + regs 11) = true ∧
      (isXor = true → readable (regs 13 + regs 11) = true))) :
    RV32Permissions.run (image pc bytes) readable writable (bodySteps isXor)
      ⟨⟨pc + 12, regs⟩, data⟩ = none := by
  cases isXor <;> simp [bodyCheck, RV32ReadLoaded.check, RV32WriteLoaded.check] at checked
  all_goals
    obtain ⟨initial, middle, move, back⟩ := checked
    cases src : readable (regs 12 + regs 11)
    case' false =>
      first | apply RV32Permissions.failed_more (count := 2) _ 5 | apply RV32Permissions.failed_more (count := 2) _ 7
    case' true =>
      simp [src] at blocked
      first
      | have denied : writable (regs 13 + regs 11) = false := blocked
        apply RV32Permissions.failed_more (count := 5) _ 2
      | cases target : readable (regs 13 + regs 11)
        case' false => apply RV32Permissions.failed_more (count := 4) _ 5
        case' true =>
          have denied : writable (regs 13 + regs 11) = false := by simpa [target] using blocked
          apply RV32Permissions.failed_more (count := 7) _ 2
  all_goals
    simp [*, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      execute, State.read, State.write, readByte, Load.address, Store.address, Op.eval,
      guard, UInt32.add_assoc, failure, Alternative.failure]

private theorem blocked_loop (checked : bodyCheck pc bytes isXor = true)
    {target source : UInt32} (regs : Reg → UInt32) (data : Bytes)
    (src : regs 12 = source - 1) (dst : regs 13 = target - 1)
    (blocked : ¬ Access isXor readable writable target source (regs 11).toNat) :
    RV32Permissions.run (image pc bytes) readable writable (bodySteps isXor * (regs 11).toNat + 1)
      ⟨⟨headPC pc isXor (regs 11), regs⟩, data⟩ = none := by
  generalize size : (regs 11).toNat = length
  induction length generalizing regs data with
  | zero => exact False.elim (blocked (fun _ inside => by omega))
  | succ length ih =>
    have nonzero : regs 11 ≠ 0 := fun eq => Nat.noConfusion (show 0 = length + 1 by rw [← size, eq]; rfl)
    have positive : 1 ≤ regs 11 := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ (regs 11).toNat; omega)
    have prev : (regs 11 - 1).toNat = length := by rw [UInt32.toNat_sub_of_le _ _ positive, size]; rfl
    rw [headPC, ite_eq_right nonzero, Nat.mul_succ, Nat.add_comm _ (bodySteps isXor), Nat.add_assoc]
    by_cases ok : readable (regs 12 + regs 11) = true ∧ writable (regs 13 + regs 11) = true ∧
        (isXor = true → readable (regs 13 + regs 11) = true)
    · obtain ⟨after, ran, dec, src', dst', _⟩ := iteration checked regs data readable writable ok.1 ok.2.1 ok.2.2
      rw [← dec] at ran
      rw [RV32Permissions.run_append ran]
      apply ih after _ (src'.trans src) (dst'.trans dst) _ (by rw [dec, prev])
      intro tail
      apply blocked
      intro index inside
      by_cases last : index = length
      · rw [biased src, biased dst, prev] at ok
        exact last.symm ▸ ok
      · exact tail index (by rw [dec, prev]; omega)
    · exact RV32Permissions.failed_more (blocked_body checked regs data ok) _

theorem write_failure {fetch : Fetch} (mapped : Loaded fetch pc bytes)
    (valid : checkImage pc bytes = true) (regs : Reg → UInt32) (data : Bytes) :
    RV32Permissions.run fetch readable writable (steps (mode bytes) (regs 11)) ⟨⟨pc, regs⟩, data⟩ = none ↔
      ¬ Access (mode bytes) readable writable (regs 10) (regs 12) (regs 11).toNat := by
  simp only [checkImage, Bool.and_eq_true] at valid
  obtain ⟨⟨setup, _⟩, checked⟩ := valid
  constructor
  · intro failed access
    obtain ⟨_, ran, _⟩ := run_isolated setup (iteration checked) regs data access
    rw [(RV32Permissions.run_loaded mapped ran).1] at failed
    contradiction
  intro blocked
  have more : regs 11 ≠ 0 := by
    intro zero
    rw [zero] at blocked
    exact blocked (fun _ inside => False.elim (Nat.not_lt_zero _ inside))
  obtain ⟨_, full, _⟩ := run_isolated setup (iteration checked) regs data
    (readable := fun _ => true) (writable := fun _ => true) (fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩)
  rw [RV32Permissions.run_agrees (image_ext mapped) full, steps, ite_eq_right more,
    show bodySteps (mode bytes) * (regs 11).toNat + 4 = 3 + (bodySteps (mode bytes) * (regs 11).toNat + 1) by omega,
    RV32Permissions.run_append (setup_run setup regs data more)]
  have denied := blocked_loop checked (adjusted regs) data (target := regs 10) (source := regs 12) rfl rfl blocked
  rw [headPC, ite_eq_right (show adjusted regs 11 ≠ 0 from more)] at denied
  exact denied

def completed (isXor : Bool) (target source : UInt32) (length : Nat) (data : Bytes) : Nat → Bytes
  | 0 => data
  | done + 1 => storeByte isXor (completed isXor target source length data done) target source (length - (done + 1))

theorem partial_run {fetch : Fetch} (mapped : Loaded fetch pc bytes)
    (valid : checkImage pc bytes = true) (regs : Reg → UInt32) (data : Bytes)
    (more : regs 11 ≠ 0) (done : Nat) (bound : done ≤ (regs 11).toNat)
    (allowed : ∀ index < (regs 11).toNat, (regs 11).toNat - done ≤ index →
      readable (addr (regs 12) index) = true ∧ writable (addr (regs 10) index) = true ∧
      (mode bytes = true → readable (addr (regs 10) index) = true)) :
    ∃ after : Reg → UInt32,
      RV32Permissions.run fetch readable writable (3 + bodySteps (mode bytes) * done) ⟨⟨pc, regs⟩, data⟩ =
        some ⟨⟨headPC pc (mode bytes) (after 11), after⟩,
          completed (mode bytes) (regs 10) (regs 12) (regs 11).toNat data done⟩ ∧
      (after 11).toNat = (regs 11).toNat - done ∧ after 12 = regs 12 - 1 ∧ after 13 = regs 10 - 1 := by
  simp only [checkImage, Bool.and_eq_true] at valid
  obtain ⟨⟨setup, _⟩, checked⟩ := valid
  induction done with
  | zero =>
    refine ⟨adjusted regs, ?_, rfl, rfl, rfl⟩
    rw [headPC, ite_eq_right (show adjusted regs 11 ≠ 0 from more), completed]
    exact (RV32Permissions.run_loaded mapped (setup_run setup regs data more)).1
  | succ done ih =>
    obtain ⟨current, prior, size, src, dst⟩ := ih (by omega) (fun index ok low => allowed index ok (by omega))
    have positive : 1 ≤ current 11 := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ (current 11).toNat; omega)
    have nonzero : current 11 ≠ 0 := by intro eq; rw [eq] at size; simp at size; omega
    have prev : (current 11 - 1).toNat = (regs 11).toNat - (done + 1) := by
      rw [UInt32.toNat_sub_of_le _ _ positive, size]; simp [Nat.sub_sub]
    have permitted := allowed (current 11 - 1).toNat (by omega) (by omega)
    rw [← biased src, ← biased dst] at permitted
    obtain ⟨after, ran, dec, src', dst', _⟩ := iteration checked current
      (completed (mode bytes) (regs 10) (regs 12) (regs 11).toNat data done) readable writable
      permitted.1 permitted.2.1 permitted.2.2
    refine ⟨after, ?_, by rw [dec, prev], src'.trans src, dst'.trans dst⟩
    rw [headPC, ite_eq_right nonzero] at prior
    rw [Nat.mul_succ, ← Nat.add_assoc, RV32Permissions.run_append prior, completed, dec]
    rw [biased src, biased dst, prev] at ran
    exact (RV32Permissions.run_loaded mapped ran).1

end LeanNative.RV32WriteLoop
