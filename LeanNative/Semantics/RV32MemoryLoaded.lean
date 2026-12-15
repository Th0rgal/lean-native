import LeanNative.Semantics.RV32Permissions
import LeanNative.Semantics.RV32ScalarLoaded
import LeanNative.Semantics.RV32PermissionsLocality

set_option autoImplicit false

namespace LeanNative.RV32Permissions

open RV32Leaf RV32Scalar RV32Memory

variable {fetch : Fetch} {pc : UInt32} {bytes : List UInt8} {readable writable : Writable}
  {start final : Machine} {steps : Nat}

theorem step_agrees {src : Fetch} (mapped : Extends src fetch)
    (ran : step src readable writable start = some final) :
    (src start.cpu.pc).isSome ∧ ∀ read write, step fetch read write start = step src read write start := by
  cases low : halfword src start.cpu.pc with
  | none =>
    by_cases even : start.cpu.pc.toNat % 2 = 0 <;>
      simp [step, RV32Leaf.step, fetchInst, storeAt, stackAt, loadAt, wordAt, low, even,
        guard, failure, Alternative.failure, Option.bind] at ran
  | some lo =>
    constructor
    · cases first : src start.cpu.pc with
      | none => simp [halfword, first] at low
      | some byte => rfl
    intro read write
    have same := halfword_ext mapped low
    by_cases full : lo % 4 = 3
    · cases high : halfword src (start.cpu.pc + 2) with
      | some hi =>
        simp only [step, RV32Leaf.step, fetchInst, storeAt, stackAt, loadAt, wordAt, low, same,
          high, halfword_ext mapped high]
      | none =>
        by_cases even : start.cpu.pc.toNat % 2 = 0 <;>
          simp [step, RV32Leaf.step, fetchInst, storeAt, stackAt, loadAt, wordAt, low, high, full,
            even, guard, failure, Alternative.failure, Option.bind_none] at ran
    · have notStore : lo % 128 ≠ 35 := by omega
      have notLoad : lo % 128 ≠ 3 := by omega
      simp [step, RV32Leaf.step, fetchInst, storeAt, stackAt, loadAt, wordAt, low, same, full,
        notStore, notLoad, guard, failure, Alternative.failure]

theorem step_extends {src : Fetch} (mapped : Extends src fetch)
    (ran : step src readable writable start = some final) :
    (src start.cpu.pc).isSome ∧ step fetch readable writable start = some final := by
  obtain ⟨inside, same⟩ := step_agrees mapped ran
  exact ⟨inside, (same _ _).trans ran⟩

theorem run_agrees {src : Fetch} (mapped : Extends src fetch)
    (ran : run src (fun _ => true) (fun _ => true) steps start = some final) :
    run fetch readable writable steps start = run src readable writable steps start := by
  induction steps generalizing start with
  | zero => rfl
  | succ steps ih =>
    rw [run] at ran
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [run, run, (step_agrees mapped first).2]
    cases restricted : step src readable writable start with
    | none => rfl
    | some next =>
      have one : run src readable writable 1 start = some next := by rw [run, restricted]; rfl
      have full := run_widen (moreRead := fun _ => true) (moreWrite := fun _ => true)
        (fun _ _ => rfl) (fun _ _ => rfl) one
      rw [run, first] at full
      have same : middle = next := Option.some.inj full
      subst next
      exact ih rest

theorem step_loaded (mapped : Loaded fetch pc bytes)
    (ran : step (image pc bytes) readable writable start = some final) :
    (image pc bytes start.cpu.pc).isSome ∧ step fetch readable writable start = some final :=
  step_extends (image_ext mapped) ran

def Within (src fetch : Fetch) (readable writable : Writable)
    (steps : Nat) (start : Machine) : Prop :=
  ∀ index < steps, ∃ middle next,
    run fetch readable writable index start = some middle ∧
    (src middle.cpu.pc).isSome ∧
    step src readable writable middle = some next ∧
    step fetch readable writable middle = some next

abbrev Inside (fetch : Fetch) (pc : UInt32) (bytes : List UInt8) := Within (image pc bytes) fetch

theorem run_extends {src : Fetch} (mapped : Extends src fetch)
    (ran : run src readable writable steps start = some final) :
    run fetch readable writable steps start = some final ∧
    Within src fetch readable writable steps start := by
  induction steps generalizing start with
  | zero => exact ⟨ran, fun _ impossible => False.elim (Nat.not_lt_zero _ impossible)⟩
  | succ steps ih =>
    rw [run] at ran
    cases first : step src readable writable start with
    | none => simp [first] at ran
    | some after =>
      rw [first, Option.bind_some] at ran
      obtain ⟨valid, actual⟩ := step_extends mapped first
      obtain ⟨rest, trace⟩ := ih ran
      refine ⟨by rw [run, actual, Option.bind_some]; exact rest, ?_⟩
      intro index earlier
      cases index with
      | zero => exact ⟨start, after, rfl, valid, first, actual⟩
      | succ index =>
        obtain ⟨middle, next, prior, inside⟩ := trace index (by omega)
        exact ⟨middle, next, by rw [run, actual, Option.bind_some]; exact prior, inside⟩

theorem run_loaded (mapped : Loaded fetch pc bytes)
    (ran : run (image pc bytes) readable writable steps start = some final) :
    run fetch readable writable steps start = some final ∧
    Inside fetch pc bytes readable writable steps start := run_extends (image_ext mapped) ran

theorem Within.earliest {src : Fetch} (trace : Within src fetch readable writable steps start)
    {index : Nat} {middle : Machine} (prior : run fetch readable writable index start = some middle)
    (outside : src middle.cpu.pc = none) : steps ≤ index := by
  apply Nat.le_of_not_lt
  intro later
  obtain ⟨state, _, before, inside, _⟩ := trace index later
  rw [prior] at before
  cases before
  simp [outside] at inside

def FirstExit (fetch : Fetch) (pc : UInt32) (bytes : List UInt8) (readable writable : Writable)
    (steps : Nat) (start final : Machine) : Prop :=
  run fetch readable writable steps start = some final ∧ final.cpu.pc = start.cpu.read 1 ∧
  image pc bytes final.cpu.pc = none ∧ Inside fetch pc bytes readable writable steps start

theorem firstExit (mapped : Loaded fetch pc bytes)
    (ran : run (image pc bytes) readable writable steps start = some final)
    (ret : final.cpu.pc = start.cpu.read 1) (outside : image pc bytes (start.cpu.read 1) = none) :
    FirstExit fetch pc bytes readable writable steps start final := by
  obtain ⟨actual, inside⟩ := run_loaded mapped ran
  exact ⟨actual, ret, ret.symm ▸ outside, inside⟩

theorem FirstExit.earliest (exit : FirstExit fetch pc bytes readable writable steps start final)
    {index : Nat} {middle : Machine} (prior : run fetch readable writable index start = some middle)
    (outside : image pc bytes middle.cpu.pc = none) : steps ≤ index := by
  exact Within.earliest exit.2.2.2 prior outside

theorem FirstExit.unique {other : Machine} {count : Nat}
    (left : FirstExit fetch pc bytes readable writable steps start final)
    (right : FirstExit fetch pc bytes readable writable count start other) :
    steps = count ∧ final = other := by
  have same := Nat.le_antisymm (left.earliest right.1 right.2.2.1) (right.earliest left.1 left.2.2.1)
  subst count
  exact ⟨rfl, Option.some.inj (left.1.symm.trans right.1)⟩

end LeanNative.RV32Permissions
