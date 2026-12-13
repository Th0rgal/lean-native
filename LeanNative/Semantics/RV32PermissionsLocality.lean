import LeanNative.Semantics.RV32MemoryLocality
import LeanNative.Semantics.RV32CopyRange

set_option autoImplicit false

namespace LeanNative.RV32Permissions

open RV32Leaf RV32Memory RV32CopyRange

variable {fetch : Fetch} {readable writable moreRead moreWrite : Writable}
  {start final : Machine} {fuel : Nat}

private theorem step_policy (ran : step fetch readable writable start = some final) :
    (∀ read write, step fetch read write start = RV32Memory.step fetch write start) ∨
    ((∀ read write, step fetch read write start = RV32Memory.step fetch read start) ∧
      final.data = start.data) := by
  unfold step RV32Memory.step at *
  cases reg : RV32Leaf.step fetch start.cpu
  case some => exact .inl (fun _ _ => rfl)
  cases byte : storeAt fetch start.cpu.pc
  case some => exact .inl (fun _ _ => rfl)
  simp only [reg, byte] at ran
  cases stack : stackAt fetch start.cpu.pc
  case some op =>
    cases saving : op.saving with
    | true => left; intro read write; simp [saving]
    | false =>
      right
      refine ⟨by intro read write; simp [saving], ?_⟩
      simp only [stack] at ran
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      simp [stackExec, saving]
  simp only [stack] at ran
  cases load : loadAt fetch start.cpu.pc
  case some =>
    right
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [load] at ran
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    rfl
  simp only [load] at ran
  cases decoded : wordAt fetch start.cpu.pc with
  | none => simp [decoded] at ran
  | some op =>
    cases saving : op.saving with
    | true => left; intro read write; simp [saving]
    | false =>
      right
      refine ⟨by intro read write; simp [saving], ?_⟩
      simp [decoded] at ran
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      simp [wordExec, saving]

private theorem one (allowed : Writable) :
    RV32Memory.run fetch allowed 1 start = RV32Memory.step fetch allowed start := by
  rw [RV32Memory.run]
  cases RV32Memory.step fetch allowed start <;> rfl

theorem run_frame (ran : run fetch readable writable fuel start = some final)
    (address : UInt32) (off : writable address = false) : final.data address = start.data address := by
  induction fuel generalizing start with
  | zero => cases ran; rfl
  | succ fuel ih =>
    cases first : step fetch readable writable start <;> simp [run, first] at ran
    apply (ih ran).trans
    rcases step_policy first with store | ⟨_, same⟩
    · rw [store, ← one] at first
      exact RV32Memory.run_frame first address off
    · rw [same]

theorem run_widen (reads : ∀ address, readable address = true → moreRead address = true)
    (writes : ∀ address, writable address = true → moreWrite address = true)
    (ran : run fetch readable writable fuel start = some final) :
    run fetch moreRead moreWrite fuel start = some final := by
  induction fuel generalizing start with
  | zero => exact ran
  | succ fuel ih =>
    cases first : step fetch readable writable start with
    | none => simp [run, first] at ran
    | some mid =>
      simp [run, first] at ran
      have wider : step fetch moreRead moreWrite start = some mid := by
        rcases step_policy first with store | ⟨load, _⟩
        · rw [store, ← one] at first ⊢
          exact RV32Memory.run_widen writes first
        · rw [load, ← one] at first ⊢
          exact RV32Memory.run_widen reads first
      simpa [run, wider] using ih ran

theorem code_preserved (backed : CodeBacked fetch writable start.data)
    (ran : run fetch readable writable fuel start = some final) :
    CodeBacked fetch writable final.data := by
  intro address byte mapped
  obtain ⟨off, value⟩ := backed address byte mapped
  exact ⟨off, (run_frame ran address off).trans value⟩

end LeanNative.RV32Permissions
