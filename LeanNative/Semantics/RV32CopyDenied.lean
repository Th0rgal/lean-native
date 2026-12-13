import LeanNative.Semantics.RV32CopyRange

set_option autoImplicit false

namespace LeanNative.RV32CopyDenied

open RV32Leaf (Fetch)
open RV32Memory (Machine Writable readByte Load Store)
open RV32CopyRange
open RV32Permissions (run)

variable {fetch : Fetch} {start : Machine} {readable writable : Writable} {len : Nat}

abbrev Denied (start : Machine) (readable writable : Writable) (index : Nat) : Prop :=
  readable (addr (start.cpu.read 11) index) = false ∨ writable (addr (start.cpu.read 10) index) = false

private theorem scan (predicate : Nat → Prop) [DecidablePred predicate] (len : Nat) :
    (∀ index < len, ¬predicate index) ∨ ∃ index < len, predicate index ∧ ∀ prior < index, ¬predicate prior := by
  induction len with
  | zero => exact .inl fun _ proof => False.elim (Nat.not_lt_zero _ proof)
  | succ count ih =>
    rcases ih with ok | ⟨index, hi, rest⟩
    · rcases Decidable.em (predicate count) with bad | good
      · exact .inr ⟨count, Nat.lt_succ_self count, bad, ok⟩
      left
      intro index hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact ok index lt
      · exact good
    · exact .inr ⟨index, Nat.lt_succ_of_lt hi, rest⟩

private theorem takeCheck {pc : UInt32} {index count : Nat} (le : index ≤ count)
    (code : check fetch pc 11 10 RV32Scalar.temporary len count = true) :
    check fetch pc 11 10 RV32Scalar.temporary len index = true := by
  induction le with
  | refl => exact code
  | step _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp code).1).1

private theorem strictPrefix {pc : UInt32} {index : Nat} (lt : index < len)
    (code : check fetch pc 11 10 RV32Scalar.temporary len index = true) :
    check fetch pc 11 10 (fun reg => RV32Scalar.temporary reg && decide (reg ≠ 11)) index index = true := by
  suffices ∀ count ≤ index, check fetch pc 11 10 (fun reg => RV32Scalar.temporary reg && decide (reg ≠ 11)) index count = true
    from this index (Nat.le_refl index)
  intro count hn
  induction count with
  | zero => rfl
  | succ count ih =>
    have part := takeCheck hn code
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at part ⊢
    obtain ⟨⟨_, tmp, src, dst⟩, pair⟩ := part
    have ne := src.resolve_right (by omega)
    exact ⟨⟨ih (by omega), ⟨tmp, ne⟩, .inl ne, dst⟩, pair⟩

theorem first_denied (code : checkCopy fetch start.cpu.pc len = true)
    (bounds : Bounds (start.cpu.read 11) (start.cpu.read 10) len)
    (bad : ∃ index < len, Denied start readable writable index) :
    ∃ index < len, Denied start readable writable index ∧ (∀ prior < index, ¬Denied start readable writable prior) ∧
      ∃ mid : Machine, run fetch readable writable (index * 2) start = some mid ∧
        mid.cpu.pc = cursor start.cpu.pc index ∧
        Prefix start.data mid.data (start.cpu.read 11) (start.cpu.read 10) index ∧
        run fetch readable writable 1 mid =
          (if readable (addr (start.cpu.read 11) index) then
            some (readByte mid ⟨11, scratchAt fetch mid.cpu.pc, UInt32.ofNat index⟩) else none) ∧
        run fetch readable writable 2 mid = none := by
  rcases scan (Denied start readable writable) len with ok | ⟨index, lt, denied, earlier⟩
  · obtain ⟨prior, hj, proof⟩ := bad
    exact False.elim (ok prior hj proof)
  clear bad
  have part := takeCheck (Nat.succ_le_of_lt lt) (Bool.and_eq_true_iff.mp code).1
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at part
  obtain ⟨⟨prev, _, _, dst⟩, pair⟩ := part
  obtain ⟨hs, hd, sep⟩ := bounds
  have small : Bounds (start.cpu.read 11) (start.cpu.read 10) index := ⟨by omega, by omega, by omega⟩
  obtain ⟨mid, ran, pos, frame, copied⟩ := run_prefix (readable := readable) (writable := writable)
    (strictPrefix lt prev) small (Nat.le_refl index) (fun prior hj => by simpa [Denied] using earlier prior hj)
  refine ⟨index, lt, denied, earlier, mid, ran, pos, copied, ?_, ?_⟩ <;>
    rw [← pos] at pair dst
  · obtain ⟨_, _, noReg, noStore, noStack, decoded, _⟩ := of_decide_eq_true pair
    have src := frame 11 (.inl (by decide))
    cases access : readable (start.cpu.read 11 + UInt32.ofNat index) <;>
      simp [run, RV32Permissions.step, RV32Leaf.step, noReg, noStore, noStack, decoded,
        Load.address, addr, src, guard, access]
  · exact (RV32Permissions.copy_failure (start := mid) pair
      (by unfold Load.address addr; rw [frame 11 (.inl (by decide))])
      (by rw [RV32ByteCopy.destination_eq _ _ _ (of_decide_eq_true pair).1, ite_eq_right (Ne.symm dst)]
          unfold Store.address addr; rw [frame 10 (.inr (.inl rfl))])).mpr denied

private theorem failed_more {count : Nat} (failed : run fetch readable writable count start = none) (extra : Nat) :
    run fetch readable writable (count + extra) start = none := by
  induction count generalizing start with
  | zero => simp [run] at failed
  | succ count ih =>
    rw [Nat.succ_add, run]
    rw [run] at failed
    cases next : RV32Permissions.step fetch readable writable start <;> simp [next] at failed ⊢
    exact ih failed

theorem copy_failure (code : checkCopy fetch start.cpu.pc len = true)
    (bounds : Bounds (start.cpu.read 11) (start.cpu.read 10) len) :
    run fetch readable writable (len * 2 + 1) start = none ↔ ∃ index < len, Denied start readable writable index := by
  constructor
  · intro failed
    rcases scan (Denied start readable writable) len with ok | ⟨index, hi, bad, _⟩
    · obtain ⟨_, ran, _⟩ := copy_separate (readable := readable) (writable := writable) code bounds
        (fun index hi => by simpa [Denied] using ok index hi)
      rw [ran] at failed
      contradiction
    exact ⟨index, hi, bad⟩
  · intro bad
    obtain ⟨index, lt, _, _, mid, ran, _, _, _, failed⟩ := first_denied code bounds bad
    clear bad
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le (show index * 2 + 2 ≤ len * 2 + 1 by omega)
    rw [eq, Nat.add_assoc, RV32Permissions.run_append ran]
    exact failed_more failed extra

end LeanNative.RV32CopyDenied
