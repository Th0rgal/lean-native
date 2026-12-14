import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanNative.RV32Memory

open RV32Leaf

private theorem word_widen {a b : Writable} {addr : UInt32}
    (inc : ∀ p, a p = true → b p = true) (h : wordAllowed a addr = true) :
    wordAllowed b addr = true := by
  simp only [wordAllowed, Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨h.1.1.1.1, inc _ h.1.1.1.2⟩, inc _ h.1.1.2⟩, inc _ h.1.2⟩, inc _ h.2⟩

private theorem word_frame {a : Writable} {addr p : UInt32} (data : Bytes) (v : UInt32)
    (h : wordAllowed a addr = true) (off : a p = false) :
    RV32Word.store data addr v p = data p := by
  simp only [wordAllowed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩ := h
  apply RV32Word.store_other <;> intro eq <;> subst p <;> simp_all

private theorem step_properties {fetch : Fetch} {a b : Writable} {s t : Machine}
    (inc : ∀ p, a p = true → b p = true) (ran : step fetch a s = some t) :
    step fetch b s = some t ∧ ∀ p, a p = false → t.data p = s.data p := by
  unfold step at *
  split at ran
  · cases ran; exact ⟨rfl, fun _ _ => rfl⟩
  split at ran
  · rename_i op _
    cases h : a (op.address s.cpu) <;> simp [h, guard, failure] at ran
    subst t
    refine ⟨by simp [inc _ h, guard], ?_⟩
    intro p off
    exact ite_eq_right (fun eq => by simp_all)
  split at ran
  · rename_i op _
    cases h : wordAllowed a (op.address s.cpu) <;> simp [h, guard, failure] at ran
    subst t
    refine ⟨by simp [word_widen inc h, guard], ?_⟩
    intro p off
    unfold stackExec
    split
    · exact word_frame _ _ h off
    · rfl
  split at ran
  · rename_i op _
    cases h : a (op.address s.cpu) <;> simp [h, guard, failure] at ran
    subst t
    exact ⟨by simp [inc _ h, guard], fun _ _ => rfl⟩
  cases hw : wordAt fetch s.cpu.pc with
  | none => simp [hw] at ran
  | some op =>
    cases h : wordAllowed a (op.address s.cpu) <;> simp [hw, h, guard, failure] at ran
    subst t
    refine ⟨by simp [word_widen inc h, guard], ?_⟩
    intro p off
    unfold wordExec
    split
    · exact word_frame _ _ h off
    · rfl

theorem run_frame {fetch : Fetch} {a : Writable} {n : Nat} {s t : Machine}
    (ran : run fetch a n s = some t) (p : UInt32) (off : a p = false) : t.data p = s.data p := by
  induction n generalizing s with
  | zero => cases ran; rfl
  | succ n ih =>
    cases h : step fetch a s <;> simp [run, h] at ran
    exact (ih ran).trans ((step_properties (fun _ x => x) h).2 p off)

theorem run_widen {fetch : Fetch} {a b : Writable} {n : Nat} {s t : Machine}
    (inc : ∀ p, a p = true → b p = true) (ran : run fetch a n s = some t) :
    run fetch b n s = some t := by
  induction n generalizing s with
  | zero => exact ran
  | succ n ih =>
    cases h : step fetch a s <;> simp [run, h] at ran
    simpa [run, (step_properties inc h).1] using ih ran

private theorem compact_step {fetch : Fetch} {s : Machine} {load : Load}
    (decoded : compactAt fetch s.cpu.pc = some load) (a b : Writable) :
    step fetch a s = step fetch b s := by
  by_cases even : s.cpu.pc.toNat % 2 = 0
  · cases h : halfword fetch s.cpu.pc with
    | none => simp [compactAt, even, h, guard] at decoded
    | some half =>
      have bits : half % 4 = 0 := by
        by_cases bad : half % 4 = 0
        · exact bad
        simp [compactAt, even, h, bad, guard, failure] at decoded
      have ns : half % 128 ≠ 35 := by omega
      have nl : half % 128 ≠ 3 := by omega
      simp [step, storeAt, stackAt, loadAt, wordAt, even, h, bits, ns, nl, guard, failure]
  · simp [compactAt, even, guard, failure] at decoded

private theorem readOnly_widen {rom : Fetch} {a b : Writable} {addr value : UInt32}
    (protectedBytes : ∀ p, rom p ≠ none → b p = false)
    (read : readOnlyWord rom a addr = some value) : readOnlyWord rom b addr = some value := by
  cases h : wordAllowed (fun p => !a p) addr <;> simp [readOnlyWord, h, guard, failure] at read
  simp only [wordAllowed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨aligned, _⟩, _⟩, _⟩, _⟩ := h
  have bytes (p : UInt32) (ok : halfword rom p ≠ none) : b p = false ∧ b (p+1) = false := by
    constructor <;> apply protectedBytes <;> intro missing <;> simp [halfword, missing] at ok
  cases lo : halfword rom addr <;> simp [lo] at read
  cases hi : halfword rom (addr + 2) <;> simp [hi] at read
  obtain ⟨p0,p1⟩ := bytes addr (by simp [lo])
  obtain ⟨p2,p3⟩ := bytes (addr + 2) (by simp [hi])
  rw [UInt32.add_assoc] at p3
  change b (addr + 3) = false at p3
  simpa [readOnlyWord, wordAllowed, aligned, p0, p1, p2, p3, guard, lo, hi] using read

theorem mappedRun_frame {fetch rom : Fetch} {a : Writable} {n : Nat} {s t : Machine}
    (ran : mappedRun fetch rom a n s = some t) (p : UInt32) (off : a p = false) :
    t.data p = s.data p := by
  induction n generalizing s with
  | zero => cases ran; rfl
  | succ n ih =>
    cases h : mappedStep fetch rom a s <;> simp [mappedRun, h] at ran
    apply (ih ran).trans
    unfold mappedStep at h
    split at h
    · rename_i next eq
      cases h
      exact (step_properties (fun _ x => x) eq).2 p off
    cases dec : compactAt fetch s.cpu.pc <;> simp [dec] at h
    rename_i load
    cases read : readOnlyWord rom a (load.address s.cpu) <;> simp [read] at h
    cases h; rfl

theorem mappedRun_widen {fetch rom : Fetch} {a b : Writable} {n : Nat} {s t : Machine}
    (inc : ∀ p, a p = true → b p = true) (protectedBytes : ∀ p, rom p ≠ none → b p = false)
    (ran : mappedRun fetch rom a n s = some t) : mappedRun fetch rom b n s = some t := by
  induction n generalizing s with
  | zero => exact ran
  | succ n ih =>
    cases h : mappedStep fetch rom a s <;> simp [mappedRun, h] at ran
    rename_i nextState
    rw [mappedRun]
    suffices mappedStep fetch rom b s = some nextState from by rw [this]; exact ih ran
    cases old : step fetch a s with
    | some next => simpa [mappedStep, old, (step_properties inc old).1] using h
    | none =>
      cases dec : compactAt fetch s.cpu.pc <;> simp [mappedStep, old, dec] at h
      rename_i load
      cases read : readOnlyWord rom a (load.address s.cpu) <;> simp [read] at h
      simp [mappedStep, ← compact_step dec a b, old, dec, readOnly_widen protectedBytes read, h]

def executableView (executable allowed : Writable) (data : Bytes) : Fetch :=
  fun address => if executable address && !allowed address then some (data address) else none

def liveRun (executable : Writable) (rom : Fetch) (allowed : Writable) : Nat → Machine → Option Machine
  | 0, state => some state
  | fuel + 1, state =>
    (mappedStep (executableView executable allowed state.data) rom allowed state).bind
      (liveRun executable rom allowed fuel)

theorem executableView_preserved {fetch rom : Fetch} {allowed : Writable} {fuel : Nat} {start final : Machine}
    (ran : mappedRun fetch rom allowed fuel start = some final) (executable : Writable) :
    executableView executable allowed final.data = executableView executable allowed start.data := by
  funext address
  cases access : allowed address with
  | false => simp [executableView, access, mappedRun_frame ran address access]
  | true => simp [executableView, access]

theorem liveRun_eq (executable : Writable) (rom : Fetch) (allowed : Writable) (fuel : Nat) (start : Machine) :
    liveRun executable rom allowed fuel start =
      mappedRun (executableView executable allowed start.data) rom allowed fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    rw [liveRun, mappedRun]
    cases stepEq : mappedStep (executableView executable allowed start.data) rom allowed start with
    | none => rfl
    | some next =>
      have one : mappedRun (executableView executable allowed start.data) rom allowed 1 start = some next := by
        rw [mappedRun, stepEq]; rfl
      simp only [Option.bind_some, ih, executableView_preserved one executable]

end LeanNative.RV32Memory
