import LeanNative.Proofs.Countdown.Dispatch

/-!
# Checked countdown dispatch (`LeanNative.Proofs.Countdown.Checked`)

Dispatch results for every candidate that `check slow true step` accepts, with **no**
name-collision or entry-shape assumptions. `Countdown.check_true_facts` supplies them: acceptance
implies that neither parameter name starts with `cd.` and that the slow function starts with a
block labelled `entry`.

* `checked_odd`: the pointer argument bound to the tagged scalar `2 * n + 1` (`n < 2^63`) and the
  seed bound to any `i64` returns `Fold.countdown step n s` with unchanged memory, given fuel
  `2 * n + 4 + k`.
* `checked_even`: for a pointer with bit zero clear, one block step of the entry guard is exactly
  one block step into the original slow `entry` block, from a state with the same memory and
  globals, `prevBlock = cd.entry`, and unchanged lookups of both arguments. `checked_even_tagged`
  is the same for any even word `2 * n`. Nothing is claimed about the slow continuation.
* `checked_dispatch` packages both shapes for the same pair of parameters.

The only remaining hypotheses are the argument lookups in the starting state (and the low bit of
the pointer). The call handler, step, `slow`, starting `prevBlock`, globals, and memory are
arbitrary.
-/

namespace LeanNative.Countdown.Checked

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Entry (entryBlock)
open LeanNative.Countdown.Loop (RunCall)
open LeanNative.Countdown.Dispatch (dispatchFn)

/-- A name that does not start with `cd.` differs from every name that does. -/
theorem ne_of_not_cd {s t : String} (hs : s.startsWith "cd." = false)
    (ht : t.startsWith "cd." = true) : s ≠ t := by
  rintro rfl
  rw [hs] at ht
  exact Bool.false_ne_true ht

/-- The guard registers all lie in the reserved `cd.` namespace. -/
theorem not_cd_guard {s : String} (hs : s.startsWith "cd." = false) :
    s ≠ "cd.bits" ∧ s ≠ "cd.tag" ∧ s ≠ "cd.isOdd" ∧ s ≠ "cd.n0" :=
  ⟨ne_of_not_cd hs (by simp), ne_of_not_cd hs (by simp), ne_of_not_cd hs (by simp),
    ne_of_not_cd hs (by simp)⟩

/-- **Checked odd dispatch.** No collision or entry assumptions. -/
theorem checked_odd {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p sd, slow.params = [p, sd] ∧ candidate = dispatchFn slow p.name sd.name step ∧
      candidate.blocks.head? = some (entryBlock p.name) ∧
      ∀ (rc : RunCall) (n k : Nat) (s : BitVec 64) (st : ExecState), n < 2 ^ 63 →
        lookupReg st p.name = some (.ptr (BitVec.ofNat 64 (2 * n + 1))) →
        lookupReg st sd.name = some (.bits .i64 s) →
        execBlockBy rc candidate (2 * n + 4 + k) st (entryBlock p.name) =
          .returned (some (.bits .i64 (Fold.countdown step n s))) st.mem := by
  obtain ⟨p, sd, hp, hc, _, hsn, _⟩ := check_true_facts h
  obtain ⟨h1, h2, h3, h4⟩ := not_cd_guard hsn
  refine ⟨p, sd, hp, hc, ?_, ?_⟩
  · rw [hc]; exact Dispatch.dispatchFn_head slow p.name sd.name step
  · intro rc n k s st hn hptr hseed
    rw [hc]
    exact Dispatch.odd_dispatch rc slow p.name sd.name step n k hn s st hptr hseed h1 h2 h3 h4

/-- **Checked even dispatch.** No collision or entry assumptions; the slow entry block `b` is
obtained from acceptance. -/
theorem checked_even {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p sd b rest, slow.params = [p, sd] ∧ candidate = dispatchFn slow p.name sd.name step ∧
      slow.blocks = b :: rest ∧ b.label = "entry" ∧
      ∀ (rc : RunCall) (m : Nat) (st : ExecState) (pv : BitVec 64),
        lookupReg st p.name = some (.ptr pv) → pv.getLsbD 0 = false →
        ∃ st', execBlockBy rc candidate (m + 1) st (entryBlock p.name) =
            execBlockBy rc candidate m st' b ∧
          st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = some "cd.entry" ∧
          lookupReg st' p.name = lookupReg st p.name ∧
          lookupReg st' sd.name = lookupReg st sd.name := by
  obtain ⟨p, sd, hp, hc, hpn, hsn, b, rest, hslow, hb⟩ := check_true_facts h
  obtain ⟨hp1, hp2, hp3, _⟩ := not_cd_guard hpn
  obtain ⟨hs1, hs2, hs3, _⟩ := not_cd_guard hsn
  refine ⟨p, sd, b, rest, hp, hc, hslow, hb, ?_⟩
  intro rc m st pv hptr heven
  rw [hc]
  exact Dispatch.even_dispatch rc slow p.name sd.name step b rest hslow hb m st pv hptr heven
    hp1 hp2 hp3 hs1 hs2 hs3

/-- **Checked even dispatch** for any even word `2 * n`. -/
theorem checked_even_tagged {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p sd b rest, slow.params = [p, sd] ∧ candidate = dispatchFn slow p.name sd.name step ∧
      slow.blocks = b :: rest ∧ b.label = "entry" ∧
      ∀ (rc : RunCall) (m n : Nat) (st : ExecState),
        lookupReg st p.name = some (.ptr (BitVec.ofNat 64 (2 * n))) →
        ∃ st', execBlockBy rc candidate (m + 1) st (entryBlock p.name) =
            execBlockBy rc candidate m st' b ∧
          st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = some "cd.entry" ∧
          lookupReg st' p.name = lookupReg st p.name ∧
          lookupReg st' sd.name = lookupReg st sd.name := by
  obtain ⟨p, sd, b, rest, hp, hc, hslow, hb, hev⟩ := checked_even h
  refine ⟨p, sd, b, rest, hp, hc, hslow, hb, ?_⟩
  intro rc m n st hptr
  exact hev rc m st _ hptr (by rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero])

/-- **Checked dispatch.** Both input shapes for the same accepted candidate and parameters. -/
theorem checked_dispatch {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p sd b rest, slow.params = [p, sd] ∧ candidate = dispatchFn slow p.name sd.name step ∧
      candidate.blocks.head? = some (entryBlock p.name) ∧
      slow.blocks = b :: rest ∧ b.label = "entry" ∧
      (∀ (rc : RunCall) (n k : Nat) (s : BitVec 64) (st : ExecState), n < 2 ^ 63 →
        lookupReg st p.name = some (.ptr (BitVec.ofNat 64 (2 * n + 1))) →
        lookupReg st sd.name = some (.bits .i64 s) →
        execBlockBy rc candidate (2 * n + 4 + k) st (entryBlock p.name) =
          .returned (some (.bits .i64 (Fold.countdown step n s))) st.mem) ∧
      (∀ (rc : RunCall) (m : Nat) (st : ExecState) (pv : BitVec 64),
        lookupReg st p.name = some (.ptr pv) → pv.getLsbD 0 = false →
        ∃ st', execBlockBy rc candidate (m + 1) st (entryBlock p.name) =
            execBlockBy rc candidate m st' b ∧
          st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = some "cd.entry" ∧
          lookupReg st' p.name = lookupReg st p.name ∧
          lookupReg st' sd.name = lookupReg st sd.name) := by
  obtain ⟨p, sd, b, rest, hp, hc, hslow, hb, hev⟩ := checked_even h
  obtain ⟨p', sd', hp', _, hhead, hodd⟩ := checked_odd h
  rw [hp] at hp'
  obtain ⟨rfl, rfl⟩ : p = p' ∧ sd = sd' := by simpa using hp'
  exact ⟨p, sd, b, rest, hp, hc, hhead, hslow, hb, hodd, hev⟩

end LeanNative.Countdown.Checked

#print axioms LeanNative.Countdown.generate_accept_facts
#print axioms LeanNative.Countdown.check_true_facts
#print axioms LeanNative.Countdown.Checked.ne_of_not_cd
#print axioms LeanNative.Countdown.Checked.not_cd_guard
#print axioms LeanNative.Countdown.Checked.checked_odd
#print axioms LeanNative.Countdown.Checked.checked_even
#print axioms LeanNative.Countdown.Checked.checked_even_tagged
#print axioms LeanNative.Countdown.Checked.checked_dispatch
