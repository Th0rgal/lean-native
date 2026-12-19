import LeanNative.Proofs.Countdown.Entry
import LeanNative.Proofs.Countdown.Fold

/-!
# Countdown dispatch (`LeanNative.Proofs.Countdown.Dispatch`)

End-to-end run of the generated template under the actual evaluator `execBlockBy`, for the exact
function shape `{ slow with blocks := template ptr seed step ++ slow.blocks }`.

* `odd_dispatch`: from `Entry.entryBlock` with the pointer argument bound to the tagged scalar
  `2 * n + 1` (`n < 2^63`) and the seed argument bound to an arbitrary `i64`, with fuel
  `2 * n + 4 + k`, the function returns `Fold.countdown step n seed` and leaves memory unchanged.
  The run goes through `cd.entry`, `cd.odd`, the header phis from `cd.odd`, and `Fold.loop_fold`.
* `even_dispatch`: for a pointer with low bit clear, one block step of `cd.entry` is exactly
  one block step into the first slow block (labelled `entry`), from a state that preserves the
  lookups of both arguments and memory. Nothing is claimed about the slow continuation.

Assumptions: argument lookups in the starting state, and explicit non-collision of the argument
register names with the guard registers (`cd.bits`, `cd.tag`, `cd.isOdd`, and `cd.n0` for the
seed). The call handler, step, `slow`, starting `prevBlock`, globals, and memory are arbitrary.
Nothing is assumed about execution outcomes.
-/

namespace LeanNative.Countdown.Dispatch

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Entry (entryBlock afterEntry masked oddBit)
open LeanNative.Countdown.Loop (loopBlock bodyBlock exitBlock RunCall)

/-- The generated `cd.odd` block. -/
def oddBlock : LLVMBlock :=
  { label := "cd.odd"
    body := [.lshr "cd.n0" false .i64 (.reg "cd.bits") (c64 1)]
    term := .br "cd.loop" }

/-- The exact generated function shape. -/
def dispatchFn (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr) : LLVMFn :=
  { slow with blocks := template ptr seed step ++ slow.blocks }

/-- The emitted template, block by block. -/
theorem template_eq (ptr seed : RegName) (step : WordExpr) :
    template ptr seed step =
      [entryBlock ptr, oddBlock, loopBlock seed ((emitWord step).run #[]).1,
        bodyBlock ((emitWord step).run #[]).2, exitBlock] := by
  unfold template
  rcases (emitWord step).run #[] with ⟨next, code⟩
  rfl

/-- The entry guard is the first block of the generated function. -/
theorem dispatchFn_head (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr) :
    (dispatchFn slow ptr seed step).blocks.head? = some (entryBlock ptr) := by
  simp [dispatchFn, template_eq]

/-! ## Block lookups -/

theorem find_odd (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr) :
    findBlock (dispatchFn slow ptr seed step) "cd.odd" = some oddBlock := by
  simp only [findBlock, dispatchFn, template_eq]
  simp [List.find?, entryBlock, oddBlock]

theorem find_loop (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr) :
    findBlock (dispatchFn slow ptr seed step) "cd.loop" =
      some (loopBlock seed ((emitWord step).run #[]).1) := by
  simp only [findBlock, dispatchFn, template_eq]
  simp [List.find?, entryBlock, oddBlock, loopBlock]

theorem find_body (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr) :
    findBlock (dispatchFn slow ptr seed step) "cd.body" =
      some (bodyBlock ((emitWord step).run #[]).2) := by
  simp only [findBlock, dispatchFn, template_eq]
  simp [List.find?, entryBlock, oddBlock, loopBlock, bodyBlock]

theorem find_exit (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr) :
    findBlock (dispatchFn slow ptr seed step) "cd.exit" = some exitBlock := by
  simp only [findBlock, dispatchFn, template_eq]
  simp [List.find?, entryBlock, oddBlock, loopBlock, bodyBlock, exitBlock]

theorem find_entry (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr)
    (b : LLVMBlock) (rest : List LLVMBlock) (hslow : slow.blocks = b :: rest)
    (hb : b.label = "entry") :
    findBlock (dispatchFn slow ptr seed step) "entry" = some b := by
  simp only [findBlock, dispatchFn, template_eq, hslow]
  simp [List.find?, entryBlock, oddBlock, loopBlock, bodyBlock, exitBlock, hb]

/-! ## The entry block as one `execBlockBy` step -/

/-- State after the entry block, as passed to its successor. -/
def afterGuard (st : ExecState) (p : BitVec 64) : ExecState :=
  { afterEntry st p with prevBlock := some "cd.entry" }

theorem entry_step (rc : RunCall) (fn : LLVMFn) (m : Nat) (st : ExecState) (ptr : RegName)
    (p : BitVec 64) (hptr : lookupReg st ptr = some (.ptr p)) :
    execBlockBy rc fn (m + 1) st (entryBlock ptr) =
      match findBlock fn (if p.getLsbD 0 then "cd.odd" else "entry") with
      | none => .ub "branch to missing block"
      | some next => execBlockBy rc fn m (afterGuard st p) next := by
  have hop : evalOperand st (.reg ptr) = .ptr p := by simp [evalOperand, hptr]
  have hx := Entry.entryBody_exec rc st ptr p hop
  have hc : evalOperand (afterEntry st p) (.reg "cd.isOdd") =
      .bits .i1 (if p.getLsbD 0 then 1 else 0) := by
    simp [evalOperand, lookupReg, afterEntry, bindReg, Entry.oddBit_low]
    rfl
  rw [execBlockBy]
  simp only [entryBlock, evalPhis, List.map_nil, commitPhis, List.foldl_nil]
  rw [hx]
  simp only [hc]
  cases p.getLsbD 0 <;> rfl


/-! ## The `cd.odd` block -/

/-- State after `cd.odd`, as passed to the loop header. -/
def afterOdd (st : ExecState) (p : BitVec 64) : ExecState :=
  { bindReg (afterGuard st p) "cd.n0" (.bits .i64 (p >>> (1#64))) with prevBlock := some "cd.odd" }

theorem odd_step (rc : RunCall) (fn : LLVMFn) (m : Nat) (st : ExecState) (p : BitVec 64)
    (seed : RegName) (step : WordExpr)
    (hloop : findBlock fn "cd.loop" = some (loopBlock seed ((emitWord step).run #[]).1)) :
    execBlockBy rc fn (m + 1) (afterGuard st p) oddBlock =
      execBlockBy rc fn m (afterOdd st p) (loopBlock seed ((emitWord step).run #[]).1) := by
  rw [execBlockBy]
  simp only [oddBlock, evalPhis, List.map_nil, commitPhis, List.foldl_nil]
  simp [execInstrsBy, stepInstrBy, afterGuard, afterEntry, bindReg, lookupReg, List.lookup, c64, evalOperand, shiftResult, flagsOverflow, hloop]
  rfl

/-- The tagged scalar `2 * n + 1` shifted right by one is `n`. -/
theorem untag (n : Nat) (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 (2 * n + 1) >>> (1#64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight]
  omega

theorem tagged_lsb (n : Nat) : (BitVec.ofNat 64 (2 * n + 1)).getLsbD 0 = true := by
  simp [BitVec.getLsbD_ofNat]


/-! ## Odd dispatch: entry, `cd.odd`, header phis, loop fold -/

/-- Header phis evaluated from `cd.odd`: `cd.n` is the untagged scalar, `cd.acc` the seed. -/
theorem odd_phis (st : ExecState) (seed : RegName) (step : WordExpr) (n : Nat) (hn : n < 2 ^ 63)
    (s : BitVec 64) (hseed : lookupReg st seed = some (.bits .i64 s))
    (hs_bits : seed ≠ "cd.bits") (hs_tag : seed ≠ "cd.tag") (hs_odd : seed ≠ "cd.isOdd")
    (hs_n0 : seed ≠ "cd.n0") :
    let st' := afterOdd st (BitVec.ofNat 64 (2 * n + 1))
    evalPhis st' st'.prevBlock (loopBlock seed ((emitWord step).run #[]).1).phis =
      [("cd.n", .bits .i64 (BitVec.ofNat 64 n)), ("cd.acc", .bits .i64 s)] := by
  intro st'
  rw [show st'.prevBlock = some "cd.odd" from rfl, Loop.loop_phis_from_odd]
  simp only [lookupReg] at hseed
  have h1 : (seed == "cd.bits") = false := beq_false_of_ne hs_bits
  have h2 : (seed == "cd.tag") = false := beq_false_of_ne hs_tag
  have h3 : (seed == "cd.isOdd") = false := beq_false_of_ne hs_odd
  have h4 : (seed == "cd.n0") = false := beq_false_of_ne hs_n0
  simp [st', evalTypedOperand, evalOperand, lookupReg, afterOdd, afterGuard, afterEntry, bindReg,
    List.lookup, untag n hn, hseed, h1, h2, h3, h4]

/-- **Odd dispatch.** Executing the generated entry guard of
`{ slow with blocks := template ptr seed step ++ slow.blocks }` with the pointer argument bound to
the tagged scalar `2 * n + 1` (`n < 2^63`) and the seed bound to any `i64` returns the countdown
fold with unchanged memory, given fuel `2 * n + 4 + k`. -/
theorem odd_dispatch (rc : RunCall) (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr)
    (n k : Nat) (hn : n < 2 ^ 63) (s : BitVec 64) (st : ExecState)
    (hptr : lookupReg st ptr = some (.ptr (BitVec.ofNat 64 (2 * n + 1))))
    (hseed : lookupReg st seed = some (.bits .i64 s))
    (hs_bits : seed ≠ "cd.bits") (hs_tag : seed ≠ "cd.tag") (hs_odd : seed ≠ "cd.isOdd")
    (hs_n0 : seed ≠ "cd.n0") :
    execBlockBy rc (dispatchFn slow ptr seed step) (2 * n + 4 + k) st (entryBlock ptr) =
      .returned (some (.bits .i64 (Fold.countdown step n s))) st.mem := by
  rw [show 2 * n + 4 + k = ((2 * n + 2 + k) + 1) + 1 by omega,
    entry_step rc _ _ st ptr _ hptr, tagged_lsb]
  simp only [ite_true, find_odd]
  rw [odd_step rc _ _ st _ seed step (find_loop slow ptr seed step),
    Fold.loop_fold rc _ seed step (find_loop slow ptr seed step) (find_body slow ptr seed step)
      (find_exit slow ptr seed step) n k _ s (by omega)
      (odd_phis st seed step n hn s hseed hs_bits hs_tag hs_odd hs_n0)]
  rfl


/-! ## Even dispatch: transition to the old entry -/

/-- The guard only binds `cd.bits`, `cd.tag`, `cd.isOdd`; every other register lookup is kept. -/
theorem afterGuard_lookup (st : ExecState) (p : BitVec 64) (r : RegName)
    (h_bits : r ≠ "cd.bits") (h_tag : r ≠ "cd.tag") (h_odd : r ≠ "cd.isOdd") :
    lookupReg (afterGuard st p) r = lookupReg st r := by
  have h1 : (r == "cd.bits") = false := beq_false_of_ne h_bits
  have h2 : (r == "cd.tag") = false := beq_false_of_ne h_tag
  have h3 : (r == "cd.isOdd") = false := beq_false_of_ne h_odd
  simp [lookupReg, afterGuard, afterEntry, bindReg, List.lookup, h1, h2, h3]

/-- **Even dispatch.** For a pointer with bit zero clear, one block step of the generated entry
guard is exactly one block step into the first slow block (labelled `entry`), from a state with
the same memory and globals, `prevBlock = cd.entry`, and unchanged lookups of both arguments.
Nothing is claimed about what the slow block then does. -/
theorem even_dispatch (rc : RunCall) (slow : LLVMFn) (ptr seed : RegName) (step : WordExpr)
    (b : LLVMBlock) (rest : List LLVMBlock) (hslow : slow.blocks = b :: rest)
    (hb : b.label = "entry") (m : Nat) (st : ExecState) (p : BitVec 64)
    (hptr : lookupReg st ptr = some (.ptr p)) (heven : p.getLsbD 0 = false)
    (hp_bits : ptr ≠ "cd.bits") (hp_tag : ptr ≠ "cd.tag") (hp_odd : ptr ≠ "cd.isOdd")
    (hs_bits : seed ≠ "cd.bits") (hs_tag : seed ≠ "cd.tag") (hs_odd : seed ≠ "cd.isOdd") :
    ∃ st', execBlockBy rc (dispatchFn slow ptr seed step) (m + 1) st (entryBlock ptr) =
        execBlockBy rc (dispatchFn slow ptr seed step) m st' b ∧
      st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = some "cd.entry" ∧
      lookupReg st' ptr = lookupReg st ptr ∧ lookupReg st' seed = lookupReg st seed := by
  refine ⟨afterGuard st p, ?_, rfl, rfl, rfl,
    afterGuard_lookup st p ptr hp_bits hp_tag hp_odd,
    afterGuard_lookup st p seed hs_bits hs_tag hs_odd⟩
  rw [entry_step rc _ m st ptr p hptr, heven]
  simp only [Bool.false_eq_true, ite_false, find_entry slow ptr seed step b rest hslow hb]

/-- The even transition for any even word `2 * n` (bit zero clear). -/
theorem even_dispatch_tagged (rc : RunCall) (slow : LLVMFn) (ptr seed : RegName)
    (step : WordExpr) (b : LLVMBlock) (rest : List LLVMBlock) (hslow : slow.blocks = b :: rest)
    (hb : b.label = "entry") (m n : Nat) (st : ExecState)
    (hptr : lookupReg st ptr = some (.ptr (BitVec.ofNat 64 (2 * n))))
    (hp_bits : ptr ≠ "cd.bits") (hp_tag : ptr ≠ "cd.tag") (hp_odd : ptr ≠ "cd.isOdd")
    (hs_bits : seed ≠ "cd.bits") (hs_tag : seed ≠ "cd.tag") (hs_odd : seed ≠ "cd.isOdd") :
    ∃ st', execBlockBy rc (dispatchFn slow ptr seed step) (m + 1) st (entryBlock ptr) =
        execBlockBy rc (dispatchFn slow ptr seed step) m st' b ∧
      st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = some "cd.entry" ∧
      lookupReg st' ptr = lookupReg st ptr ∧ lookupReg st' seed = lookupReg st seed :=
  even_dispatch rc slow ptr seed step b rest hslow hb m st _ hptr
    (by rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]) hp_bits hp_tag hp_odd hs_bits hs_tag hs_odd


/-! ## Checked candidates -/

/-- A candidate accepted by `check` has exactly the `dispatchFn` shape, its first block is the
entry guard, and the odd run computes the countdown fold. The seed non-collision is explicit. -/
theorem checked_odd_dispatch {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p sd, slow.params = [p, sd] ∧ candidate = dispatchFn slow p.name sd.name step ∧
      candidate.blocks.head? = some (entryBlock p.name) ∧
      ∀ (rc : RunCall) (n k : Nat) (s : BitVec 64) (st : ExecState), n < 2 ^ 63 →
        lookupReg st p.name = some (.ptr (BitVec.ofNat 64 (2 * n + 1))) →
        lookupReg st sd.name = some (.bits .i64 s) →
        sd.name ≠ "cd.bits" → sd.name ≠ "cd.tag" → sd.name ≠ "cd.isOdd" → sd.name ≠ "cd.n0" →
        execBlockBy rc candidate (2 * n + 4 + k) st (entryBlock p.name) =
          .returned (some (.bits .i64 (Fold.countdown step n s))) st.mem := by
  obtain ⟨p, sd, hp, hc⟩ := check_true_shape h
  refine ⟨p, sd, hp, hc, ?_, ?_⟩
  · rw [hc]; exact dispatchFn_head slow p.name sd.name step
  · intro rc n k s st hn hptr hseed h1 h2 h3 h4
    rw [hc]
    exact odd_dispatch rc slow p.name sd.name step n k hn s st hptr hseed h1 h2 h3 h4

end LeanNative.Countdown.Dispatch

#print axioms LeanNative.Countdown.Dispatch.template_eq
#print axioms LeanNative.Countdown.Dispatch.dispatchFn_head
#print axioms LeanNative.Countdown.Dispatch.find_odd
#print axioms LeanNative.Countdown.Dispatch.find_loop
#print axioms LeanNative.Countdown.Dispatch.find_body
#print axioms LeanNative.Countdown.Dispatch.find_exit
#print axioms LeanNative.Countdown.Dispatch.find_entry
#print axioms LeanNative.Countdown.Dispatch.entry_step
#print axioms LeanNative.Countdown.Dispatch.odd_step
#print axioms LeanNative.Countdown.Dispatch.untag
#print axioms LeanNative.Countdown.Dispatch.tagged_lsb
#print axioms LeanNative.Countdown.Dispatch.odd_phis
#print axioms LeanNative.Countdown.Dispatch.odd_dispatch
#print axioms LeanNative.Countdown.Dispatch.afterGuard_lookup
#print axioms LeanNative.Countdown.Dispatch.even_dispatch
#print axioms LeanNative.Countdown.Dispatch.even_dispatch_tagged
#print axioms LeanNative.Countdown.Dispatch.checked_odd_dispatch
