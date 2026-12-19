import LeanNative.Backend.CountdownTarget
import LeanNative.Backend.LLVMAst.Eval

/-!
# Countdown loop header and exit (`LeanNative.Proofs.Countdown.Loop`)

Semantics of the generated `cd.loop` header block and the `cd.exit` block under the actual
evaluator `LLVMAst.execBlockBy`, for an arbitrary call handler and an arbitrary function whose
`findBlock` lookups return the template blocks.

* `template_loop_tail`: the last three emitted blocks are exactly `loopBlock`, `bodyBlock`,
  `exitBlock` instantiated with the output of `emitWord`.
* `loop_zero_exit`: if the header phis evaluate `cd.n = 0` and `cd.acc = i64 a`, the header
  branches to `cd.exit`, which returns `i64 a` with memory unchanged.
* `loop_nonzero_body`: if the header phis evaluate `cd.n = n ≠ 0`, the header continues
  with whatever block `findBlock fn "cd.body"` returns, from an explicit state that keeps memory
  and globals and records `prevBlock = cd.loop`.

The phi values are hypotheses about `evalPhis`, not about the execution outcome.
`loop_phis_from_body` and `loop_phis_from_odd` compute them for both predecessors.
The body block's own semantics and the loop induction are separate obligations.
-/

namespace LeanNative.Countdown.Loop

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-- The call handler parameter of `execBlockBy`. -/
abbrev RunCall :=
  ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal →
    ExecOutcome ⊕ ExecState

/-- The generated loop header, given the seed parameter and the step result operand. -/
def loopBlock (seed : RegName) (next : Operand) : LLVMBlock :=
  { label := "cd.loop"
    phis := [
      { dst := "cd.n", ty := .int .i64
        incomings := [(.reg "cd.n0", "cd.odd"), (.reg "cd.n1", "cd.body")] },
      { dst := "cd.acc", ty := .int .i64
        incomings := [(.reg seed, "cd.odd"), (next, "cd.body")] }]
    body := [.icmp "cd.zero" .eq (.int .i64) (.reg "cd.n") (c64 0)]
    term := .condBr (.reg "cd.zero") "cd.exit" "cd.body" }

/-- The generated loop body, given the step code emitted by `emitWord`. -/
def bodyBlock (code : Array LLVMInstr) : LLVMBlock :=
  { label := "cd.body"
    body := .sub "cd.n1" .none .i64 (.reg "cd.n") (c64 1) :: code.toList
    term := .br "cd.loop" }

/-- The generated exit block. -/
def exitBlock : LLVMBlock :=
  { label := "cd.exit", term := .ret (some (.int .i64, .reg "cd.acc")) }

/-- The definitions above are exactly the last three blocks of the actual `template`. -/
theorem template_loop_tail (ptr seed : RegName) (step : WordExpr) :
    (template ptr seed step).drop 2 =
      [loopBlock seed ((emitWord step).run #[]).1, bodyBlock ((emitWord step).run #[]).2,
        exitBlock] := by
  unfold template
  rcases (emitWord step).run #[] with ⟨next, code⟩
  rfl

/-! ## Phi evaluation from each predecessor -/

theorem loop_phis_from_body (st : ExecState) (seed : RegName) (next : Operand) :
    evalPhis st (some "cd.body") (loopBlock seed next).phis =
      [("cd.n", evalTypedOperand st (.int .i64) (.reg "cd.n1")),
       ("cd.acc", evalTypedOperand st (.int .i64) next)] := by
  simp [evalPhis, resolvePhi, loopBlock, List.find?]

theorem loop_phis_from_odd (st : ExecState) (seed : RegName) (next : Operand) :
    evalPhis st (some "cd.odd") (loopBlock seed next).phis =
      [("cd.n", evalTypedOperand st (.int .i64) (.reg "cd.n0")),
       ("cd.acc", evalTypedOperand st (.int .i64) (.reg seed))] := by
  simp [evalPhis, resolvePhi, loopBlock, List.find?]

/-! ## Header step -/

/-- State after the header phis are committed and `cd.zero` is computed. -/
def afterHeader (st : ExecState) (n : BitVec 64) (acc : LLVMVal) : ExecState :=
  bindReg (bindReg (bindReg st "cd.n" (.bits .i64 n)) "cd.acc" acc) "cd.zero"
    (.bits .i1 (if n == 0#64 then 1#1 else 0#1))

theorem header_body_exec (rc : RunCall) (st : ExecState) (n : BitVec 64) (acc : LLVMVal) :
    execInstrsBy rc (bindReg (bindReg st "cd.n" (.bits .i64 n)) "cd.acc" acc)
        [.icmp "cd.zero" .eq (.int .i64) (.reg "cd.n") (c64 0)] =
      .inr (afterHeader st n acc) := by
  simp [execInstrsBy, stepInstrBy, evalOperand, lookupReg, bindReg, c64, icmpEval, afterHeader]
  rfl

/-- Running the loop header for one block step, with phis already evaluated. -/
theorem loop_header_step (rc : RunCall) (fn : LLVMFn) (k : Nat) (st : ExecState)
    (seed : RegName) (next : Operand) (n : BitVec 64) (acc : LLVMVal)
    (hphi : evalPhis st st.prevBlock (loopBlock seed next).phis =
      [("cd.n", .bits .i64 n), ("cd.acc", acc)]) :
    execBlockBy rc fn (k + 1) st (loopBlock seed next) =
      match findBlock fn (if n == 0#64 then "cd.exit" else "cd.body") with
      | none => .ub "branch to missing block"
      | some blk =>
        execBlockBy rc fn k { afterHeader st n acc with prevBlock := some "cd.loop" } blk := by
  have hcommit : commitPhis st [("cd.n", .bits .i64 n), ("cd.acc", acc)] =
      bindReg (bindReg st "cd.n" (.bits .i64 n)) "cd.acc" acc := rfl
  have hbody := header_body_exec rc st n acc
  simp only [execBlockBy, hphi, hcommit]
  rw [show (loopBlock seed next).body =
      [.icmp "cd.zero" .eq (.int .i64) (.reg "cd.n") (c64 0)] from rfl, hbody]
  simp only [loopBlock]
  have hz : evalOperand (afterHeader st n acc) (.reg "cd.zero") =
      .bits .i1 (if n == 0#64 then 1#1 else 0#1) := by
    simp [evalOperand, lookupReg, afterHeader, bindReg]
  rw [hz]
  by_cases h : n = 0#64
  · subst h; rfl
  · have hb : (n == 0#64) = false := by simpa using h
    simp only [hb]
    rfl

/-! ## Branches -/

/-- Zero branch: the header goes to `cd.exit`, which returns the accumulator with memory unchanged. -/
theorem loop_zero_exit (rc : RunCall) (fn : LLVMFn) (k : Nat) (st : ExecState)
    (seed : RegName) (next : Operand) (a : BitVec 64)
    (hexit : findBlock fn "cd.exit" = some exitBlock)
    (hphi : evalPhis st st.prevBlock (loopBlock seed next).phis =
      [("cd.n", .bits .i64 0#64), ("cd.acc", .bits .i64 a)]) :
    execBlockBy rc fn (k + 2) st (loopBlock seed next) =
      .returned (some (.bits .i64 a)) st.mem := by
  rw [loop_header_step rc fn (k + 1) st seed next 0#64 _ hphi]
  simp only [BEq.rfl, ite_true, hexit]
  simp [execBlockBy, exitBlock, evalPhis, commitPhis, execInstrsBy, evalTypedOperand,
    evalOperand, lookupReg, afterHeader, bindReg, List.lookup]

/-- Nonzero branch: the header continues with the block that `cd.body` looks up to, from an
explicit state. -/
theorem loop_nonzero_body (rc : RunCall) (fn : LLVMFn) (k : Nat) (st : ExecState)
    (seed : RegName) (next : Operand) (n : BitVec 64) (acc : LLVMVal) (body : LLVMBlock)
    (hn : n ≠ 0#64)
    (hbody : findBlock fn "cd.body" = some body)
    (hphi : evalPhis st st.prevBlock (loopBlock seed next).phis =
      [("cd.n", .bits .i64 n), ("cd.acc", acc)]) :
    execBlockBy rc fn (k + 1) st (loopBlock seed next) =
      execBlockBy rc fn k { afterHeader st n acc with prevBlock := some "cd.loop" } body := by
  rw [loop_header_step rc fn k st seed next n acc hphi]
  have hb : (n == 0#64) = false := by simpa using hn
  simp only [hb, Bool.false_eq_true, ite_false, hbody]

/-- The state entering the body keeps memory and globals, records the header as predecessor,
and binds `cd.n` and `cd.acc` to the phi values. -/
theorem afterHeader_facts (st : ExecState) (n : BitVec 64) (acc : LLVMVal) (hn : n ≠ 0#64) :
    let st' := { afterHeader st n acc with prevBlock := some "cd.loop" }
    st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = some "cd.loop" ∧
      lookupReg st' "cd.n" = some (.bits .i64 n) ∧ lookupReg st' "cd.acc" = some acc ∧
      lookupReg st' "cd.zero" = some (.bits .i1 0#1) := by
  have hb : (n == 0#64) = false := by simpa using hn
  simp [afterHeader, bindReg, lookupReg, hb, List.lookup]

/-- Combined nonzero statement in the requested form: memory preserved, `prevBlock` set. -/
theorem loop_nonzero_reaches_body (rc : RunCall) (fn : LLVMFn) (k : Nat) (st : ExecState)
    (seed : RegName) (next : Operand) (n : BitVec 64) (acc : LLVMVal) (body : LLVMBlock)
    (hn : n ≠ 0#64)
    (hbody : findBlock fn "cd.body" = some body)
    (hphi : evalPhis st st.prevBlock (loopBlock seed next).phis =
      [("cd.n", .bits .i64 n), ("cd.acc", acc)]) :
    ∃ st', execBlockBy rc fn (k + 1) st (loopBlock seed next) = execBlockBy rc fn k st' body ∧
      st'.mem = st.mem ∧ st'.prevBlock = some "cd.loop" ∧
      lookupReg st' "cd.n" = some (.bits .i64 n) ∧ lookupReg st' "cd.acc" = some acc :=
  let h := afterHeader_facts st n acc hn
  ⟨_, loop_nonzero_body rc fn k st seed next n acc body hn hbody hphi,
    h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end LeanNative.Countdown.Loop

#print axioms LeanNative.Countdown.Loop.template_loop_tail
#print axioms LeanNative.Countdown.Loop.loop_phis_from_body
#print axioms LeanNative.Countdown.Loop.loop_phis_from_odd
#print axioms LeanNative.Countdown.Loop.loop_header_step
#print axioms LeanNative.Countdown.Loop.loop_zero_exit
#print axioms LeanNative.Countdown.Loop.loop_nonzero_body
#print axioms LeanNative.Countdown.Loop.loop_nonzero_reaches_body
