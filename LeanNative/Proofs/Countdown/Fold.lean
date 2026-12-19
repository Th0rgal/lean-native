import LeanNative.Proofs.Countdown.Loop
import LeanNative.Proofs.Countdown.Word

/-!
# Countdown loop induction (`LeanNative.Proofs.Countdown.Fold`)

Connects the header lemmas of `Loop` (`loop_nonzero_body`, `loop_zero_exit`,
`loop_phis_from_body`) with the body lemma of `Word` (`countdown_body_correct`) and proves, by
induction on the trip count, that the generated loop computes the mathematical countdown fold.

Assumptions are only:
* the three `findBlock` lookups return exactly the generated `cd.loop`, `cd.body`, `cd.exit`
  blocks (instantiated with the output of `emitWord step`, cf. `Loop.template_loop_tail`);
* the header phis, evaluated from the incoming state, produce `cd.n = n` and `cd.acc = a`
  (the same hypothesis shape as `Loop.loop_zero_exit` / `Loop.loop_nonzero_body`).

Nothing is assumed about execution outcomes. The call handler `rc` and `step` are arbitrary,
`n < 2^64`, and the fuel is `2 * n + 2 + k` for any `k`.
-/

namespace LeanNative.Countdown.Fold

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Loop (loopBlock bodyBlock exitBlock afterHeader)

/-- Reference semantics: `n` iterations of `acc := step(acc, i)` for `i = n-1, …, 0`. -/
def countdown (step : WordExpr) : Nat → BitVec 64 → BitVec 64
  | 0, a => a
  | n + 1, a => countdown step n (step.denote a (BitVec.ofNat 64 n))

/-! ## Small helpers -/

theorem ofNat_succ_ne_zero {n : Nat} (_h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro he
  have := congrArg BitVec.toNat he
  simp at this
  omega

theorem ofNat_succ_sub_one {n : Nat} (_h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

/-- Operands allowed by `OpOk` evaluate identically with or without a type annotation. -/
theorem evalTyped_of_opOk {m : Nat} (st : ExecState) (ty : LLVMType) :
    ∀ {op : Operand}, OpOk m op → evalTypedOperand st ty op = evalOperand st op
  | .reg _, _ => rfl
  | .constInt _ _, _ => rfl

/-- The operand produced by `emitWord` is a register or an integer constant. -/
theorem emitWord_opOk (step : WordExpr) :
    OpOk ((emitWord step).run #[]).2.size ((emitWord step).run #[]).1 := by
  have henv : Env 0 0 ({ regs := [("cd.acc", .bits .i64 0), ("cd.n1", .bits .i64 0)] } : ExecState) := by
    constructor <;> rfl
  obtain ⟨_, _, _, _, _, _, hok, _⟩ :=
    emitWord_good (fun _ _ _ _ _ _ => .inr {}) 0 0 step #[] _ henv
  exact hok

/-- Changing `prevBlock` does not affect evaluation of `OpOk` operands. -/
theorem evalOperand_prev {m : Nat} (st : ExecState) (p : Option BlockLabel) :
    ∀ {op : Operand}, OpOk m op → evalOperand { st with prevBlock := p } op = evalOperand st op
  | .reg _, _ => rfl
  | .constInt _ _, _ => rfl

/-! ## One body iteration -/

/-- Running the generated `cd.body` block from the state the header passes to it: the block
falls through to the header with `cd.n1 = N - 1`, the step result operand evaluating to
`step(a, N - 1)`, memory unchanged, and `prevBlock = cd.body`. -/
theorem body_to_loop (rc : Loop.RunCall) (fn : LLVMFn) (k : Nat) (st : ExecState)
    (seed : RegName) (step : WordExpr) (N a : BitVec 64) (hN : N ≠ 0#64)
    (hloop : findBlock fn "cd.loop" = some (loopBlock seed ((emitWord step).run #[]).1)) :
    ∃ st'', execBlockBy rc fn (k + 1)
        { afterHeader st N (.bits .i64 a) with prevBlock := some "cd.loop" }
        (bodyBlock ((emitWord step).run #[]).2) =
        execBlockBy rc fn k st'' (loopBlock seed ((emitWord step).run #[]).1) ∧
      st''.prevBlock = some "cd.body" ∧
      lookupReg st'' "cd.n1" = some (.bits .i64 (N - 1#64)) ∧
      evalOperand st'' ((emitWord step).run #[]).1 = .bits .i64 (step.denote a (N - 1#64)) ∧
      st''.mem = st.mem := by
  have hf := Loop.afterHeader_facts st N (.bits .i64 a) hN
  simp only at hf
  obtain ⟨hm1, -, -, hn1, hacc1, -⟩ := hf
  obtain ⟨st', hx, hv, hpred, hm, -, -⟩ := countdown_body_correct rc a N step
    { afterHeader st N (.bits .i64 a) with prevBlock := some "cd.loop" } hacc1 hn1
  refine ⟨{ st' with prevBlock := some "cd.body" }, ?_, rfl, hpred, ?_, ?_⟩
  · rw [execBlockBy]
    simp only [bodyBlock, evalPhis, List.map_nil, commitPhis, List.foldl_nil]
    rw [hx]
    simp only [hloop]
  · rw [evalOperand_prev _ _ (emitWord_opOk step)]; exact hv
  · exact hm.trans hm1

/-! ## Loop induction -/

/-- **Countdown fold.** From any state whose header phis yield `cd.n = n` and `cd.acc = a`,
the generated loop with fuel `2 * n + 2 + k` returns the reference fold `countdown step n a`
and leaves memory unchanged. -/
theorem loop_fold (rc : Loop.RunCall) (fn : LLVMFn) (seed : RegName) (step : WordExpr)
    (hloop : findBlock fn "cd.loop" = some (loopBlock seed ((emitWord step).run #[]).1))
    (hbody : findBlock fn "cd.body" = some (bodyBlock ((emitWord step).run #[]).2))
    (hexit : findBlock fn "cd.exit" = some exitBlock) :
    ∀ (n k : Nat) (st : ExecState) (a : BitVec 64), n < 2 ^ 64 →
      evalPhis st st.prevBlock (loopBlock seed ((emitWord step).run #[]).1).phis =
        [("cd.n", .bits .i64 (BitVec.ofNat 64 n)), ("cd.acc", .bits .i64 a)] →
      execBlockBy rc fn (2 * n + 2 + k) st (loopBlock seed ((emitWord step).run #[]).1) =
        .returned (some (.bits .i64 (countdown step n a))) st.mem := by
  intro n
  induction n with
  | zero =>
    intro k st a _ hphi
    rw [show 2 * 0 + 2 + k = k + 2 by omega]
    exact Loop.loop_zero_exit rc fn k st seed _ a hexit hphi
  | succ n ih =>
    intro k st a hlt hphi
    have hN := ofNat_succ_ne_zero hlt
    rw [show 2 * (n + 1) + 2 + k = ((2 * n + 2 + k) + 1) + 1 by omega,
      Loop.loop_nonzero_body rc fn _ st seed _ _ _ _ hN hbody hphi]
    obtain ⟨st'', hrun, hprev, hn1, hv, hm⟩ :=
      body_to_loop rc fn (2 * n + 2 + k) st seed step _ a hN hloop
    rw [hrun]
    rw [ofNat_succ_sub_one hlt] at hn1 hv
    have hphi' : evalPhis st'' st''.prevBlock (loopBlock seed ((emitWord step).run #[]).1).phis =
        [("cd.n", .bits .i64 (BitVec.ofNat 64 n)),
         ("cd.acc", .bits .i64 (step.denote a (BitVec.ofNat 64 n)))] := by
      rw [hprev, Loop.loop_phis_from_body, evalTyped_of_opOk st'' _ (m := 0) (op := .reg "cd.n1")
          (Or.inr (Or.inl rfl)), evalTyped_of_opOk st'' _ (emitWord_opOk step), hv]
      simp [evalOperand, hn1]
    rw [ih k st'' _ (by omega) hphi', hm]
    rfl

/-- Headline: for any trip count `n < 2^64`, accumulator `a`, call handler and step, the
generated header entered with phis `cd.n = n`, `cd.acc = a` returns the pure countdown fold
with unchanged memory, given fuel `2 * n + 2 + k`. -/
theorem countdown_loop_correct (rc : Loop.RunCall) (fn : LLVMFn) (seed : RegName)
    (step : WordExpr) (n : Nat) (hn : n < 2 ^ 64) (a : BitVec 64) (k : Nat) (st : ExecState)
    (hloop : findBlock fn "cd.loop" = some (loopBlock seed ((emitWord step).run #[]).1))
    (hbody : findBlock fn "cd.body" = some (bodyBlock ((emitWord step).run #[]).2))
    (hexit : findBlock fn "cd.exit" = some exitBlock)
    (hphi : evalPhis st st.prevBlock (loopBlock seed ((emitWord step).run #[]).1).phis =
      [("cd.n", .bits .i64 (BitVec.ofNat 64 n)), ("cd.acc", .bits .i64 a)]) :
    execBlockBy rc fn (2 * n + 2 + k) st (loopBlock seed ((emitWord step).run #[]).1) =
      .returned (some (.bits .i64 (countdown step n a))) st.mem :=
  loop_fold rc fn seed step hloop hbody hexit n k st a hn hphi

end LeanNative.Countdown.Fold

#print axioms LeanNative.Countdown.Fold.ofNat_succ_ne_zero
#print axioms LeanNative.Countdown.Fold.ofNat_succ_sub_one
#print axioms LeanNative.Countdown.Fold.evalTyped_of_opOk
#print axioms LeanNative.Countdown.Fold.emitWord_opOk
#print axioms LeanNative.Countdown.Fold.evalOperand_prev
#print axioms LeanNative.Countdown.Fold.body_to_loop
#print axioms LeanNative.Countdown.Fold.loop_fold
#print axioms LeanNative.Countdown.Fold.countdown_loop_correct
