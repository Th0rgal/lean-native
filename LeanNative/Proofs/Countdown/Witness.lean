import LeanNative.Proofs.Countdown.Function

/-!
# Two-sided countdown witnesses (`LeanNative.Proofs.Countdown.Witness`)

Two-sided verification (CONTRIBUTING.md, item 4) for the Gate 0 countdown template, stated on the
actual whole-function evaluator `LLVMAst.execFn` over a real `LLVMFn`.

* `RefinesOn mod_ fn step`: a **scoped scalar** refinement property local to this file. For every
  external-call oracle, every `n < 2^63`, and every `i64` seed, there is a fuel bound `F` such that
  `execFn mod_ fn [.ptr (2 * n + 1), .bits .i64 seed] fuel oracle` returns
  `Fold.countdown step n seed` for every `fuel ≥ F`. Only the tagged-scalar (odd pointer) input
  shape is covered. Nothing is said about even (heap) pointers, the slow path, or memory.

  This is **not** `LeanNative.Semantics.RefinesOn` (the LNIR-level relation of `Semantics.Equiv`);
  the two are unrelated definitions that happen to share a name. Nothing here is a heap proof.

* Positive side: `refinesOn_of_check` derives `RefinesOn` for every candidate accepted by
  `check slow true step`, through `Function.checked_execFn_odd`, for any module whose globals
  initialize. `witness_check` shows a concrete slow function is accepted (reachability),
  `witness_refines` instantiates the general theorem, and `witness_run_n2` evaluates the accepted
  function on `n = 2`, `seed = 0` to the expected value `1` (non-vacuity).

* Negative side (kernel-checked mutants of the actual emitted template, with a slow `entry` block
  returning the asymmetric sentinel `0x5EED`):
  - `guardMutant`: the `cd.entry` predicate `icmp ne` is inverted to `icmp eq`, so tagged scalars
    take the slow path. `guardMutant_not_refines`: `¬ RefinesOn` (witness `n = 1`, `seed = 0`:
    expected `0`, actual sentinel `0x5EED` at every fuel `≥ F + 10`).
  - `bodyMutant`: the `cd.loop` phi for `cd.acc` drops the updated accumulator on the back edge
    from `cd.body` and re-uses `cd.acc`. `bodyMutant_not_refines`: `¬ RefinesOn` (witness
    `n = 2`, `seed = 0`: expected `1`, actual `0`).
  Both mutants are also rejected by `check` (`guardMutant_check`, `bodyMutant_check`).

The concrete facts are discharged by `decide`, `decide +kernel`, and `rfl` (kernel reduction only).
-/

namespace LeanNative.Countdown.Witness

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Dispatch (dispatchFn)

/-- Scoped scalar refinement on the actual `execFn`: tagged inputs `2 * n + 1` with `n < 2^63`,
arbitrary seed and oracle, all sufficiently large fuel, expected result `Fold.countdown`. -/
def RefinesOn (mod_ : LLVMModule) (fn : LLVMFn) (step : WordExpr) : Prop :=
  ∀ (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult) (n : Nat) (seed : BitVec 64),
    n < 2 ^ 63 → ∃ F : Nat, ∀ fuel : Nat, F ≤ fuel →
      execFn mod_ fn [.ptr (BitVec.ofNat 64 (2 * n + 1)), .bits .i64 seed] fuel oracle =
        .returned (some (.bits .i64 (Fold.countdown step n seed)))

/-! ## General positive side -/

/-- **Positive.** Every `check`-accepted candidate satisfies the scoped `RefinesOn`, with fuel
bound `2 * n + 4`, in any module whose globals initialize. -/
theorem refinesOn_of_check {slow candidate : LLVMFn} {step : WordExpr} {mod_ : LLVMModule}
    {mem : ByteMem} {globals : List (GlobalSym × BitVec 64)}
    (h : check slow true step candidate = some true)
    (hg : initGlobals mod_ = some (mem, globals)) :
    RefinesOn mod_ candidate step := by
  intro oracle n seed hn
  refine ⟨2 * n + 4, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = 2 * n + 4 + k := ⟨fuel - (2 * n + 4), by omega⟩
  exact Function.checked_execFn_odd h hg oracle n k hn seed

/-! ## Concrete accepted example -/

/-- The sentinel returned by the slow path; distinct from every expected value used below. -/
def sentinel : BitVec 64 := 0x5EED#64

/-- Slow function: `i64 f(ptr p, i64 seed) { entry: ret i64 0x5EED }`. -/
def slowFn : LLVMFn :=
  { name := "f", retTy := .int .i64
    params := [{ name := "p", ty := .ptr 0 }, { name := "seed", ty := .int .i64 }]
    blocks := [{ label := "entry", term := .ret (some (.int .i64, .constInt .i64 sentinel)) }] }

/-- `step(acc, pred) = acc + pred`. -/
def stepAdd : WordExpr := .add .acc .pred

/-- The accepted candidate: the actual emitted template prepended to `slowFn`. -/
def candidate : LLVMFn := dispatchFn slowFn "p" "seed" stepAdd

/-- The empty module; its globals trivially initialize. -/
def mod0 : LLVMModule := {}

theorem mod0_init : initGlobals mod0 = some ({}, []) := rfl

/-- **Reachability.** `check` accepts the concrete candidate. -/
theorem witness_check : check slowFn true stepAdd candidate = some true := by decide +kernel

/-- `generate` itself produces the candidate (no rejection reason). -/
theorem witness_generate : generate slowFn true stepAdd = some (candidate, none) := by decide +kernel

/-- **Positive instance.** -/
theorem witness_refines : RefinesOn mod0 candidate stepAdd :=
  refinesOn_of_check witness_check mod0_init

/-- **Non-vacuity.** The concrete run with `n = 2`, `seed = 0` returns `countdown = 0 + 1 + 0 = 1`. -/
theorem witness_run_n2 :
    execFn mod0 candidate [.ptr (BitVec.ofNat 64 5), .bits .i64 0#64] 8 =
      .returned (some (.bits .i64 1#64)) := by decide

theorem witness_expected_n2 : Fold.countdown stepAdd 2 0#64 = 1#64 := by decide

theorem witness_expected_n1 : Fold.countdown stepAdd 1 0#64 = 0#64 := by decide

/-! ## Mutants of the actual template -/

/-- Invert the tag test `icmp ne` → `icmp eq`. -/
def invertIcmp : LLVMInstr → LLVMInstr
  | .icmp d .ne t a b => .icmp d .eq t a b
  | i => i

/-- Guard mutant: the `cd.entry` predicate of the emitted candidate is inverted. -/
def guardMutant : LLVMFn :=
  { candidate with blocks := candidate.blocks.map fun b =>
      if b.label = "cd.entry" then { b with body := b.body.map invertIcmp } else b }

/-- Body mutant: the `cd.acc` phi of the emitted `cd.loop` ignores the updated accumulator on the
back edge from `cd.body` and re-uses `cd.acc`. -/
def bodyMutant : LLVMFn :=
  { candidate with blocks := candidate.blocks.map fun b =>
      if b.label = "cd.loop" then
        { b with phis := b.phis.map fun phi =>
            if phi.dst = "cd.acc" then
              { phi with incomings := phi.incomings.map fun (op, l) =>
                  if l = "cd.body" then (.reg "cd.acc", l) else (op, l) }
            else phi }
      else b }

/-- The guard mutant differs from the accepted candidate only in the `cd.entry` predicate. -/
theorem guardMutant_entry :
    guardMutant.blocks.head? = some
      { label := "cd.entry"
        body := [.ptrtoint "cd.bits" 0 (.reg "p") .i64,
          .and_ "cd.tag" .i64 (.reg "cd.bits") (c64 1),
          .icmp "cd.isOdd" .eq (.int .i64) (.reg "cd.tag") (c64 0)]
        term := .condBr (.reg "cd.isOdd") "cd.odd" "entry" } := by decide

theorem guardMutant_ne : guardMutant ≠ candidate := by decide

theorem bodyMutant_ne : bodyMutant ≠ candidate := by decide

theorem guardMutant_check : check slowFn true stepAdd guardMutant = some false := by decide +kernel

theorem bodyMutant_check : check slowFn true stepAdd bodyMutant = some false := by decide +kernel

/-- The guard mutant sends the tagged scalar `n = 1` to the slow sentinel, at every fuel `F + 10`. -/
theorem guardMutant_run (F : Nat) :
    execFn mod0 guardMutant [.ptr (BitVec.ofNat 64 (2 * 1 + 1)), .bits .i64 0#64] (F + 10)
        extOracle = .returned (some (.bits .i64 sentinel)) := rfl

/-- The body mutant returns the seed `0` for `n = 2`, at every fuel `F + 10`. -/
theorem bodyMutant_run (F : Nat) :
    execFn mod0 bodyMutant [.ptr (BitVec.ofNat 64 (2 * 2 + 1)), .bits .i64 0#64] (F + 10)
        extOracle = .returned (some (.bits .i64 0#64)) := rfl

/-- **Negative (guard).** -/
theorem guardMutant_not_refines : ¬ RefinesOn mod0 guardMutant stepAdd := by
  intro h
  obtain ⟨F, hF⟩ := h extOracle 1 0#64 (by decide)
  have h1 := hF (F + 10) (by omega)
  rw [guardMutant_run, witness_expected_n1] at h1
  exact absurd h1 (by decide)

/-- **Negative (body).** -/
theorem bodyMutant_not_refines : ¬ RefinesOn mod0 bodyMutant stepAdd := by
  intro h
  obtain ⟨F, hF⟩ := h extOracle 2 0#64 (by decide)
  have h1 := hF (F + 10) (by omega)
  rw [bodyMutant_run, witness_expected_n2] at h1
  exact absurd h1 (by decide)

end LeanNative.Countdown.Witness

#print axioms LeanNative.Countdown.Witness.refinesOn_of_check
#print axioms LeanNative.Countdown.Witness.mod0_init
#print axioms LeanNative.Countdown.Witness.witness_check
#print axioms LeanNative.Countdown.Witness.witness_generate
#print axioms LeanNative.Countdown.Witness.witness_refines
#print axioms LeanNative.Countdown.Witness.witness_run_n2
#print axioms LeanNative.Countdown.Witness.witness_expected_n2
#print axioms LeanNative.Countdown.Witness.witness_expected_n1
#print axioms LeanNative.Countdown.Witness.guardMutant_entry
#print axioms LeanNative.Countdown.Witness.guardMutant_ne
#print axioms LeanNative.Countdown.Witness.bodyMutant_ne
#print axioms LeanNative.Countdown.Witness.guardMutant_check
#print axioms LeanNative.Countdown.Witness.bodyMutant_check
#print axioms LeanNative.Countdown.Witness.guardMutant_run
#print axioms LeanNative.Countdown.Witness.bodyMutant_run
#print axioms LeanNative.Countdown.Witness.guardMutant_not_refines
#print axioms LeanNative.Countdown.Witness.bodyMutant_not_refines
