import LeanNative.Proofs.Countdown.Composition
import LeanNative.Proofs.Countdown.Witness
import LeanNative.Tests.CountdownSourceProof

/-!
The selected scalar path uses the word expression from the source proof. The
original function is a sentinel, so this example makes no claim about heap inputs.
-/
namespace LeanNative.Countdown.Composition.Tests

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.CountdownSplice
open LeanNative.Countdown.SourceProof.Tests

def original : LLVMModule :=
  { triple := "x86_64-unknown-linux-gnu"
    dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
    fns := [Witness.slowFn] }

def output (e : WordExpr) : LLVMModule := (splice original "f" true e).1

theorem accepted : splice original "f" true candidate = (output candidate, none) := by
  decide +kernel

theorem selected_source :
    ∃ fn, selected (output candidate) "f" = some fn ∧
      ∀ (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult)
        (n k : Nat) (seed : UInt64), n < 2 ^ 63 →
        execFn (output candidate) fn [.ptr (BitVec.ofNat 64 (2 * n + 1)), .bits .i64 seed.toBitVec]
          (2 * n + 4 + k) oracle =
          .returned (some (.bits .i64 (countdown n seed).toBitVec)) :=
  splice_exec_source accepted verified {} [] (by decide +kernel)

/-- Execute the selected function on the same input as the wrong-step witness. -/
theorem selected_result :
    (selected (output candidate) "f").map (fun fn =>
      execFn (output candidate) fn [.ptr 3#64, .bits .i64 1#64] 6 (fun _ _ _ => none)) =
      some (.returned (some (.bits .i64 33#64))) ∧ countdown 1 1 = 33 := by decide +kernel

private def caller : ExecState :=
  { regs := [("dst", .bits .i64 0), ("live", .ptr 42)]
    globals := [("global", 16)]
    mem := { cells := [(16, .init 42)] } }

private def internalResult (fuel : Nat) (cc : CallingConv) : ExecOutcome ⊕ ExecState :=
  runCallWith (output candidate) fuel caller (some "dst") cc (.int .i64)
    "f" [.ptr 3#64, .bits .i64 1#64] (fun _ _ _ => none)

-- Compare the complete caller frame. Distinguish exhausted fuel from dispatch UB.
theorem internal_result :
    internalResult 6 .ccc = .inr (bindReg caller "dst" (.bits .i64 33#64)) ∧
    internalResult 5 .ccc = .inl .outOfFuel ∧
    internalResult 6 .fastcc = .inl (.ub "calling convention mismatch") := by
  decide +kernel

-- The structural splice also admits an addition step. On input (1, 1)
-- that function returns 1 while the source returns 33.
theorem wrong_step_accepted :
    splice original "f" true Witness.stepAdd = (output Witness.stepAdd, none) := by
  decide +kernel

theorem wrong_step_result :
    selected (output Witness.stepAdd) "f" = some Witness.candidate ∧
    execFn (output Witness.stepAdd) Witness.candidate [.ptr 3#64, .bits .i64 1#64]
      6 (fun _ _ _ => none) = .returned (some (.bits .i64 1#64)) ∧
    countdown 1 1 = 33 := by decide +kernel

theorem wrong_step_not_source :
    ¬ ∀ n a, countdown n a = srcFold (Bridge.wordStep Witness.stepAdd) n a := by
  intro h
  exact (by decide +kernel : countdown 1 1 ≠ srcFold (Bridge.wordStep Witness.stepAdd) 1 1) (h 1 1)

end LeanNative.Countdown.Composition.Tests
