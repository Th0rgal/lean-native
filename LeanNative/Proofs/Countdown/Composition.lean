import LeanNative.Backend.CountdownSplice
import LeanNative.Proofs.Countdown.Bridge
import LeanNative.Proofs.Countdown.Function

/-!
# Countdown splice composition (`LeanNative.Countdown.Composition`)

Given source equality and successful global initialization, the selected function of an
accepted splice computes the source result on tagged scalar inputs. `splice` returning
`(out, none)` is exactly `attempt` succeeding, and `attempt_ok_check` plus `checkModule`
recover `check slow true step fn = some true` for the selected function of `out`.
`Function.checked_execFn_odd` then runs that function, and `Bridge.srcFold_wordStep`
rewrites the countdown fold into the source fold at `Bridge.wordStep step`.
-/

namespace LeanNative.Countdown.Composition

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown (srcFold)
open LeanNative.CountdownSplice (splice selected checkModule)
open LeanNative.Countdown.Bridge (wordStep srcFold_wordStep)

/-- The selected output passed the function check against the selected input. -/
theorem splice_ok_accepted {m out : LLVMModule} {sym : GlobalSym} {eligible : Bool}
    {step : WordExpr} (h : CountdownSplice.splice m sym eligible step = (out, none)) :
    eligible = true ∧ ∃ slow fn,
      CountdownSplice.selected m sym = some slow ∧
      CountdownSplice.selected out sym = some fn ∧ Countdown.check slow true step fn = some true := by
  unfold CountdownSplice.splice at h
  split at h
  · rename_i cand hc
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hcm := CountdownSplice.attempt_ok_check hc
    unfold CountdownSplice.checkModule at hcm
    simp only [Bool.and_eq_true] at hcm
    obtain ⟨⟨⟨he, _⟩, _⟩, hm⟩ := hcm
    subst he
    split at hm
    · rename_i slow fn hs hs2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      obtain ⟨hc, -⟩ := hm
      exact ⟨rfl, slow, fn, hs, hs2, hc⟩
    · simp at hm
  · simp at h

theorem splice_exec_source {m out : LLVMModule} {sym : GlobalSym} {eligible : Bool}
    {step : WordExpr} {f : Nat → UInt64 → UInt64}
    (h : splice m sym eligible step = (out, none))
    (hf : ∀ n a, f n a = srcFold (wordStep step) n a)
    (mem : ByteMem) (globals : List (GlobalSym × BitVec 64))
    (hg : initGlobals out = some (mem, globals)) :
    ∃ fn, selected out sym = some fn ∧
      ∀ (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult)
        (n k : Nat) (seed : UInt64), n < 2 ^ 63 →
        execFn out fn [.ptr (BitVec.ofNat 64 (2 * n + 1)), .bits .i64 seed.toBitVec]
          (2 * n + 4 + k) oracle =
          .returned (some (.bits .i64 (f n seed).toBitVec)) := by
  obtain ⟨_, slow, fn, _, hsel, hcheck⟩ := splice_ok_accepted h
  refine ⟨fn, hsel, ?_⟩
  intro oracle n k seed hn
  have hrun := Function.checked_execFn_odd hcheck hg oracle n k hn seed.toBitVec
  rw [← srcFold_wordStep step n seed, ← hf n seed] at hrun
  exact hrun

end LeanNative.Countdown.Composition

#print axioms LeanNative.Countdown.Composition.splice_ok_accepted
#print axioms LeanNative.Countdown.Composition.splice_exec_source
