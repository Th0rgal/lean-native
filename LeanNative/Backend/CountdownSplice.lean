import LeanNative.Backend.CountdownTarget
import LeanNative.Backend.LLVMAst.PP

/-!
# Gate 0 countdown module splice (`LeanNative.CountdownSplice`)

Untrusted, pure, diagnostic module-level splice. Given the exact original hybrid `LLVMModule`, one
selected symbol, explicit eligibility and a supplied `WordExpr`, replace only the selected `LLVMFn`
in place with the `Countdown.generate` result. No symbol is added, no fallback helper is emitted,
and every other module component is kept exactly.

The candidate is accepted only if a structural check reconstructs the expected module from the
original and finds it structurally equal, and `Countdown.check` accepts the selected function.
Any failure returns the unchanged original module and an explicit refusal.

Binding of the step to the source and wellformedness of the slow body are external obligations.
Nothing here is activated, promoted, or a semantic certificate.
-/

namespace LeanNative.CountdownSplice

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown

/-- Why a module splice was refused. -/
inductive Refusal where
  | ineligible
  | duplicateSymbol
  | missingSymbol
  | template : Reject → Refusal
  | checkFailed
  deriving Repr, DecidableEq, Inhabited

/-- Functions, globals and externs share one symbol namespace. -/
def symbols (m : LLVMModule) : List GlobalSym :=
  m.fns.map (·.name) ++ m.globals.map (·.name) ++ m.externs.map (·.name)

def uniqueSymbols (m : LLVMModule) : Bool :=
  decide (symbols m).Nodup

def selected (m : LLVMModule) (sym : GlobalSym) : Option LLVMFn :=
  m.fns.find? (·.name == sym)

/-- In-place replacement. With unique symbols exactly one function is replaced. -/
def replaceFn (m : LLVMModule) (sym : GlobalSym) (fn : LLVMFn) : LLVMModule :=
  { m with fns := m.fns.map fun f => if f.name == sym then fn else f }

/-- Only the pinned Linux target is admitted. A caller may further restrict eligibility.
This layout has integral 64-bit pointers in address space zero. -/
def supportedTarget (m : LLVMModule) : Bool :=
  m.triple == "x86_64-unknown-linux-gnu" &&
    m.dataLayout == "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

/-- Structural check using the same generator: rebuild the expected module from the original and the candidate's selected
function, compare structurally, and check the selected function against the template. -/
def checkModule (m : LLVMModule) (sym : GlobalSym) (eligible : Bool) (step : WordExpr)
    (cand : LLVMModule) : Bool :=
  eligible && supportedTarget m && uniqueSymbols m &&
    match selected m sym, selected cand sym with
    | some slow, some fn =>
      check slow eligible step fn == some true && decide (cand = replaceFn m sym fn)
    | _, _ => false

def attempt (m : LLVMModule) (sym : GlobalSym) (eligible : Bool) (step : WordExpr) :
    Except Refusal LLVMModule :=
  if !eligible || !supportedTarget m then .error .ineligible
  else if !uniqueSymbols m then .error .duplicateSymbol
  else match selected m sym with
    | none => .error .missingSymbol
    | some slow =>
      match generate slow eligible step with
      | some (fn, none) =>
        let cand := replaceFn m sym fn
        if checkModule m sym eligible step cand then .ok cand else .error .checkFailed
      | some (_, some r) => .error (.template r)
      | none => .error .checkFailed

/-- On refusal the result is the unchanged original module. -/
def splice (m : LLVMModule) (sym : GlobalSym) (eligible : Bool) (step : WordExpr) :
    LLVMModule × Option Refusal :=
  match attempt m sym eligible step with
  | .ok cand => (cand, none)
  | .error r => (m, some r)

theorem splice_refusal {m out : LLVMModule} {sym : GlobalSym} {eligible : Bool}
    {step : WordExpr} {r : Refusal} (h : splice m sym eligible step = (out, some r)) : out = m := by
  unfold splice at h
  split at h <;> simp_all

/-- A refusal prints exactly the original module bytes. -/
theorem splice_refusal_bytes {m out : LLVMModule} {sym : GlobalSym} {eligible : Bool}
    {step : WordExpr} {r : Refusal} (h : splice m sym eligible step = (out, some r)) :
    (PP.ppModule out).toUTF8 = (PP.ppModule m).toUTF8 := by
  rw [splice_refusal h]

theorem attempt_ok_check {m cand : LLVMModule} {sym : GlobalSym} {eligible : Bool}
    {step : WordExpr} (h : attempt m sym eligible step = .ok cand) :
    checkModule m sym eligible step cand = true := by
  unfold attempt at h
  repeat (split at h <;> try simp at h)
  · subst h; assumption

/-- A passing structural check fixes the whole candidate module. -/
theorem checkModule_shape {m cand : LLVMModule} {sym : GlobalSym} {eligible : Bool}
    {step : WordExpr} (h : checkModule m sym eligible step cand = true) :
    eligible = true ∧ supportedTarget m = true ∧ uniqueSymbols m = true ∧ ∃ slow p seed,
      selected m sym = some slow ∧ slow.params = [p, seed] ∧
      cand = replaceFn m sym
        { slow with blocks := template p.name seed.name step ++ slow.blocks } := by
  unfold checkModule at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨he, ht⟩, hu⟩, h⟩ := h
  subst he
  refine ⟨rfl, ht, hu, ?_⟩
  split at h
  · rename_i slow fn hs _
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hc, hm⟩ := h
    obtain ⟨p, seed, hp, hfn⟩ := check_true_shape hc
    exact ⟨slow, p, seed, hs, hp, hfn ▸ hm⟩
  · simp at h

/-- Accepted shape: only the selected function changes; layout, triple, globals and externs are
kept exactly, and function order and names are preserved. -/
theorem splice_accept_shape {m out : LLVMModule} {sym : GlobalSym} {eligible : Bool}
    {step : WordExpr} (h : splice m sym eligible step = (out, none)) :
    eligible = true ∧ supportedTarget m = true ∧ uniqueSymbols m = true ∧
    out.dataLayout = m.dataLayout ∧ out.triple = m.triple ∧
    out.globals = m.globals ∧ out.externs = m.externs ∧
    out.fns.map (·.name) = m.fns.map (·.name) ∧
    ∃ slow p seed, selected m sym = some slow ∧ slow.params = [p, seed] ∧
      out = replaceFn m sym
        { slow with blocks := template p.name seed.name step ++ slow.blocks } := by
  unfold splice at h
  split at h
  · rename_i cand hc
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨he, ht, hu, slow, p, seed, hs, hp, rfl⟩ := checkModule_shape (attempt_ok_check hc)
    have hname : slow.name = sym := by
      have := List.find?_some hs
      simpa using this
    refine ⟨he, ht, hu, rfl, rfl, rfl, rfl, ?_, slow, p, seed, hs, hp, rfl⟩
    simp only [replaceFn, List.map_map]
    apply List.map_congr_left
    intro f _
    by_cases hf : f.name = sym <;> simp [hf, hname]
  · simp at h

end LeanNative.CountdownSplice
