import LeanNative.Backend.CountdownTarget
import LeanNative.Backend.LLVMAst.Eval

namespace LeanNative.Countdown.Entry

open LeanNative.Backend.LLVMAst
open LeanNative.Backend.TargetIR

/-!
The generated entry guard is `ptrtoint` / `and 1` / `icmp ne 0` / `condbr`.
For an accepted candidate, the first block branches on the original pointer's low bit.
The evaluator result assumes a defined pointer. The Lean runtime representation of Nat
and the interpretation of the successor blocks are separate obligations.
-/

abbrev RunCall :=
  ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal →
    ExecOutcome ⊕ ExecState

def one : BitVec 64 := 1

def zero : BitVec 64 := 0

def masked (p : BitVec 64) : BitVec 64 :=
  p &&& one

def oddBit (tag : BitVec 64) : BitVec 1 :=
  if tag != zero then 1 else 0

def entryBody (ptr : RegName) : List LLVMInstr :=
  [ .ptrtoint "cd.bits" 0 (.reg ptr) .i64
  , .and_ "cd.tag" .i64 (.reg "cd.bits") (.constInt .i64 one)
  , .icmp "cd.isOdd" .ne (.int .i64) (.reg "cd.tag") (.constInt .i64 zero) ]

def entryBlock (ptr : RegName) : LLVMBlock :=
  { label := "cd.entry"
    body := entryBody ptr
    term := .condBr (.reg "cd.isOdd") "cd.odd" "entry" }

/-- The entry proof uses the very first block of the emitted template. -/
theorem template_entry (ptr seed : RegName) (step : WordExpr) :
    (template ptr seed step).head? = some (entryBlock ptr) := by
  rfl

def afterEntry (st : ExecState) (p : BitVec 64) : ExecState :=
  bindReg (bindReg (bindReg st "cd.bits" (.bits .i64 p)) "cd.tag" (.bits .i64 (masked p)))
    "cd.isOdd" (.bits .i1 (oddBit (masked p)))

private theorem lookup_head (r : RegName) (v : LLVMVal) (rest : List (RegName × LLVMVal)) :
    List.lookup r ((r, v) :: rest) = some v := by
  simp [List.lookup]

private theorem false_eq_true_iff : (false = true) ↔ False := by
  decide

private theorem trunc64 (p : BitVec 64) : p.truncate IntWidth.i64.bits = p := by
  show p.truncate 64 = p
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt p.isLt]

private theorem step_ptr (R : RunCall) (st : ExecState) (ptr : RegName) (p : BitVec 64)
    (h : evalOperand st (.reg ptr) = .ptr p) :
    stepInstrBy R st (.ptrtoint "cd.bits" 0 (.reg ptr) .i64) =
      Sum.inr (bindReg st "cd.bits" (.bits .i64 p)) := by
  simp only [stepInstrBy, h, bindReg, trunc64]

private theorem step_and (R : RunCall) (st : ExecState) (p : BitVec 64) :
    stepInstrBy R (bindReg st "cd.bits" (.bits .i64 p))
      (.and_ "cd.tag" .i64 (.reg "cd.bits") (.constInt .i64 one)) =
      Sum.inr (bindReg (bindReg st "cd.bits" (.bits .i64 p)) "cd.tag" (.bits .i64 (masked p))) := by
  simp only [stepInstrBy, binResult, evalOperand, lookupReg, bindReg, flagsOverflow, one, masked,
    lookup_head, Option.getD, dite_eq_left, false_eq_true_iff, ite_false]
  exact congrArg Sum.inr (congrArg (bindReg (bindReg st "cd.bits" (.bits .i64 p)) "cd.tag") rfl)

private theorem step_icmp (R : RunCall) (st : ExecState) (tag : BitVec 64) :
    stepInstrBy R (bindReg st "cd.tag" (.bits .i64 tag))
      (.icmp "cd.isOdd" .ne (.int .i64) (.reg "cd.tag") (.constInt .i64 zero)) =
      Sum.inr (bindReg (bindReg st "cd.tag" (.bits .i64 tag)) "cd.isOdd"
        (.bits .i1 (oddBit tag))) := by
  simp only [stepInstrBy, evalOperand, lookupReg, bindReg, icmpEval, oddBit, zero, lookup_head,
    Option.getD, dite_eq_left]
  exact congrArg Sum.inr (congrArg (bindReg (bindReg st "cd.tag" (.bits .i64 tag)) "cd.isOdd") rfl)

private theorem cons_inr (R : RunCall) (st st' : ExecState) (ins : LLVMInstr) (rest : List LLVMInstr)
    (h : stepInstrBy R st ins = Sum.inr st') :
    execInstrsBy R st (ins :: rest) = execInstrsBy R st' rest := by
  show (match stepInstrBy R st ins with
        | Sum.inl out => Sum.inl out
        | Sum.inr st2 => execInstrsBy R st2 rest) = _
  rw [h]

private theorem nil_exec (R : RunCall) (st : ExecState) :
    execInstrsBy R st [] = Sum.inr st := by
  show (match ([] : List LLVMInstr) with | [] => Sum.inr st | ins :: rest => Sum.inr st) = _
  rfl

theorem entryBody_exec (R : RunCall) (st : ExecState) (ptr : RegName) (p : BitVec 64)
    (h : evalOperand st (.reg ptr) = .ptr p) :
    execInstrsBy R st (entryBody ptr) = Sum.inr (afterEntry st p) := by
  unfold entryBody afterEntry
  rw [cons_inr R st _ _ _ (step_ptr R st ptr p h)]
  rw [cons_inr R _ _ _ _ (step_and R st p)]
  rw [cons_inr R _ _ _ _ (step_icmp R _ (masked p))]
  exact nil_exec _ _

private theorem and_one_toNat (p : BitVec 64) : (masked p).toNat = p.toNat % 2 := by
  simp only [masked, one]
  rw [BitVec.toNat_and]
  change p.toNat &&& (BitVec.ofNat 64 1).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod]

private theorem masked_eq_mod (p : BitVec 64) :
    masked p = BitVec.ofNat 64 (p.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_one_toNat, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 < 2 ^ 64))).symm

private theorem one_lsb0 : (1 : BitVec 64).getLsbD 0 = true := by
  decide

private theorem bit0_and (p : BitVec 64) : (masked p).getLsbD 0 = p.getLsbD 0 := by
  simp only [masked, one, BitVec.getLsbD_and, one_lsb0, Bool.and_true]

private theorem get_is_mod (p : BitVec 64) : p.getLsbD 0 = (p.toNat % 2 == 1) := by
  rw [← bit0_and, masked_eq_mod]
  have hmod : p.toNat % 2 = 0 ∨ p.toNat % 2 = 1 := by
    have : p.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

theorem oddBit_low (p : BitVec 64) :
    oddBit (masked p) = if p.getLsbD 0 then 1 else 0 := by
  rw [masked_eq_mod, get_is_mod]
  have hmod : p.toNat % 2 = 0 ∨ p.toNat % 2 = 1 := by
    have : p.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rcases hmod with h0 | h1
  · simp [oddBit, zero, h0]
  · simp [oddBit, zero, h1]

theorem entry_guard_lowBit (R : RunCall) (st : ExecState) (ptr : RegName) (p : BitVec 64)
    (h : evalOperand st (.reg ptr) = .ptr p) :
    ∃ st', execInstrsBy R st (entryBody ptr) = Sum.inr st' ∧
      st'.mem = st.mem ∧
      lookupReg st' "cd.isOdd" = some (.bits .i1 (if p.getLsbD 0 then 1 else 0)) := by
  refine ⟨afterEntry st p, entryBody_exec R st ptr p h, rfl, ?_⟩
  simp [lookupReg, bindReg, afterEntry, oddBit_low]
  rfl

def positivePtr : BitVec 64 := 1

def evenPtr : BitVec 64 := 2

theorem positive_lowBit : oddBit (masked positivePtr) = 1 := by
  decide

theorem even_lowBit : oddBit (masked evenPtr) = 0 := by
  decide

def positiveState : ExecState :=
  { regs := [("p", .ptr positivePtr)] }

def evenState : ExecState :=
  { regs := [("p", .ptr evenPtr)] }

private theorem positive_operand :
    evalOperand positiveState (.reg "p") = .ptr positivePtr := by
  simp [positiveState, evalOperand, lookupReg]

private theorem even_operand :
    evalOperand evenState (.reg "p") = .ptr evenPtr := by
  simp [evenState, evalOperand, lookupReg]

theorem positive_case (R : RunCall) :
    ∃ st', execInstrsBy R positiveState (entryBody "p") = Sum.inr st' ∧
      lookupReg st' "cd.isOdd" = some (.bits .i1 (1 : BitVec 1)) ∧
      st'.mem = positiveState.mem := by
  have h := entry_guard_lowBit R positiveState "p" positivePtr positive_operand
  have hbit : positivePtr.getLsbD 0 = true := by decide
  rcases h with ⟨st', hexec, hmem, hreg⟩
  refine ⟨st', hexec, ?_, hmem⟩
  rw [hbit] at hreg
  exact hreg

theorem even_case (R : RunCall) :
    ∃ st', execInstrsBy R evenState (entryBody "p") = Sum.inr st' ∧
      lookupReg st' "cd.isOdd" = some (.bits .i1 (0 : BitVec IntWidth.i1.bits)) ∧
      st'.mem = evenState.mem := by
  have h := entry_guard_lowBit R evenState "p" evenPtr even_operand
  have hbit : evenPtr.getLsbD 0 = false := by decide
  rcases h with ⟨st', hexec, hmem, hreg⟩
  rw [hbit] at hreg
  exact ⟨st', hexec, hreg, hmem⟩

/-- The selected entry is the checked block, with the original first parameter.
    Its branch condition is exactly bit zero, and no memory is changed. -/
theorem checked_entry {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ ptr seed, slow.params = [ptr, seed] ∧
      candidate.blocks.head? = some (entryBlock ptr.name) ∧
      ∀ (R : RunCall) (st : ExecState) (p : BitVec 64),
        evalOperand st (.reg ptr.name) = .ptr p →
        ∃ st', execInstrsBy R st (entryBlock ptr.name).body = .inr st' ∧
          st'.mem = st.mem ∧
          lookupReg st' "cd.isOdd" = some (.bits .i1 (if p.getLsbD 0 then 1 else 0)) := by
  obtain ⟨ptr, seed, hp, hc⟩ := check_true_shape h
  refine ⟨ptr, seed, hp, ?_, ?_⟩
  · rw [hc]
    rfl
  · intro R st p hptr
    exact entry_guard_lowBit R st ptr.name p hptr

end LeanNative.Countdown.Entry

#print axioms LeanNative.Countdown.Entry.entryBody_exec
#print axioms LeanNative.Countdown.Entry.oddBit_low
#print axioms LeanNative.Countdown.Entry.entry_guard_lowBit
#print axioms LeanNative.Countdown.Entry.positive_case
#print axioms LeanNative.Countdown.Entry.even_case

#print axioms LeanNative.Countdown.Entry.checked_entry
