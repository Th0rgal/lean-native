import LeanNative.Backend.VeIRValidator

/-!
# VeIR and LLVM register agreement for i64 instruction sequences

`sequence_agrees` lifts agreement on defined live inputs through register-only
unflagged addition and XOR. Registers outside the live list are unconstrained.
Shadowing exercises evaluator lookup semantics. LLVM SSA validity is outside scope.
-/

namespace LeanNative.Proofs.VeIRBridge

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.VeIRValidator

def Agree (live : List RegName) (env : VeIREnv) (st : ExecState) : Prop :=
  ∀ r ∈ live, ∃ v : BitVec 64,
    lookupVeIR? env r = some (.bits .i64 v) ∧
    lookupReg st r = some (.bits .i64 v)

/-- Check reads before extending the list. Repeated names are intentional. -/
def Bound : List RegName → List LLVMInstr → List RegName → Prop
  | live, [], out => out = live
  | live, i :: tail, out =>
    ∃ d x y : RegName,
      (i = .add d .none .i64 (.reg x) (.reg y) ∨
       i = .xor d .i64 (.reg x) (.reg y)) ∧
      x ∈ live ∧ y ∈ live ∧ Bound (d :: live) tail out

private theorem find_other (env : VeIREnv) (d r : RegName) (h : r ≠ d) :
    (env.filter (·.1 != d)).find? (·.1 == r) = env.find? (·.1 == r) := by
  induction env with
  | nil => rfl
  | cons p tail ih =>
    rw [List.filter_cons]
    by_cases hk : p.1 = d
    · have drop : (p.1 != d) = false := by simp [hk]
      have miss := beq_false_of_ne (show p.1 ≠ r from fun e => h (e.symm.trans hk))
      simp only [drop, List.find?_cons, miss, Bool.false_eq_true, ↓reduceIte, ih]
    · have keep : (p.1 != d) = true := by simp [bne, beq_false_of_ne hk]
      simp only [keep, ↓reduceIte, List.find?_cons, ih]

private theorem lookup_other (env : VeIREnv) (d r : RegName) (v : VeIRWord)
    (h : r ≠ d) : lookupVeIR? (bindVeIR env d v) r = lookupVeIR? env r := by
  unfold lookupVeIR? bindVeIR
  rw [List.find?_cons]
  simp only [beq_false_of_ne (Ne.symm h), find_other env d r h]

private theorem agree_bind {live : List RegName} {env : VeIREnv} {st : ExecState}
    (h : Agree live env st) (d : RegName) (v : BitVec 64) :
    Agree (d :: live) (bindVeIR env d (.bits .i64 v)) (bindReg st d (.bits .i64 v)) := by
  intro r hr
  by_cases he : r = d
  · subst r
    exact ⟨v, by simp [lookupVeIR?, bindVeIR], by simp [lookupReg, bindReg]⟩
  · obtain ⟨w, hw, hs⟩ := h r ((List.mem_cons.mp hr).resolve_left he)
    refine ⟨w, (lookup_other env d r _ he).trans hw, ?_⟩
    simpa [lookupReg, bindReg, List.lookup, beq_false_of_ne he] using hs

private theorem clamp64 (v : BitVec 64) : clampWidth .i64 v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

variable (call : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
  List LLVMVal → ExecOutcome ⊕ ExecState)

private theorem step {live : List RegName} {env : VeIREnv} {st : ExecState}
    {i : LLVMInstr} {d x y : RegName} (h : Agree live env st)
    (hx : x ∈ live) (hy : y ∈ live)
    (hi : i = .add d .none .i64 (.reg x) (.reg y) ∨
          i = .xor d .i64 (.reg x) (.reg y)) :
    ∃ v : BitVec 64,
      stepVeIRInstr env i = some (bindVeIR env d (.bits .i64 v)) ∧
      stepInstrBy call st i = .inr (bindReg st d (.bits .i64 v)) := by
  obtain ⟨a, va, sa⟩ := h x hx
  obtain ⟨b, vb, sb⟩ := h y hy
  rcases hi with rfl | rfl
  · refine ⟨a + b, ?_, ?_⟩
    · simp [stepVeIRInstr, evalVeIROperand, va, vb, clamp64, IntWidth.bits]
    · simp only [stepInstrBy, evalOperand, sa, sb, Option.getD_some]
      rfl
  · refine ⟨a ^^^ b, ?_, ?_⟩
    · simp [stepVeIRInstr, evalVeIROperand, va, vb, clamp64, IntWidth.bits]
    · simp only [stepInstrBy, evalOperand, sa, sb, Option.getD_some]
      rfl

/-- Only the register list may change, for any call handler. -/
theorem sequence_agrees {code : List LLVMInstr} {live out : List RegName}
    {env : VeIREnv} {st : ExecState} (ok : Bound live code out) (h : Agree live env st) :
    ∃ env' st', evalVeIRInstrs env code = some env' ∧
      execInstrsBy call st code = .inr st' ∧ Agree out env' st' ∧
      st'.globals = st.globals ∧ st'.mem = st.mem ∧ st'.prevBlock = st.prevBlock := by
  induction code generalizing live env st with
  | nil =>
    rw [Bound] at ok
    subst out
    exact ⟨env, st, rfl, rfl, h, rfl, rfl, rfl⟩
  | cons i tail ih =>
    rw [Bound] at ok
    obtain ⟨d, x, y, hi, hx, hy, rest⟩ := ok
    obtain ⟨v, hv, hs⟩ := step call h hx hy hi
    obtain ⟨env', st', ev, ex, ha, hg, hm, hp⟩ :=
      ih (live := d :: live) (env := bindVeIR env d (.bits .i64 v))
        (st := bindReg st d (.bits .i64 v)) rest (agree_bind h d v)
    refine ⟨env', st', ?_, ?_, ha, hg, hm, hp⟩
    · rw [evalVeIRInstrs, hv]
      exact ev
    · rw [execInstrsBy, hs]
      exact ex

/-- x starts at 3, doubles to 6, then XOR with y = 1 gives 7. -/
theorem shadowing :
    let env : VeIREnv := [("x", .bits .i64 3), ("y", .bits .i64 1)]
    let st : ExecState := { regs := [("x", .bits .i64 3), ("y", .bits .i64 1)] }
    let code : List LLVMInstr :=
      [.add "x" .none .i64 (.reg "x") (.reg "x"), .xor "x" .i64 (.reg "x") (.reg "y")]
    Bound ["x", "y"] code ["x", "x", "x", "y"] ∧
    ∃ env' st', evalVeIRInstrs env code = some env' ∧
      execInstrsBy call st code = .inr st' ∧
      lookupVeIR? env' "x" = some (.bits .i64 7) ∧
      lookupReg st' "x" = some (.bits .i64 7) ∧
      Agree ["x", "x", "x", "y"] env' st' := by
  intro env st code
  have ok : Bound ["x", "y"] code ["x", "x", "x", "y"] := by
    simp only [code, Bound]
    refine ⟨"x", "x", "x", Or.inl rfl, by simp, by simp, ?_⟩
    exact ⟨"x", "x", "y", Or.inr rfl, by simp, by simp, rfl⟩
  have h : Agree ["x", "y"] env st := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
  obtain ⟨env', st', ev, ex, ha, _⟩ := sequence_agrees call ok h
  have value : (evalVeIRInstrs env code).bind (fun e => lookupVeIR? e "x") =
      some (.bits .i64 7) := by rfl
  rw [ev] at value
  obtain ⟨v, hv, hs⟩ := ha "x" (by simp)
  have eq : v = 7 := by
    have same : some (VeIRWord.bits .i64 v) = some (.bits .i64 7) := hv.symm.trans value
    simpa using same
  subst v
  exact ⟨ok, env', st', ev, ex, hv, hs, ha⟩

/-- Writing y cannot satisfy the read of y in that same instruction. -/
theorem missing_reg (out : List RegName) :
    ¬ Bound ["x"] [.xor "y" .i64 (.reg "x") (.reg "y")] out ∧
    evalVeIRInstrs [("x", .bits .i64 3)] [.xor "y" .i64 (.reg "x") (.reg "y")] = none := by
  refine ⟨?_, rfl⟩
  intro ok
  rw [Bound] at ok
  obtain ⟨d, x, y, hi, _, hy, _⟩ := ok
  rcases hi with e | e
  · cases e
  · cases e
    exact (by decide : "y" ∉ (["x"] : List RegName)) hy

/-- Both evaluators distinguish the fresh sum from a stale input at the XOR. -/
theorem stale_read :
    let env : VeIREnv := [("x", .bits .i64 3), ("y", .bits .i64 1)]
    let st : ExecState := { regs := [("x", .bits .i64 3), ("y", .bits .i64 1)] }
    let observe (src : RegName) : Option VeIRWord × Option LLVMVal :=
      let code : List LLVMInstr :=
        [.add "t" .none .i64 (.reg "x") (.reg "x"), .xor "z" .i64 (.reg src) (.reg "y")]
      let veir := (evalVeIRInstrs env code).bind (fun e => lookupVeIR? e "z")
      let llvm := (execInstrsBy call st code).elim (fun _ => none) (fun s => lookupReg s "z")
      (veir, llvm)
    observe "t" = (some (.bits .i64 7), some (.bits .i64 7)) ∧
    observe "x" = (some (.bits .i64 2), some (.bits .i64 2)) := by
  intro env st observe
  exact ⟨rfl, rfl⟩

end LeanNative.Proofs.VeIRBridge
