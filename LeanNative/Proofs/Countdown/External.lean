import LeanNative.Backend.CountdownRuntime
import LeanNative.Backend.LLVMAst.Eval

namespace LeanNative.Countdown.Runtime

open LeanNative.IR LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- Checked wrappers cannot be shadowed by internal functions. -/
theorem external_only {src : LNIR0.Module} {m : LLVMModule} (hc : check src m = true)
    {sym : GlobalSym} (hs : sym ∈ required.map LLVMExtern.name) :
    m.fns.find? (fun f => f.name == sym) = none := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
  have ok := List.all_eq_true.mp hc e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  exact List.find?_eq_none.mpr (List.any_eq_false.mp ok.1.1.1.2)

private theorem ordinary {sym : GlobalSym} (hs : sym ∈ required.map LLVMExtern.name)
    (args : List LLVMVal) :
    (sym == "llvm.trap") = false ∧ intrinsicResult sym args = none := by
  simp [required] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The actual evaluator consults the oracle for each registered wrapper at
positive fuel. No claim is made here about the oracle implementation. -/
theorem wrapper_call {src : LNIR0.Module} {m : LLVMModule} (hc : check src m = true)
    {sym : GlobalSym} (hs : sym ∈ required.map LLVMExtern.name)
    (fuel : Nat) (st : ExecState) (dst : Option RegName) (ty : LLVMType)
    (args : List LLVMVal) (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult) :
    runCallWith m (fuel + 1) st dst .ccc ty sym args oracle =
      match oracle sym args st.mem with
      | none => .inl (.ub "unmodeled external call")
      | some er =>
        let next := {st with mem := er.mem}
        match dst with
        | none => .inr next
        | some d =>
          match er.dst with
          | some v => .inr (bindReg next d v)
          | none => if ty == .void then .inr next else .inl (.ub "unmodeled external call") := by
  obtain ⟨ht, hi⟩ := ordinary hs args
  rw [runCallWith]
  simp only [ht, Bool.false_eq_true, ↓reduceIte, hi, external_only hc hs]
  cases oracle sym args st.mem <;> rfl

end LeanNative.Countdown.Runtime

#print axioms LeanNative.Countdown.Runtime.wrapper_call
