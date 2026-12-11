import LeanNative.Proofs.Lowering.LowerReject

/-!
# Track B: the parametric oracle (Spec Brief #149, Change 2) is effective

`imm_exec` shows that under the default `extOracle` the lowered `imm` example is UB at the
`lean_native_rt_box` call. Under an oracle that models that one shim (returning some pointer, memory
unchanged), the same lowered function runs to the value `OmniEval` gives, `5 : i8`. This assumes
nothing about `runtime/*.c`. It only witnesses that `execFn … oracle` threads the oracle through
external calls.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- A model of the single shim `lean_native_rt_box`: some non-null pointer, memory unchanged. -/
def boxOracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult :=
  fun f _ m => if f == "lean_native_rt_box" then some { dst := some (.ptr 1), mem := m } else none

set_option maxRecDepth 32768 in
theorem imm_exec_oracle (fuel : Nat) :
    execFn immLL immFn [] (fuel + 1) boxOracle = .returned (some (.bits .i8 5#8)) := by
  rfl

end LeanNative.Proofs.Lowering.LowerSim
