import LeanNative.Proofs.Lowering.LowerCallMod
import LeanNative.Proofs.Lowering.LowerReject

/-!
Non-vacuity of `lower_sim_call_closed`: a two-declaration module in which `f`
calls `g` internally passes the decidable `callModOK` check, so the closed call
theorem applies to it with no call hypothesis.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Proofs.Passes.ModRefines

/-- `f (x : i64) : i64 := y := g x x; ret y` (with `g` from `witG`). -/
def callWitF : Decl where
  name := "f"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .call 1 (.scalar .i64) "g" [0, 0] (.ret 1)

def callWitModule : Module := { moduleName := "callwit", decls := [witG, callWitF] }

def callWitLL : LLVMModule := (lowerModuleChecked callWitModule).getD default

theorem callWit_frag : lfModule callWitModule = true := by decide

set_option maxRecDepth 32768 in
theorem callWit_lowers : lowerModuleFrag callWitModule = some callWitLL := by
  rw [lowerModuleFrag_accepts callWit_frag]; rfl

set_option maxRecDepth 32768 in
theorem callWit_callModOK : callModOK callWitModule = true := by decide

/-- The closed call theorem, instantiated on the witness module. -/
theorem callWit_call_closed (ext : ExtOracle) :
    ∀ d fn vals args env h Q, callWitModule.decls.find? (·.name == d.name) = some d →
      callWitLL.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args → ArgsNorm vals →
      bindParamList d.params vals [] = some env → OmniEval (progOf ext callWitModule) env [] h d.body Q →
      ∀ k, 4097 * (topo callWitModule).length + 4096 ≤ k → ∃ lv v ty,
        execFn callWitLL fn args (k + 1) = .returned (some lv) ∧
        Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy :=
  lower_sim_call_closed ext callWit_callModOK callWit_lowers

end LeanNative.Proofs.Lowering.LowerSim
