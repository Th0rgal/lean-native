import LeanNative.Proofs.Lowering.LowerValue

/-!
# Track B: fail-closed fragment entry point, the `imm` counterexample, and a non-vacuity witness

`lowerModuleChecked` is frozen and also accepts object code, which lowers to `lean_native_rt_*`
calls. `lowerModuleFrag` is the fail-closed entry point for the verified path. It runs
`lowerModuleChecked` only on modules that pass the checked fragment test `lfModule`. Wiring it
into the driver is proposed in the Spec Brief (#149).

* `lowerModuleFrag_rejects`: modules outside the fragment are rejected.
* `lower_sim_needs_frag`: the fragment restriction is necessary. In `immModule`, a boxed literal is
  computed and dropped and a scalar is returned. `lowerModuleChecked` accepts it, but its lowering
  calls `lean_native_rt_box`, which is `ub "unmodeled external call"` under the frozen
  `extOracle`. So no simulation claim can hold for it.
* `witness_*`: a real two-declaration fragment module with a guard, a call, and scalar `cases`. It
  lowers, and its LLVM run returns the value `OmniEval` computes.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Proofs.Passes.ModRefines


/-- Fail-closed lowering for the verified path. -/
def lowerModuleFrag (m : Module) : Option LLVMModule :=
  if lfModule m then lowerModuleChecked m else none

theorem lowerModuleFrag_rejects {m : Module} (h : lfModule m = false) : lowerModuleFrag m = none := by
  simp [lowerModuleFrag, h]

theorem lowerModuleFrag_accepts {m : Module} (h : lfModule m = true) :
    lowerModuleFrag m = lowerModuleChecked m := by
  simp [lowerModuleFrag, h]

/-- Spec Brief #149, Change 1: the fail-closed entry point rejects every module outside the fragment. -/
theorem lowerModuleVerified_rejects {m : Module} {a : TargetArch} (h : lfModule m = false) :
    lowerModuleVerified m a = none := by
  simp [lowerModuleVerified, h]

theorem lowerModuleVerified_accepts {m : Module} {a : TargetArch} (h : lfModule m = true) :
    lowerModuleVerified m a = lowerModuleChecked m a := by
  simp [lowerModuleVerified, h]

/-- The proof-side `lowerModuleFrag` is the default-target `lowerModuleVerified`. -/
theorem lowerModuleFrag_eq_verified (m : Module) : lowerModuleFrag m = lowerModuleVerified m := rfl

/-! ## `imm` counterexample: shim calls are `ub` -/

/-- `f () : i8 := x := imm 0; y := 5; ret y`. -/
def immDecl : Decl where
  name := "f"
  params := []
  retTy := .scalar .i8
  body := .letLit 0 .obj (.imm 0) (.letLit 1 (.scalar .i8) (.word .i8 5) (.ret 1))

def immModule : Module := { moduleName := "imm_cex", decls := [immDecl] }

def immLL : LLVMModule := (lowerModuleChecked immModule).getD default

def immFn : LLVMFn := immLL.fns.headD default

set_option maxRecDepth 32768 in
theorem imm_lowers : lowerModuleChecked immModule = some immLL := by rfl

theorem imm_not_frag : lfModule immModule = false := by decide

set_option maxRecDepth 32768 in
theorem imm_fn : immLL.fns.find? (·.name == immDecl.name) = some immFn := by rfl

set_option maxRecDepth 32768 in
theorem imm_exec (fuel : Nat) : execFn immLL immFn [] (fuel + 1) = .ub "unmodeled external call" := by
  rfl

set_option maxRecDepth 32768 in
/-- **The fragment restriction is necessary.** `lowerModuleChecked` accepts `immModule` and
    `OmniEval` returns `5`, but the lowered code never returns at any fuel. -/
theorem lower_sim_needs_frag (ext : ExtOracle) : ¬ LowerSimClaim ext immModule immLL := by
  intro hc
  have hE : OmniEval (progOf ext immModule) [] [] {} immDecl.body (fun v _ => v = .word .i8 5#64) :=
    OmniEval.letLit (OmniEval.letLit (OmniEval.ret (v := .word .i8 5#64) rfl rfl rfl))
  obtain ⟨fuel, lv, v, h', hx, -, -⟩ := hc immDecl immFn [] [] [] {} _ rfl imm_fn trivial rfl hE
  cases fuel with
  | zero => cases hx
  | succ k => rw [imm_exec k] at hx; cases hx

/-! ## Non-vacuity witness -/

/-- `g (a b : i64) : i64 := c := a + b; ret c`. -/
def witG : Decl where
  name := "g"
  params := [{ id := 0, name := "a", ty := .scalar .i64 }, { id := 1, name := "b", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .letOp 2 (.scalar .i64) (.add .i64) [0, 1] (.ret 2)

/-- `f (x : i64) : i64 := guard (x ≠ 0) (y := g x x; cases y [6 ↦ ret y] (default ↦ ret 7)) (ret x)`. -/
def witF : Decl where
  name := "f"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .guard (.nonZero .i64 0)
      (.call 1 (.scalar .i64) "g" [0, 0]
        (.cases 1 [.litAlt (.word .i64 6) (.ret 1)] (some (.letLit 2 (.scalar .i64) (.word .i64 7) (.ret 2)))))
      (.ret 0)

def witModule : Module := { moduleName := "witness", decls := [witG, witF] }

def witLL : LLVMModule := (lowerModuleChecked witModule).getD default

def witFnF : LLVMFn := (witLL.fns.drop 1).headD default

theorem witness_frag : lfModule witModule = true := by decide

set_option maxRecDepth 32768 in
theorem witness_lowers : lowerModuleFrag witModule = some witLL := by
  rw [lowerModuleFrag_accepts witness_frag]; rfl

set_option maxRecDepth 32768 in
theorem witness_fn : witLL.fns.find? (·.name == witF.name) = some witFnF := by rfl

/-- `OmniEval`: `f 3` calls `g 3 3 = 6` and takes the `6` arm. -/
theorem witness_omni (ext : ExtOracle) :
    OmniEval (progOf ext witModule) (VarEnv.bind [] 0 (.word .i64 3#64)) [] {} witF.body
      (fun v _ => v = .word .i64 6#64) := by
  refine OmniEval.guardTrue (by rfl) ?_
  refine OmniEval.callInternal (d := witG) (argVals := [.word .i64 3#64, .word .i64 3#64])
    (Qmid := fun v _ => v = .word .i64 6#64) rfl rfl rfl ?_ ?_
  · exact OmniEval.letOp (argVals := [.word .i64 3#64, .word .i64 3#64]) rfl rfl
      (OmniEval.ret (v := .word .i64 6#64) rfl rfl rfl)
  · intro v hm hv; subst hv
    exact OmniEval.cases rfl (by rfl) (OmniEval.ret (v := .word .i64 6#64) rfl rfl rfl)

set_option maxRecDepth 32768 in
/-- LLVM: the lowered `f` on `i64 3` returns `i64 6`. -/
theorem witness_exec : execFn witLL witFnF [.bits .i64 3] 16 = .returned (some (.bits .i64 6)) := by rfl

/-- The two runs agree under `ValLL`. -/
theorem witness_agrees :
    ValLL witF.retTy (.word .i64 6#64) (.bits .i64 6) ∧ ArgsLL witF.params [.word .i64 3#64] [.bits .i64 3] ∧
      ArgsNorm [.word .i64 3#64] := by
  refine ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, trivial⟩, ?_⟩
  intro v hv; simp at hv; subst hv; rfl

end LeanNative.Proofs.Lowering.LowerSim
