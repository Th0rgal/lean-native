import LeanNative
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs
import LeanNative.Proofs.Continuity.EmitContinuity

/-!
# `LLVMAst.PP.ppModuleFast` Accumulator-Fusion Witnesses (`LeanNative.Tests.PPFusionTests`)

Two-sided verification for `TASK-G8-002` (`LN-G8-02`):

1. **Positive witnesses**: on committed `WellFormed` fixtures the fused printer
   `ppModuleFast` emits text byte-identical to the reference `PP.ppModule`
   (`ppModuleFast m == PP.ppModule m`) and still roundtrips
   (`parseModule (ppModuleFast m) == some m`). The `@[csimp]` equation
   `ppModule_eq_fast : PP.ppModule = ppModuleFast` is registered, so the
   compiled `PP.ppModule` is the fused pass.
2. **Negative mutant refutation (separator)**: a mutant fused printer that omits
   the newline separator between functions is rejected by `parseModule`
   (`parseModule (mutantPP m) != some m`).
3. **Negative mutant refutation (non-vacuity of `WellFormed`)**: an ill-formed
   module (`checkWellFormed badMod = false`, `¬ WellFormed badMod`) does not
   roundtrip (`parseModule (PP.ppModule badMod) != some badMod`), so the
   `WellFormed` premise of `ppModule_roundtrip` / `ppModuleFast_roundtrip` is not
   vacuous.
-/

namespace LeanNative.Tests.PPFusionTests

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMAst.PP
open LeanNative.Proofs.Continuity

/-! ## Committed `WellFormed` fixtures -/

/-- A `WellFormed` module exercising header strings, globals (external, constant
aggregate `zeroinitializer`, initialised scalar), extern declarations with `zeroext`,
and functions with parameters, phi nodes, arithmetic, memory, call, and terminators. -/
def richModule : LLVMModule :=
  { dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
    triple := "x86_64-unknown-linux-gnu"
    globals :=
      [ { name := "g_counter", ty := .int .i64, linkage := .internal
          init := some (.constInt .i64 0#64), align := 8 }
      , { name := "g_table", ty := .structFields false (.cons (.int .i32) (.cons (.ptr 0) .nil))
          linkage := .private_, isConstant := true
          init := some .constZero
          align := 16 }
      , { name := "g_ext", ty := .int .i64 } ]
    externs :=
      [ { name := "ext_memcpy", retTy := .ptr 0
          paramTys := [.ptr 0, .ptr 0, .int .i64]
          retExtAttr := some .zeroext
          paramExtAttrs := [some .zeroext, none, none] }
      , { name := "ext_void", retTy := .void, paramTys := [] } ]
    fns :=
      [ { name := "sum_to_n", retTy := .int .i64
          params := [{ name := "n", ty := .int .i64 }]
          blocks :=
            [ { label := "entry"
                phis :=
                  [ { dst := "i", ty := .int .i64
                      incomings := [(.constInt .i64 0#64, "entry"), (.reg "i_next", "body")] }
                  , { dst := "acc", ty := .int .i64
                      incomings := [(.constInt .i64 0#64, "entry"), (.reg "acc_next", "body")] } ]
                term := .condBr (.reg "cond") "body" "exit" }
            , { label := "body"
                body :=
                  [ .icmp "cond" .slt (.int .i64) (.reg "i") (.reg "n")
                  , .add "acc_next" .none .i64 (.reg "acc") (.reg "i")
                  , .add "i_next" .nsw .i64 (.reg "i") (.constInt .i64 1#64)
                  , .alloca "slot" (.int .i64) 8
                  , .store false (.int .i64) (.reg "acc_next") (.reg "slot") 8
                  , .load "back" false (.int .i64) (.reg "slot") 8 ]
                term := .br "entry" }
            , { label := "exit"
                term := .ret (some (.int .i64, .reg "acc")) } ] }
      , { name := "entry_point", retTy := .int .i32
          params := [{ name := "v", ty := .int .i32, attrs := [.zeroext] }]
          blocks :=
            [ { label := "entry"
                body :=
                  [ .zext "wide" .i32 (.reg "v") .i64
                  , .call (some "r") (.int .i64) "sum_to_n" [(.int .i64, .reg "wide")]
                  , .trunc "out" .i64 (.reg "r") .i32 ]
                term := .ret (some (.int .i32, .reg "out")) } ] } ] }

/-- A `WellFormed` module obtained from the real `LNIR0` loop lowering path
(`lowerDeclChecked` on the `jp` + `jmp` + `cases` `sumLoopLNIR0` shape), the
same lowering `lean-native` uses before printing. -/
def sumLoopLNIR0 : LeanNative.IR.LNIR0.Decl :=
  { name := "lnir0_sum_to_n"
    params := [{ id := 0, name := "n", ty := .scalar .i64 }]
    retTy := .scalar .i64
    body :=
      .letLit 1 (.scalar .i64) (.word .i64 0#64)
        (.letLit 2 (.scalar .i64) (.word .i64 1#64)
          (.guard (.nonZero .i64 0)
            (.jp 0 [{ id := 10, name := "i", ty := .scalar .i64 }
                   , { id := 11, name := "acc", ty := .scalar .i64 }]
              (.letOp 12 (.scalar .i1) (.ult .i64) [10, 0]
                (.cases 12
                  [ .litAlt (.word .i1 1#64)
                      (.letOp 13 (.scalar .i64) (.add .i64) [11, 10]
                        (.letOp 14 (.scalar .i64) (.add .i64) [10, 2]
                          (.jmp 0 [14, 13]))) ]
                  (some (.ret 11))))
              (.jmp 0 [1, 1]))
            (.ret 1))) }

def loweredModule : LLVMModule :=
  (LeanNative.Backend.LLVMLower.lowerDeclChecked sumLoopLNIR0 .x86_64).getD {}

#guard LeanNative.Backend.LLVMLower.lowerDeclChecked sumLoopLNIR0 .x86_64 |>.isSome

-- `LeanNative.Proofs.Continuity.checkWellFormed`-accepted fixtures (`richModule` and the lowered loop).
#guard LeanNative.Proofs.Continuity.checkWellFormed richModule = true
#guard LeanNative.Proofs.Continuity.checkWellFormed loweredModule = true

private theorem richModule_wf : WellFormed richModule :=
  LeanNative.Proofs.Continuity.wellFormed_of_check (by decide +kernel)

private theorem loweredModule_wf : WellFormed loweredModule :=
  LeanNative.Proofs.Continuity.wellFormed_of_check (by decide +kernel)

/-! ## Witness 1: exact text equality with the shipped printer + roundtrip -/

#guard ppModuleFast richModule == PP.ppModule richModule
#guard parseModule (ppModuleFast richModule) == some richModule

#guard ppModuleFast loweredModule == PP.ppModule loweredModule
#guard parseModule (ppModuleFast loweredModule) == some loweredModule

/-- Positive witness as a theorem: the fused printer emits the reference text
and roundtrips on both committed `WellFormed` fixtures. -/
theorem ppFusion_positive_witness :
    ppModuleFast richModule = PP.ppModule richModule ∧
    parseModule (ppModuleFast richModule) = some richModule ∧
    ppModuleFast loweredModule = PP.ppModule loweredModule ∧
    parseModule (ppModuleFast loweredModule) = some loweredModule := by
  refine ⟨ppModuleFast_eq richModule, ?_, ppModuleFast_eq loweredModule, ?_⟩
  · exact ppModuleFast_roundtrip richModule richModule_wf
  · exact ppModuleFast_roundtrip loweredModule loweredModule_wf

/-! ## Witness 2: mutant printer omitting a separator is rejected -/

/-- Mutant fused printer: joins functions with `""` instead of `"\n"`, i.e. the
separator between two `define` blocks is omitted. -/
def mutantPP (m : LLVMModule) : String :=
  let s := "target datalayout = \"" ++ m.dataLayout ++ "\"" ++ "\n" ++
    "target triple = \"" ++ m.triple ++ "\""
  let s := List.foldl (fun a g => a ++ "\n" ++ PP.ppGlobal g) s m.globals
  List.foldl (fun a e => a ++ "\n" ++ PP.ppExtern e) s m.externs
    |> fun s => List.foldl (fun a fn => a ++ PP.ppFn fn) s m.fns

#guard mutantPP richModule != PP.ppModule richModule
#guard parseModule (mutantPP richModule) != some richModule

/-- The mutant only differs in the inter-function separator on `richModule`, yet
`parseModule` fails to recover it: a token without its separator is rejected. -/
theorem ppFusion_separator_mutant_rejected :
    mutantPP richModule ≠ PP.ppModule richModule ∧
    parseModule (mutantPP richModule) ≠ some richModule := by
  constructor
  · decide +kernel
  · decide +kernel

/-! ## Witness 3: ill-formed module is not covered by the theorem (non-vacuity) -/

/-- An ill-formed module: the instruction destination register `"bad reg"` carries a
space, so `ValidIdent` fails and `checkWellFormed` is `false`. -/
def badModule : LLVMModule :=
  { fns :=
      [ { name := "broken", retTy := .int .i64, params := []
          blocks :=
            [ { label := "entry"
                body := [.add "bad reg" .none .i64 (.constInt .i64 1#64) (.constInt .i64 2#64)]
                term := .ret (some (.int .i64, .reg "bad reg")) } ] } ] }

#guard LeanNative.Proofs.Continuity.checkWellFormed badModule = false
#guard parseModule (PP.ppModule badModule) != some badModule

/-- `badModule` is not `WellFormed`, and the reference printer does not
roundtrip it, so the `WellFormed` premise is load-bearing. -/
theorem ppFusion_badModule_not_wellFormed :
    LeanNative.Proofs.Continuity.checkWellFormed badModule = false := by
  decide +kernel

theorem ppFusion_badModule_roundtrip_fails :
    parseModule (PP.ppModule badModule) ≠ some badModule := by
  decide +kernel

/-! ## `@[csimp]` registration and pure-kernel axiom check -/

open Lean Elab Command in
run_cmd do
  let fused := ``LeanNative.Backend.LLVMAst.ppModuleFast
  let csimpDecl := ``LeanNative.Backend.LLVMAst.ppModule_eq_fast
  let env ← getEnv
  unless env.contains fused do
    throwError "[PPFusionTests] missing fused printer `ppModuleFast`"
  unless env.contains csimpDecl do
    throwError "[PPFusionTests] missing `@[csimp]` equation `ppModule_eq_fast`"
  for thm in [``LeanNative.Backend.LLVMAst.ppModuleFast_eq,
              ``LeanNative.Backend.LLVMAst.ppModule_eq_fast,
              ``LeanNative.Backend.LLVMAst.ppModuleFast_roundtrip,
              ``LeanNative.Backend.LLVMAst.ppModuleFast_eq_ppModule] do
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[PPFusionTests] {thm} depends on non-pure axiom {ax}"
  logInfo "[PPFusionTests] OK: ppModuleFast text equality, roundtrip, separator & ill-formed mutants verified"

end LeanNative.Tests.PPFusionTests
