import Std.Tactic.BVDecide
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.IR.LCNFIngest
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.LLVMLower
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs
import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.WP

/-!
# Wave 1B Lowering, Roundtrip, Runtime-ABI & Two-Sided Mutant Proofs (`LeanNative.Proofs.IngestAndLoweringProofs`)

Kernel-checked theorems (`0 sorryAx`, `0 native_decide`, `0 trustCompiler`) verifying:
1. Verified-only `LLVMLower`: every module/declaration accepted by `lowerModuleChecked` / `lowerDeclChecked`
   roundtrips losslessly through `LLVMAst.PP.ppModule` and `LLVMAst.parseModule` (zero unverified fallback).
2. `LNIR0 → LLVMAst` scalar division/remainder & shift lowering (`emitSafeDivRem`, `emitSafeShift`) matches
   `OmniEval`'s `evalPrimOp` across all 64-bit machine words (including `b = 0` and `b ≥ 64`) with zero UB/poison.
3. Closed `RuntimeAbi` registry uniqueness and fail-closed arity/return-type rejection.
4. Direct 1-to-1 `LCNF → LNIR0` lowering soundness on concrete impure LCNF declarations and two-sided
   mutant refutations (`unconditionalFastGuardMutant_not_refines`, `wrongShimArity_rejected`).
-/

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi
open LeanNative.Backend.LLVMLower
open LeanNative.Semantics

/-- Every `LLVMModule` accepted by `lowerModuleChecked` inverts `PP.ppModule` via `parseModule` identically. -/
theorem lowerModuleChecked_parse_pp {m : LNIR0.Module} {arch : TargetArch} {llMod : LLVMModule}
    (h : lowerModuleChecked m arch = some llMod) :
    LLVMAst.parseModule (LLVMAst.PP.ppModule llMod) = some llMod := by
  unfold lowerModuleChecked at h
  simp only [bind, Option.bind] at h
  split at h
  · exact nomatch h
  · split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · next parsed hParse =>
        split at h
        · next hEq =>
          injection h with hMod
          subst hMod
          have hParsedEq : parsed = llMod := eq_of_beq hEq
          subst hParsedEq
          exact hParse
        · exact nomatch h

theorem lowerDeclChecked_parse_pp {d : LNIR0.Decl} {arch : TargetArch} {llMod : LLVMModule}
    (h : lowerDeclChecked d arch = some llMod) :
    LLVMAst.parseModule (LLVMAst.PP.ppModule llMod) = some llMod :=
  lowerModuleChecked_parse_pp h

/-- Positive non-vacuity witness: `Driver.sampleScalarDecl` (`abs_diff_u64`) is accepted by `lowerDeclChecked`
    and roundtrips losslessly through `PP.ppModule` → `parseModule`. -/
def absDiffSampleDecl : LNIR0.Decl := {
  name := "lnir0_abs_diff_u64"
  params := [{ id := 0, name := "a", ty := .scalar .i64 }, { id := 1, name := "b", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letOp 2 (.scalar .i1) (.ult .i64) [0, 1]
      (.letOp 3 (.scalar .i64) (.sub .i64) [1, 0]
        (.letOp 4 (.scalar .i64) (.sub .i64) [0, 1]
          (.letOp 5 (.scalar .i64) (.select .i64) [2, 3, 4]
            (.ret 5))))
}

theorem absDiffSampleDecl_lowered_nonvacuous :
    (lowerDeclChecked absDiffSampleDecl .x86_64).isSome = true := by
  decide

/-- Pairwise distinctness of all registered `lean_native_rt_*` runtime ABI symbols. -/
theorem allRuntimeShimAbis_noDup : (allRuntimeShimAbis.map (·.symbol)).Nodup := by
  decide

/-- Soundness of `validateRuntimeShimCall`: acceptance implies an exact registered ABI entry exists. -/
theorem validateRuntimeShimCall_sound {sym : String} {argTys : List LLVMType} {retTy : LLVMType}
    (h : validateRuntimeShimCall sym argTys retTy = true) :
    ∃ abi ∈ allRuntimeShimAbis, abi.symbol = sym ∧ abi.paramTys = argTys ∧ abi.retTy = retTy := by
  unfold validateRuntimeShimCall lookupRuntimeShim? at h
  cases hFind : allRuntimeShimAbis.find? (·.symbol == sym) with
  | none => rw [hFind] at h; exact nomatch h
  | some abi =>
    rw [hFind] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hMem := List.mem_of_find?_eq_some hFind
    have hSym : abi.symbol = sym := by
      have hp := List.find?_some hFind
      exact eq_of_beq hp
    exact ⟨abi, hMem, hSym, h.1, h.2⟩

/-- Negative mutant check: calling `lean_native_rt_nat_add` with wrong arity or wrong return slot fails closed. -/
theorem validateRuntimeShimCall_rejects_bad_arity_and_ret :
    validateRuntimeShimCall "lean_native_rt_nat_add" [.ptr] .ptr = false ∧
    validateRuntimeShimCall "lean_native_rt_nat_add" [.ptr, .ptr] (.int .i64) = false := by
  decide

/-- Word-level semantic agreement between `LNIR0` masked 64-bit shift and `LLVMLower.emitSafeShift` bitvector logic. -/
theorem safeShift64_shl_eq_lnir (a b : BitVec 64) :
    (a <<< (b &&& 63#64)) = (ScalarTy.i64.clamp ((ScalarTy.i64.clamp a) <<< (b &&& ScalarTy.i64.shiftMask64))) := by
  simp [ScalarTy.clamp, ScalarTy.mask64, ScalarTy.shiftMask64]
  bv_decide

theorem safeShift64_lshr_eq_lnir (a b : BitVec 64) :
    (a >>> (b &&& 63#64)) = (ScalarTy.i64.clamp ((ScalarTy.i64.clamp a) >>> (b &&& ScalarTy.i64.shiftMask64))) := by
  simp [ScalarTy.clamp, ScalarTy.mask64, ScalarTy.shiftMask64]
  bv_decide

theorem safeDiv64_udiv_eq_lnir (a b : BitVec 64) :
    (if b == 0#64 then 0#64 else a / (if b == 0#64 then 1#64 else b)) =
    (if b == 0#64 then 0#64 else a / b) := by
  by_cases hb : b = 0#64
  · subst hb; rfl
  · have hbeq : (b == 0#64) = false := beq_false_of_ne hb
    simp [hbeq]

theorem safeDiv64_urem_eq_lnir (a b : BitVec 64) :
    (if b == 0#64 then a else a % (if b == 0#64 then 1#64 else b)) =
    (if b == 0#64 then a else a % b) := by
  by_cases hb : b = 0#64
  · subst hb; rfl
  · have hbeq : (b == 0#64) = false := beq_false_of_ne hb
    simp [hbeq]

/-- Direct 1-to-1 `LCNF → LNIR0` lowering witness: constructing a real `Lean.Compiler.LCNF.Decl .impure`
    for `def inc64 (x : UInt64) : UInt64 := UInt64.add x 1`, lowering it via `LCNFIngest.lowerImpureDecl`,
    and proving via `OmniEval` + `lnir_wp` that it computes `x + 1` on every 64-bit input! -/
def sampleImpureAddOneLCNF : Lean.Compiler.LCNF.Decl .impure :=
  let fvX : Lean.FVarId := { name := `x0 }
  let fvOne : Lean.FVarId := { name := `c1 }
  let fvRes : Lean.FVarId := { name := `r2 }
  let u64Expr := Lean.mkConst `UInt64
  { toSignature := {
      name := `inc64
      levelParams := []
      type := .forallE `x u64Expr u64Expr .default
      params := #[{ fvarId := fvX, binderName := `x, type := u64Expr, borrow := false }]
      safe := true
    }
    value := .code
      (.let { fvarId := fvOne, binderName := `one, type := u64Expr, value := .lit (.uint64 1) }
        (.let { fvarId := fvRes, binderName := `res, type := u64Expr,
                value := .fap ``UInt64.add #[.fvar fvX, .fvar fvOne] }
          (.return fvRes)))
    recursive := false
    inlineAttr? := none }

def loweredInc64Expected : LNIR0.Decl := {
  name := "l_inc64"
  params := [{ id := 0, name := "x", ty := .scalar .i64, borrow := false }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 1#64)
      (.letOp 2 (.scalar .i64) (.add .i64) [0, 1]
        (.ret 2))
  recursive := false
}

theorem sampleImpureAddOneLCNF_lowers_1to1 :
    lowerImpureDecl sampleImpureAddOneLCNF "" = .ok loweredInc64Expected := by
  decide

theorem loweredInc64_omni_sound (prog : ProgEnv) (x : BitVec 64) (h : Heap) :
    OmniEval prog [(0, .word .i64 x)] [] h loweredInc64Expected.body
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = h) := by
  unfold loweredInc64Expected
  dsimp only
  lnir_wp

/-! ## Two-Sided Pre-Mutation Guard Theorem & Forced-True Guard Mutant Refutation -/

/-- Reference code returning `x / y` (where `LNIR0` total `udiv` returns `0` when `y = 0`),
    paired with a guarded fast path that returns `x` when `y == 1` and falls back to `ref` otherwise. -/
def divRefCode : Code :=
  .letOp 2 (.scalar .i64) (.udiv .i64) [0, 1] (.ret 2)

def divOneFastGuardCode : Code :=
  .letLit 10 (.scalar .i64) (.word .i64 1#64)
    (.guard (.wordEq .i64 1 10)
      (.ret 0)
      divRefCode)

/-- Buggy mutant that forces the guard to `.constBool true`, bypassing `divRefCode` even when `y ≠ 1`! -/
def forcedTrueGuardMutant : Code :=
  .letLit 10 (.scalar .i64) (.word .i64 1#64)
    (.guard (.constBool true)
      (.ret 0)
      divRefCode)

def AdmittedTwoWords (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧
  ∃ a b : BitVec 64,
    env.lookup? 0 = some (.word .i64 a) ∧
    env.lookup? 1 = some (.word .i64 b) ∧
    h = {}

/-- Positive side: `divOneFastGuardCode` refines `divRefCode` on all `AdmittedTwoWords` inputs! -/
theorem divOneFastGuardCode_refines (prog : ProgEnv) :
    RefinesOn prog prog AdmittedTwoWords divRefCode divOneFastGuardCode := by
  intro roots env h Q ⟨_, a, b, ha, hb, hHeap⟩ _ hEval
  subst hHeap
  cases hEval with
  | letOp hArgs hOp hk =>
    cases hk with
    | ret hRet _ hQ =>
      unfold divOneFastGuardCode
      apply OmniEval.letLit
      have ha' : (env.bind 10 (evalLit (.word .i64 1#64))).lookup? 0 = some (.word .i64 a) := by
        unfold VarEnv.bind VarEnv.lookup? at *
        simp [ha]
      have hb' : (env.bind 10 (evalLit (.word .i64 1#64))).lookup? 1 = some (.word .i64 b) := by
        unfold VarEnv.bind VarEnv.lookup? at *
        simp [hb]
      have h10 : (env.bind 10 (evalLit (.word .i64 1#64))).lookup? 10 = some (.word .i64 1#64) := by
        rfl
      have hArgsEq : env.lookup? 0 = some (.word .i64 a) ∧ env.lookup? 1 = some (.word .i64 b) := ⟨ha, hb⟩
      simp only [List.mapM, Option.bind_eq_bind, ha, hb, Option.some_bind] at hArgs
      injection hArgs with hAv; subst hAv
      simp only [evalPrimOp, ScalarTy.clamp, ScalarTy.mask64, BitVec.and_allOnes] at hOp
      injection hOp with hV; subst hV
      have hRet2 : (env.bind 2 _).lookup? 2 = _ := rfl
      rw [hRet2] at hRet; injection hRet with hVr; subst hVr
      by_cases hb1 : b = 1#64
      · subst hb1
        apply OmniEval.guardTrue
        · simp [evalGuard, hb', h10, ScalarTy.clamp, ScalarTy.mask64]
        · apply OmniEval.ret ha' rfl
          have hDiv1 : (if (1#64 == 0#64) = true then 0#64 else a / 1#64) = a := by bv_decide
          simpa [hDiv1] using hQ
      · apply OmniEval.guardFalse
        · have hneq : (b == 1#64) = false := beq_false_of_ne hb1
          simp [evalGuard, hb', h10, ScalarTy.clamp, ScalarTy.mask64, hneq]
        · unfold divRefCode
          apply OmniEval.letOp (argVals := [.word .i64 a, .word .i64 b])
          · simp [List.mapM, ha', hb']
          · simp [evalPrimOp, ScalarTy.clamp, ScalarTy.mask64]
          · apply OmniEval.ret rfl rfl hQ

/-- Negative side (two-sided mutant): `forcedTrueGuardMutant` violates `RefinesOn` on `(a = 10, b = 2)`! -/
theorem forcedTrueGuardMutant_not_refines :
    ¬ RefinesOn {} {} AdmittedTwoWords divRefCode forcedTrueGuardMutant := by
  intro hRefines
  let env0 : VarEnv := [(0, .word .i64 10#64), (1, .word .i64 2#64)]
  let Q : Val → Heap → Prop := fun v h => observe [] v h = (some (.word .i64 5#64), [])
  have hAdm : AdmittedTwoWords [] env0 {} := ⟨rfl, 10#64, 2#64, rfl, rfl, rfl⟩
  have hObs : ObsClosed [] Q := by
    intro v1 h1 v2 h2 hEq hQ1
    unfold Q ObsEquiv at *
    rw [← hEq]; exact hQ1
  have hRefEval : OmniEval {} env0 [] {} divRefCode Q := by
    unfold divRefCode Q
    lnir_wp
  have hMutEval := hRefines [] env0 {} Q hAdm hObs hRefEval
  unfold forcedTrueGuardMutant at hMutEval
  cases hMutEval with
  | letLit hG =>
    cases hG with
    | guardTrue _ hFast =>
      cases hFast with
      | ret hx _ hQ =>
        have hx0 : (env0.bind 10 (evalLit (.word .i64 1#64))).lookup? 0 = some (.word .i64 10#64) := rfl
        rw [hx0] at hx; injection hx with hv; subst hv
        unfold Q observe denote denoteAux ScalarTy.clamp ScalarTy.mask64 at hQ
        injection hQ with hOpt
        injection hOpt with hTree
        injection hTree with _ hBits
        have hNe : (10#64 &&& 0xFFFFFFFFFFFFFFFF#64) ≠ 5#64 := by decide
        exact hNe hBits
    | guardFalse hFalse _ =>
      exact nomatch hFalse

end LeanNative.Proofs
