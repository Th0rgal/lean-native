import LeanNative.Backend.LLVM
import LeanNative.Backend.LLVMAst.ModuleRoundtripProofs
import LeanNative.Proofs.LLVMLowerProofs
import LeanNative.Proofs.MutantSuite

/-!
# Phase 5 Lane 4 Specification (`LeanNative.Spec.Lane4`)

Plain idiomatic Lean 4 formal contracts for Lane 4 (Verified LLVM Lowering,
Typed-AST Unification, and Closed Runtime-ABI Validation), with zero external
spec-framework dependencies, zero `sorryAx`, zero `native_decide`, and zero new
Lean `axiom`s:

* **Spec Card L4-1 (`lowerDecl_sound`)**: Forward semantic simulation from
  `LeanNative.Semantics.evalCode` to `LeanNative.Backend.LLVMAst.execFn` for
  every pure call-free, heap-free scalar/CFG `LNIRDecl` accepted by
  `LLVMLower.lowerDeclChecked`, preserving `ValRel` and `HeapRel` (zero dead
  hypotheses).
* **Spec Card L4-2 (`ppModule_roundtrip`)**: Exact pretty-printer/parser
  roundtrip `∀ m, LLVMAst.WellFormed m → LLVMAst.parseModule (LLVMAst.PP.ppModule m) = some m`,
  witnessed non-vacuously on `absDiffDecl` (`lowerDecl_absDiff_roundtrip`).
* **Spec Card L4-3 (`emitDeclLLVM_eq_ppModule_of_lowerDeclChecked`,
  `parseModule_emitDeclLLVM_of_lowerDeclChecked`)**: Verified-first
  production single-declaration dispatch in `Backend.emitDeclLLVM` — whenever
  `d.retainedFacts = []` and `LLVMLower.lowerDeclChecked d = some m`,
  `Backend.emitDeclLLVM d` emits `LLVMAst.PP.ppModule m` identically (100%
  covered by `lowerDecl_sound` and `ppModule_roundtrip` with zero unverified
  retained-fact flags); declarations with non-empty `retainedFacts` or outside
  `LLVMLower` explicitly fall back to the unverified `LLVM.emitDeclLLVMLegacyAst`
  emitter (`emitDeclLLVM_eq_legacyAst_of_fallback`).
* **Closed Runtime-ABI Contract (`runtimeAbiSpec_allRuntimeShimAbis`,
  `validateRuntimeShimCall_sound`, `validateRuntimeShimCall_rejects_wrong_arity`,
  `validateRuntimeShimCall_rejects_bad_retSlot`)**: Non-vacuous well-formedness,
  uniqueness, top-7 fallback registration, and fail-closed arity/return-slot
  rejection over `Backend.allRuntimeShimAbis` and `validateRuntimeShimCall`.
-/

namespace LeanNative.Spec.Lane4

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Backend
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Proofs

/-! ## Closed Runtime ABI Contract & Validator Specification -/

/-- Closed runtime ABI contract over a `RuntimeShimAbi` table (no Lean `axiom`s):
    pairwise-distinct LNIR symbols, non-empty C/LNIR names, compatible canonical LNIR
    return slot types, and registration of all seven top `con-leche` fallback shims. -/
def RuntimeAbiSpec (tbl : List RuntimeShimAbi) : Prop :=
  allUniqueStrings (tbl.map (·.shim)) = true ∧
  (∀ s ∈ tbl, s.shim ≠ "" ∧ s.llvmCallee ≠ "" ∧
    runtimeShimRetSlotOk (canonicalRetSlotTy s.sig.ret) s.sig.ret = true) ∧
  (tbl.any (·.llvmCallee == "lean_native_rt_nat_dec_eq") = true) ∧
  (tbl.any (·.llvmCallee == "lean_native_rt_array_get_size") = true) ∧
  (tbl.any (·.llvmCallee == "lean_native_rt_array_uget_borrowed") = true) ∧
  (tbl.any (·.llvmCallee == "lean_native_rt_nat_add") = true) ∧
  (tbl.any (·.llvmCallee == "lean_native_rt_array_to_list") = true) ∧
  (tbl.any (·.llvmCallee == "lean_native_rt_mk_empty_array_with_capacity") = true) ∧
  (tbl.any (·.llvmCallee == "lean_native_rt_nat_dec_le") = true)

/-- The production `Backend.allRuntimeShimAbis` registry satisfies `RuntimeAbiSpec`. -/
theorem runtimeAbiSpec_allRuntimeShimAbis :
    RuntimeAbiSpec Backend.allRuntimeShimAbis := by
  refine ⟨allRuntimeShimAbis_noDup, allRuntimeShimAbis_wellFormed, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Exact characterization of the live backend runtime-shim call validator:
    `validateRuntimeShimCall` accepts iff the shim is registered for `arch` with exact
    argument count and compatible LNIR return slot type. -/
theorem validateRuntimeShimCall_sound (arch : TargetArch) (fn : String)
    (arity : Nat) (retTy : LNIRType) :
    validateRuntimeShimCall arch fn arity retTy = true ↔
      ∃ abi, lookupRuntimeShimAbi? arch fn = some abi ∧
        abi.sig.args.length = arity ∧
        runtimeShimRetSlotOk retTy abi.sig.ret = true := by
  unfold validateRuntimeShimCall
  cases hlu : lookupRuntimeShimAbi? arch fn with
  | none =>
    simp
  | some abi =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left']

/-- Fail-closed arity rejection: any mismatch between call arity and `abi.sig.args.length`
    is rejected (`= false`) by `validateRuntimeShimCall`. -/
theorem validateRuntimeShimCall_rejects_wrong_arity (arch : TargetArch) (fn : String)
    (abi : RuntimeShimAbi) (arity : Nat) (retTy : LNIRType)
    (hlu : lookupRuntimeShimAbi? arch fn = some abi)
    (hne : arity ≠ abi.sig.args.length) :
    validateRuntimeShimCall arch fn arity retTy = false := by
  unfold validateRuntimeShimCall
  rw [hlu]
  have hbeq : (abi.sig.args.length == arity) = false := by
    rw [beq_eq_false_iff_ne]
    exact Ne.symm hne
  simp [hbeq]

/-- Fail-closed return-slot rejection: any incompatible LNIR return slot type is rejected
    (`= false`) by `validateRuntimeShimCall`. -/
theorem validateRuntimeShimCall_rejects_bad_retSlot (arch : TargetArch) (fn : String)
    (abi : RuntimeShimAbi) (arity : Nat) (retTy : LNIRType)
    (hlu : lookupRuntimeShimAbi? arch fn = some abi)
    (hbad : runtimeShimRetSlotOk retTy abi.sig.ret = false) :
    validateRuntimeShimCall arch fn arity retTy = false := by
  unfold validateRuntimeShimCall
  simp [hlu, hbad]

/-! ## Value/Heap Refinement & Heap Preservation on the Lowerable Fragment -/

/-- Value refinement relation between LNIR `Val` and `LLVMAst.LLVMVal` (`i64` word encoding). -/
def ValRel (v : Val) (lv : LLVMVal) : Prop :=
  ∃ w : BitVec 64, encodeScalarVal v = some w ∧ lv = .bits .i64 w

/-- Heap refinement relation between LNIR `HeapState` and `LLVMAst.ByteMem`
    for the verified pure scalar/CFG lowering fragment. -/
def HeapRel (h : HeapState) (mem : ByteMem) : Prop :=
  h = HeapState.empty ∧ mem = {}

/-- Any `LNIRCode` accepted by `LLVMLower.lowerCode` executes purely over the scalar
    environment and leaves the LNIR heap state unchanged. -/
theorem evalCode_lowerCode_preserves_heap
    (body : LNIRCode) (Γ : ScalarTyEnv) (lbl : BlockLabel) (exitCont : Option BlockLabel)
    (kTmp kBlk : Nat) (rc : CodeLowerRes) (env : VarEnv) (h hOut : HeapState) (retVal : Val)
    (hLow : lowerCode Γ lbl exitCont body kTmp kBlk = some rc)
    (hEval : evalCode 2 env h body = .ok (retVal, hOut)) :
    hOut = h := by
  induction body generalizing Γ lbl exitCont kTmp kBlk rc env h with
  | letBind dst declTy rhs k ih =>
    cases rhs with
    | scalar se =>
      dsimp [lowerCode] at hLow
      cases hse : lowerScalarExpr Γ se kTmp with
      | none => simp [hse] at hLow
      | some rse =>
        simp only [hse, Option.bind] at hLow
        by_cases hty : sameScalarTy rse.ty declTy = true
        · simp only [hty, ↓reduceIte] at hLow
          cases hk : lowerCode (Γ.bind dst rse.ty) lbl exitCont k rse.nextTmp kBlk with
          | none => simp [hk] at hLow
          | some rk =>
            dsimp [evalCode, evalExpr] at hEval
            cases he : evalScalarExpr env se with
            | error _ => simp [he] at hEval
            | ok v =>
              simp only [he] at hEval
              exact ih (Γ.bind dst rse.ty) lbl exitCont rse.nextTmp kBlk rk (env.bind dst v) h hk hEval
        · simp [hty] at hLow
    | constU256 _ | mulDivDown _ _ _ | mulDivUp _ _ _ | storageLoad _ _ | storageStore _ _ _
    | mkTuple _ | projTuple _ _ | allocCtor _ _ _ | ctorGetObj _ _ | ctorGetScalar _ _ _
    | isExclusive _ | sarrayLen _ | sarrayDataPtr _ _ | sarrayEnsureExclusive _ _
    | sarrayGet _ _ _ | sarraySet _ _ _ _ | rawLoad _ _ _ | boxScalar _ _ | unboxScalar _ _
    | call _ _ _ _ =>
      simp [lowerCode] at hLow
  | ret v =>
    dsimp [evalCode] at hEval
    cases hlu : env v with
    | none => simp [hlu] at hEval
    | some val =>
      simp only [hlu, Except.ok.injEq, Prod.mk.injEq] at hEval
      exact hEval.2.symm
  | ite cv t e ihT ihE =>
    dsimp [lowerCode] at hLow
    cases hcv : Γ cv with
    | none => simp [hcv] at hLow
    | some cty =>
      simp only [hcv] at hLow
      by_cases hc : (isI1Ty cty || isI64Ty cty) = true
      · simp only [hc, ↓reduceIte] at hLow
        cases ht : lowerCode Γ (blkLabel kBlk) (some (blkLabel (kBlk + 2))) t (kTmp + 2) (kBlk + 3) with
        | none => simp [ht] at hLow
        | some rt =>
          simp only [ht, Option.bind] at hLow
          cases he' : lowerCode Γ (blkLabel (kBlk + 1)) (some (blkLabel (kBlk + 2))) e rt.nextTmp rt.nextBlk with
          | none => simp [he'] at hLow
          | some re =>
            dsimp [evalCode] at hEval
            cases hlu : env cv with
            | none => simp [hlu] at hEval
            | some cval =>
              simp only [hlu] at hEval
              cases cval with
              | bool b =>
                cases b
                · exact ihE Γ _ _ _ _ re env h he' hEval
                · exact ihT Γ _ _ _ _ rt env h ht hEval
              | u64 n =>
                by_cases hnz : (n != 0) = true
                · simp only [hnz, ↓reduceIte] at hEval
                  exact ihT Γ _ _ _ _ rt env h ht hEval
                · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hEval
                  exact ihE Γ _ _ _ _ re env h he' hEval
              | u256 w =>
                by_cases hnz : (w != UInt256.zero) = true
                · simp only [hnz, ↓reduceIte] at hEval
                  exact ihT Γ _ _ _ _ rt env h ht hEval
                · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hEval
                  exact ihE Γ _ _ _ _ re env h he' hEval
              | tuple _ | objPtr _ | sarrayId _ | rawPtrId _ | storageMapId _ | unit =>
                simp at hEval
      · simp [hc] at hLow
  | rawStore _ _ _ _ _ | incRef _ _ _ | decRef _ _ _ | seqFor _ _ _ _ _ _ _ _
  | parFor _ _ _ _ _ _ | unreachable =>
    simp [lowerCode] at hLow

/-! ## Spec Card L4-1: `lowerDecl_sound` -/

/-- **Spec Card L4-1 (`lowerDecl_sound`)**: For any pure call-free, heap-free scalar/CFG
    `LNIRDecl` accepted by `LLVMLower.lowerDeclChecked`, every successful `Semantics.evalCode`
    execution is simulated by `LLVMAst.execFn` on the lowered `LLVMModule`, preserving
    `ValRel` and `HeapRel`. -/
theorem lowerDecl_sound
    (d : LNIRDecl) (m : LLVMModule) (fn : LLVMFn)
    (argVals : List Val) (llvmArgs : List LLVMVal)
    (retVal : Val) (hOut : HeapState) (fuel : Nat)
    (hLower : lowerDeclChecked d = some m)
    (hFn : m.fns = [fn])
    (hArgs : encodeParamArgs d.params argVals = some llvmArgs)
    (hEval : evalCode 2 (bindParamEnv VarEnv.empty d.params argVals)
               HeapState.empty d.body = .ok (retVal, hOut))
    (hFuel : codeBlockFuel d.body ≤ fuel) :
    ∃ lv, ValRel retVal lv ∧ HeapRel hOut {} ∧
      execFn m fn llvmArgs fuel = .returned (some lv) := by
  unfold lowerDeclChecked at hLower
  by_cases hemp : d.retainedFacts.isEmpty = true
  · simp only [hemp, ↓reduceIte, lowerModule, lowerModuleForTarget] at hLower
    cases hd : lowerDecl d with
    | none => simp [hd] at hLower
    | some fn' =>
      simp only [hd, Option.map, Option.some.injEq] at hLower
      subst hLower
      have hfnEq : fn' = fn := by
        simp [modOfFnForTarget] at hFn
        exact hFn
      subst hfnEq
      have hOutEmpty : hOut = HeapState.empty := by
        dsimp [lowerDecl] at hd
        cases hΓ0 : initParamTyEnv d.params with
        | none => simp [hΓ0] at hd
        | some Γ0 =>
          simp only [hΓ0, Option.bind] at hd
          cases hc : lowerCode Γ0 entryLabel none d.body 0 0 with
          | none => simp [hc] at hd
          | some rc =>
            exact evalCode_lowerCode_preserves_heap d.body Γ0 entryLabel none 0 0 rc
              (bindParamEnv VarEnv.empty d.params argVals) HeapState.empty hOut retVal hc hEval
      subst hOutEmpty
      rcases lowerToLLVM_sound d fn' argVals llvmArgs retVal fuel hd hArgs hEval hFuel with
        ⟨w, hEnc, hExec⟩
      exact ⟨.bits .i64 w, ⟨w, hEnc, rfl⟩, ⟨rfl, rfl⟩, hExec⟩
  · simp [hemp] at hLower

/-! ## Spec Card L4-2: `ppModule_roundtrip` & Non-Vacuity Witness -/

/-- **Spec Card L4-2 (`ppModule_roundtrip`)**: Exact pretty-printer/parser roundtrip
    for every `WellFormed` `LLVMAst.LLVMModule`. -/
theorem ppModule_roundtrip (m : LLVMModule) (hwf : WellFormed m) :
    parseModule (PP.ppModule m) = some m :=
  LLVMAst.ppModule_roundtrip m hwf

/-- Concrete non-vacuity witness exercising Spec Cards L4-1 and L4-2 end-to-end on
    `absDiffDecl`: `lowerDeclChecked absDiffDecl` succeeds, produces a `WellFormed` module
    that roundtrips identically through `PP.ppModule` / `parseModule`, and simulates
    `(3, 10) ↦ 7`. -/
theorem lowerDecl_absDiff_roundtrip (fuel : Nat) (hFuel : codeBlockFuel absDiffDecl.body ≤ fuel) :
    ∃ m fn,
      lowerDeclChecked absDiffDecl = some m ∧
      m.fns = [fn] ∧
      WellFormed m ∧
      parseModule (PP.ppModule m) = some m ∧
      execFn m fn [.bits .i64 3#64, .bits .i64 10#64] fuel = .returned (some (.bits .i64 7#64)) := by
  have hCheckEq : lowerDeclChecked absDiffDecl =
      (lowerDecl absDiffDecl).map modOfFn := rfl
  cases hd : lowerDecl absDiffDecl with
  | none =>
    have hSome : (lowerDecl absDiffDecl).isSome = true := by decide
    simp [hd] at hSome
  | some fn =>
    have hm : lowerDeclChecked absDiffDecl = some (modOfFn fn) := by
      rw [hCheckEq, hd]; rfl
    have hwf : WellFormed (modOfFn fn) := by
      have hfnEq : fn = (lowerDecl absDiffDecl).get (by decide) := by
        simp [hd]
      rw [hfnEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [ValidHeaderStr, modOfFn, modOfFnForTarget, TargetArch.dataLayout]; decide
      · simp only [ValidHeaderStr, modOfFn, modOfFnForTarget, TargetArch.llvmTriple]; decide
      · intro g hg; simp [modOfFn, modOfFnForTarget] at hg
      · intro e he; simp [modOfFn, modOfFnForTarget] at he
      · intro f hf
        simp only [modOfFn, modOfFnForTarget, List.mem_singleton] at hf
        subst hf
        have hEq : (lowerDecl absDiffDecl).get (by decide) =
            { name := "abs_diff"
            , retTy := w64
            , params := [⟨"v0", w64, []⟩, ⟨"v1", w64, []⟩]
            , cc := .ccc
            , blocks :=
              [ { label := "entry"
                , phis := []
                , body :=
                  [ .icmp "t0" .ult w64 (.reg "v0") (.reg "v1")
                  , .zext "t1" .i1 (.reg "t0") .i64
                  , .add "v2" .none .i64 (.reg "t1") (.constInt .i64 0#64)
                  , .icmp "t2" .ne w64 (.reg "v2") (.constInt .i64 0#64) ]
                , term := .condBr (.reg "t2") "b0" "b1" }
              , { label := "b0"
                , phis := []
                , body :=
                  [ .sub "t4" .none .i64 (.reg "v1") (.reg "v0")
                  , .add "v3" .none .i64 (.reg "t4") (.constInt .i64 0#64) ]
                , term := .br "b2" }
              , { label := "b1"
                , phis := []
                , body :=
                  [ .sub "t5" .none .i64 (.reg "v0") (.reg "v1")
                  , .add "v4" .none .i64 (.reg "t5") (.constInt .i64 0#64) ]
                , term := .br "b2" }
              , { label := "b2"
                , phis := [ { dst := "t3", ty := w64, incomings := [(.reg "v3", "b0"), (.reg "v4", "b1")] } ]
                , body := []
                , term := .ret (some (w64, .reg "t3")) } ] } := rfl
        rw [hEq]
        simp only [WellFormedFn, WellFormedParam, WellFormedBlock, WellFormedPhi,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          false_implies, implies_true]
        simp only [WellFormedInstr, WellFormedTerm, WellFormedOp, WellFormedRawOp, ValidIdent, w64]
        repeat (first | apply And.intro | exact List.cons_ne_nil _ _ | exact trivial | decide)
    have hRt : parseModule (PP.ppModule (modOfFn fn)) = some (modOfFn fn) :=
      ppModule_roundtrip (modOfFn fn) hwf
    have hArgs : encodeParamArgs absDiffDecl.params [.u64 3, .u64 10] =
        some [.bits .i64 3#64, .bits .i64 10#64] := rfl
    have hEv : evalCode 2 (bindParamEnv VarEnv.empty absDiffDecl.params [.u64 3, .u64 10])
        HeapState.empty absDiffDecl.body = .ok (.u64 7, HeapState.empty) := rfl
    rcases lowerDecl_sound absDiffDecl (modOfFn fn) fn [.u64 3, .u64 10]
        [.bits .i64 3#64, .bits .i64 10#64] (.u64 7) HeapState.empty fuel
        hm rfl hArgs hEv hFuel with
      ⟨lv, ⟨w, hEnc, rfl⟩, _, hExec⟩
    have hw : w = 7#64 := by
      simp [encodeScalarVal] at hEnc
      exact hEnc.symm
    subst hw
    exact ⟨modOfFn fn, fn, hm, rfl, hwf, hRt, hExec⟩

/-! ## Spec Card L4-3: Verified-First Single-Declaration Dispatch -/

/-- **Spec Card L4-3a (`emitDeclLLVM_eq_ppModule_of_lowerDeclChecked`)**:
    Whenever `d.retainedFacts = []` and `LLVMLower.lowerDeclChecked d = some m`,
    `Backend.emitDeclLLVM d` routes through the formally verified `LLVMAst.PP.ppModule m`
    printer (100% covered by `lowerDecl_sound` and `ppModule_roundtrip`, not the
    unverified `LLVM.emitDeclLLVMLegacyAst` fallback). -/
theorem emitDeclLLVM_eq_ppModule_of_lowerDeclChecked (d : LNIRDecl) (m : LLVMModule)
    (hFacts : d.retainedFacts = [])
    (h : LLVMLower.lowerDeclChecked d = some m) :
    Backend.emitDeclLLVM d = LLVMAst.PP.ppModule m := by
  simp [Backend.emitDeclLLVM, hFacts, h]

/-- **Spec Card L4-3b (`parseModule_emitDeclLLVM_of_lowerDeclChecked`)**:
    Composing verified-first dispatch (L4-3a) with exact PP/parse roundtrip (L4-2):
    for any `WellFormed` module lowered by `LLVMLower.lowerDeclChecked` with
    `d.retainedFacts = []`, `LLVMAst.parseModule (Backend.emitDeclLLVM d) = some m`. -/
theorem parseModule_emitDeclLLVM_of_lowerDeclChecked (d : LNIRDecl) (m : LLVMModule)
    (hFacts : d.retainedFacts = [])
    (h : LLVMLower.lowerDeclChecked d = some m) (hwf : WellFormed m) :
    parseModule (Backend.emitDeclLLVM d) = some m := by
  rw [emitDeclLLVM_eq_ppModule_of_lowerDeclChecked d m hFacts h]
  exact ppModule_roundtrip m hwf

/-- **Spec Card L4-3c (`emitDeclLLVM_eq_legacyAst_of_fallback`)**:
    Explicit TCB boundary — declarations with non-empty `retainedFacts` or rejected by
    `LLVMLower.lowerDeclChecked` (such as RC/heap/call/GPU/SIMD constructs) fall back
    to the unverified `LLVM.emitDeclLLVMLegacyAst` emitter. -/
theorem emitDeclLLVM_eq_legacyAst_of_fallback (d : LNIRDecl)
    (h : d.retainedFacts ≠ [] ∨ LLVMLower.lowerDeclChecked d = none) :
    Backend.emitDeclLLVM d = Backend.LLVM.emitDeclLLVMLegacyAst true d := by
  unfold Backend.emitDeclLLVM
  rcases h with hne | hnone
  · have hfalse : d.retainedFacts.isEmpty = false := by
      cases hf : d.retainedFacts with
      | nil => exact absurd hf hne
      | cons _ _ => rfl
    simp [hfalse]
  · split
    · simp [hnone]
    · rfl

/-- Non-vacuity witness for Spec Card L4-3: `Backend.emitDeclLLVM absDiffDecl` takes the
    verified `LLVMLower.lowerDeclChecked` → `PP.ppModule` path and parses back identically
    to the lowered module. -/
theorem emitDeclLLVM_absDiff_verified :
    ∃ m, LLVMLower.lowerDeclChecked absDiffDecl = some m ∧
      Backend.emitDeclLLVM absDiffDecl = LLVMAst.PP.ppModule m ∧
      parseModule (Backend.emitDeclLLVM absDiffDecl) = some m := by
  rcases lowerDecl_absDiff_roundtrip (codeBlockFuel absDiffDecl.body) (Nat.le_refl _) with
    ⟨m, _, hm, _, hwf, _, _⟩
  exact ⟨m, hm,
    emitDeclLLVM_eq_ppModule_of_lowerDeclChecked absDiffDecl m rfl hm,
    parseModule_emitDeclLLVM_of_lowerDeclChecked absDiffDecl m rfl hm hwf⟩

end LeanNative.Spec.Lane4
