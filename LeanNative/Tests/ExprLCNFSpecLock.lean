import LeanNative
import LeanNative.Semantics.ExprDenote
import LeanNative.Proofs.Ingest.IngestCert
import LeanNative.Proofs.Continuity.ExprToLCNFContinuity
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Immutable Spec Lock for Wave T6 (`ExprLCNFSpecLock`)

Verifies at compile time that:
1. Live `Elab.process` on `verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean`
   (on a clean post-import environment with empty `impureExt`):
   (a) elaborates `rotl64Sip`, `sipRoundV0`, `sipRoundV1`, and `rotl32Chacha` to kernel
       `ConstantInfo.defnInfo.value` `Lean.Expr` bodies that match `rotl64SipKernelExpr`,
       `sipRoundV0KernelExpr`, `sipRoundV1KernelExpr`, and `rotl32ChachaKernelExpr` verbatim
       (modulo the namespace-qualified callee name `rotl64Sip` vs
       `LeanNative.Proofs.Continuity.rotl64SipSpec`), AND the in-repo `*Spec` definitions also
       match the pinned `KernelExpr` bodies verbatim (`==`);
   (b) `LCNFIngest.ingestLocalImpureModule` on `SipRound.lean` produces `0` fallbacks,
       satisfies `moduleExactEq` against `sipRoundRawModule`, and passes
       `IngestCert.validateDecl = true` across all 8 `.impure` declarations.
2. `LeanNative.Semantics.ExprDenote.evalPureExpr2` evaluates all four real kernel `Lean.Expr`
   definitions (enforcing exact arities, canonical typeclass instances, binder domain types,
   and strict `ite` `Decidable` equality spines) to their exact Lean specifications across all
   `2^128` 64-bit / `2^64` 32-bit inputs in the pure Lean 4 kernel.
3. `sipRoundV1_kernel_expr_to_x86_bytes_end_to_end` composes first-order kernel `Expr` denotation ->
   `LNIR0.OmniEval` -> `optimizeModule` + `closeNativeCone` + `emitModuleLLVMExtAttr?` ->
   `LLVMAst.parseModule` + `LLVMAst.execFn` -> decoded `x86SipRoundV1Bytes` in one pure-kernel
   theorem.
4. Negative refutations fail closed: swapped `bvar`, unknown constants, over-applied `HAdd.hAdd` /
   `BEq.beq`, custom/non-canonical `HAdd`/`BEq`/`OfNat` instances, bare `Prop` `@Eq`,
   `instDecidableEqBool` on `UInt64`, and mismatched lambda binder types.
-/

namespace LeanNative.Tests.ExprLCNFSpecLock

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.ExtAttrs
open LeanNative.Semantics
open LeanNative.Semantics.ExprDenote
open LeanNative.Proofs.Ingest
open LeanNative.Proofs.Continuity

-- Run before any local `def` so `impureExt.getState baseEnv` is completely empty!
open Lean Elab Command in
run_cmd do
  let baseEnv ← getEnv
  let renameConst : Lean.Expr → Lean.Expr := fun e =>
    e.replace fun sub =>
      match sub with
      | .const `rotl64Sip us => some (.const ``LeanNative.Proofs.Continuity.rotl64SipSpec us)
      | _ => none
  let declExactEq (a b : LNIR0.Decl) : Bool :=
    a.name == b.name &&
    decide (a.params = b.params) &&
    decide (a.retTy = b.retTy) &&
    a.recursive == b.recursive &&
    decide (encCode a.body = encCode b.body)
  let moduleExactEq (a b : LNIR0.Module) : Bool :=
    a.moduleName == b.moduleName &&
    a.decls.length == b.decls.length &&
    (a.decls.zip b.decls).all (fun (x, y) => declExactEq x y) &&
    decide (a.externSigs = b.externSigs) &&
    a.constReads == b.constReads
  let collectImpureAndCallees :
      CoreM (List (Compiler.LCNF.Decl .impure) × List (Name × CalleeInfo)) := do
    let env ← getEnv
    let impureDecls := (Compiler.LCNF.impureExt.getState env).toList.map Prod.snd
    let localNames := impureDecls.map (·.name)
    let mut calleeNames : List Name := []
    for d in impureDecls do
      if let .code code := d.value then
        for n in collectCalleeNames 16384 code do
          if !calleeNames.contains n && (matchScalarPrimOp? n).isNone then
            calleeNames := calleeNames ++ [n]
    let mut callees : List (Name × CalleeInfo) := []
    for n in calleeNames do
      if let some info ← calleeInfo? "" localNames n then
        callees := callees ++ [(n, info)]
    return (impureDecls, callees)

  -- 1. Live elaboration of `SipRound.lean` via `Elab.process`
  let sipSrc ← IO.FS.readFile sipRoundPath
  let opts : Options := {}
  let (sipEnv, msgs) ← Lean.Elab.Command.liftTermElabM <|
    (Elab.process sipSrc baseEnv opts (some sipRoundPath) : IO _)
  if msgs.hasErrors then
    let errs ← Lean.Elab.Command.liftTermElabM <|
      ((msgs.toList.filter (·.severity == .error)).mapM (·.toString) : IO _)
    let errMsg := String.intercalate "; " errs
    throwError "[ExprLCNFSpecLock] Elab.process failed on {sipRoundPath}: {errMsg}"

  -- 1(a). Verify live `SipRound.lean` kernel `ConstantInfo.defnInfo.value` bodies match pinned `KernelExpr`s
  let sipPairs : List (Name × Name × Lean.Expr) := [
    (`rotl64Sip, ``LeanNative.Proofs.Continuity.rotl64SipSpec, rotl64SipKernelExpr),
    (`sipRoundV0, ``LeanNative.Proofs.Continuity.sipRoundV0Spec, sipRoundV0KernelExpr),
    (`sipRoundV1, ``LeanNative.Proofs.Continuity.sipRoundV1Spec, sipRoundV1KernelExpr),
    (`rotl32Chacha, ``LeanNative.Proofs.Continuity.rotl32ChachaSpec, rotl32ChachaKernelExpr)
  ]
  for (sipNm, specNm, pinnedExpr) in sipPairs do
    let some (.defnInfo sipDi) := sipEnv.find? sipNm
      | throwError "[ExprLCNFSpecLock] SipRound.lean missing kernel defnInfo for {sipNm}"
    unless renameConst sipDi.value == pinnedExpr do
      throwError "[ExprLCNFSpecLock] SipRound.lean elaborated Lean.Expr for {sipNm} does NOT match pinned KernelExpr!"
    let some (.defnInfo specDi) := baseEnv.find? specNm
      | throwError "[ExprLCNFSpecLock] missing kernel defnInfo for {specNm}"
    unless specDi.value == pinnedExpr do
      throwError "[ExprLCNFSpecLock] pinned Lean.Expr for {specNm} does NOT match live kernel ConstantInfo.defnInfo.value!"

  -- 1(b). Verify `LCNFIngest.ingestLocalImpureModule` on live elaborated `SipRound.lean`:
  --       0 fallbacks, `moduleExactEq` against `sipRoundRawModule`, and `IngestCert.validateDecl = true`
  let ctx : Core.Context := { fileName := sipRoundPath, fileMap := sipSrc.toFileMap, options := opts }
  let (rawSip, fbSip, impureSip, calleesSip) ← Lean.Elab.Command.liftTermElabM <|
    (Prod.fst <$> (do
      let (m, fbs) ← ingestLocalImpureModule sipRoundPath ""
      let (imp, cs) ← collectImpureAndCallees
      return (m, fbs, imp, cs)).toIO ctx { env := sipEnv } : IO _)
  unless fbSip.isEmpty do
    throwError "[ExprLCNFSpecLock] SipRound.lean unexpected ingest fallbacks: {fbSip}"
  unless moduleExactEq rawSip sipRoundRawModule do
    throwError "[ExprLCNFSpecLock] SipRound.lean ingested module diverged from certified sipRoundRawModule"
  unless impureSip.length == 8 do
    throwError "[ExprLCNFSpecLock] SipRound.lean expected 8 impure declarations, got {impureSip.length}"
  for srcDecl in impureSip do
    let sym := mangleDeclName "" srcDecl.name
    let some lnDecl := rawSip.findDecl? sym
      | throwError "[ExprLCNFSpecLock] SipRound.lean missing ingested declaration {sym}"
    unless validateDecl srcDecl lnDecl "" 16384 calleesSip do
      throwError "[ExprLCNFSpecLock] IngestCert.validateDecl failed on {sym}"

  -- 2. Axiom audit lock for all Wave T6 theorems and negative refutations
  let req := [
    ``LeanNative.Proofs.Continuity.rotl64Sip_kernel_expr_correct,
    ``LeanNative.Proofs.Continuity.sipRoundV0_kernel_expr_correct,
    ``LeanNative.Proofs.Continuity.sipRoundV1_kernel_expr_correct,
    ``LeanNative.Proofs.Continuity.rotl32Chacha_kernel_expr_correct,
    ``LeanNative.Proofs.Continuity.sipRoundV1_kernel_expr_to_x86_bytes_end_to_end,
    ``LeanNative.Proofs.Continuity.expr_swapped_bvar_mutant_refuted,
    ``LeanNative.Proofs.Continuity.expr_wrong_const_mutant_refuted,
    ``LeanNative.Proofs.Continuity.expr_overapplied_hadd_refuted,
    ``LeanNative.Proofs.Continuity.expr_wrong_instance_hadd_refuted,
    ``LeanNative.Proofs.Continuity.expr_bare_prop_eq_refuted,
    ``LeanNative.Proofs.Continuity.expr_mismatched_binder_type_refuted,
    ``LeanNative.Proofs.Continuity.expr_dec_eq_bool_on_u64_refuted,
    ``LeanNative.Proofs.Continuity.expr_overapplied_beq_refuted,
    ``LeanNative.Proofs.Continuity.expr_wrong_instance_beq_refuted,
    ``LeanNative.Proofs.Continuity.expr_wrong_instance_ofnat_refuted
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[ExprLCNFSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[ExprLCNFSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[ExprLCNFSpecLock] OK: live SipRound.lean Expr + LCNFIngest + IngestCert + LNIR0 -> LLVM -> x86-64 bytes verified pure-kernel"

private theorem lock_rotl64Sip_kernel_expr :
    ∀ (x r : UInt64),
      evalPureExpr2 sipRoundKernelExprEnv 16 rotl64SipKernelExpr (.u64 x) (.u64 r) =
        some (.u64 (rotl64SipSpec x r)) :=
  @LeanNative.Proofs.Continuity.rotl64Sip_kernel_expr_correct

private theorem lock_sipRoundV0_kernel_expr :
    ∀ (v0 v1 : UInt64),
      evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV0KernelExpr (.u64 v0) (.u64 v1) =
        some (.u64 (sipRoundV0Spec v0 v1)) :=
  @LeanNative.Proofs.Continuity.sipRoundV0_kernel_expr_correct

private theorem lock_sipRoundV1_kernel_expr :
    ∀ (v0 v1 : UInt64),
      evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV1KernelExpr (.u64 v0) (.u64 v1) =
        some (.u64 (sipRoundV1Spec v0 v1)) :=
  @LeanNative.Proofs.Continuity.sipRoundV1_kernel_expr_correct

private theorem lock_rotl32Chacha_kernel_expr :
    ∀ (x r : UInt32),
      evalPureExpr2 sipRoundKernelExprEnv 16 rotl32ChachaKernelExpr (.u32 x) (.u32 r) =
        some (.u32 (rotl32ChachaSpec x r)) :=
  @LeanNative.Proofs.Continuity.rotl32Chacha_kernel_expr_correct

private theorem lock_end_to_end_expr_to_x86 :
    ∀ (v0 v1 : UInt64),
      evalPureExpr2 sipRoundKernelExprEnv 32 sipRoundV1KernelExpr (.u64 v0) (.u64 v1) =
        some (.u64 (sipRoundV1Spec v0 v1)) ∧
      OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
        (twoWordEnv 0 1 v0.toBitVec v1.toBitVec) [] ({} : Heap) sipRoundV1Decl.body
        (fun v _ => v = .word .i64 (sipRoundV1Spec v0 v1).toBitVec) ∧
      (∃ (llText : String) (llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat),
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 = some llText ∧
        parseModule llText = some llEmit ∧
        llEmit.fns.find? (·.name == "l_sipRoundV1") = some fnEmit ∧
        ∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec] (k + 1) =
            .returned (some (.bits .i64 (sipRoundV1Spec v0 v1).toBitVec))) ∧
      decodeX86SipRoundV1? x86SipRoundV1Bytes = some x86SipRoundV1 ∧
      x86SipRoundV1 v0.toBitVec v1.toBitVec = (sipRoundV1Spec v0 v1).toBitVec :=
  @LeanNative.Proofs.Continuity.sipRoundV1_kernel_expr_to_x86_bytes_end_to_end

private theorem lock_swapped_bvar_mutant :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app (.app (.const `UInt64.sub []) (.bvar 0)) (.bvar 1))
          .default)
        .default)
      (.u64 1) (.u64 2) ≠ some (.u64 ((1 : UInt64) - (2 : UInt64))) :=
  @LeanNative.Proofs.Continuity.expr_swapped_bvar_mutant_refuted

private theorem lock_wrong_const_mutant :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app (.app (.const `NonExistentKernelFn []) (.bvar 1)) (.bvar 0))
          .default)
        .default)
      (.u64 1) (.u64 2) = none :=
  @LeanNative.Proofs.Continuity.expr_wrong_const_mutant_refuted

private theorem lock_overapplied_hadd_refuted :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app
            (.app
              (.app
                (.app
                  (.app
                    (.app
                      (.app (.const `HAdd.hAdd [.zero, .zero, .zero]) (.const `UInt64 []))
                      (.const `UInt64 []))
                    (.const `UInt64 []))
                  (.app (.app (.const `instHAdd [.zero]) (.const `UInt64 [])) (.const `instAddUInt64 [])))
                (.bvar 1))
              (.bvar 0))
            (.bvar 0))
          .default)
        .default)
      (.u64 1) (.u64 2) = none :=
  @LeanNative.Proofs.Continuity.expr_overapplied_hadd_refuted

private theorem lock_wrong_instance_hadd_refuted :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app
            (.app
              (.app
                (.app
                  (.app
                    (.app (.const `HAdd.hAdd [.zero, .zero, .zero]) (.const `UInt64 []))
                    (.const `UInt64 []))
                  (.const `UInt64 []))
                (.const `customBadHAddInst []))
              (.bvar 1))
            (.bvar 0))
          .default)
        .default)
      (.u64 1) (.u64 2) = none :=
  @LeanNative.Proofs.Continuity.expr_wrong_instance_hadd_refuted

private theorem lock_bare_prop_eq_refuted :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt64 [])
        (.lam `y (.const `UInt64 [])
          (.app (.app (.app (.const `Eq [.succ .zero]) (.const `UInt64 [])) (.bvar 1)) (.bvar 0))
          .default)
        .default)
      (.u64 1) (.u64 1) = none :=
  @LeanNative.Proofs.Continuity.expr_bare_prop_eq_refuted

private theorem lock_mismatched_binder_type_refuted :
    evalPureExpr2 [] 8
      (.lam `x (.const `UInt32 [])
        (.lam `y (.const `UInt64 [])
          (.bvar 1)
          .default)
        .default)
      (.u64 1) (.u64 2) = none :=
  @LeanNative.Proofs.Continuity.expr_mismatched_binder_type_refuted

end LeanNative.Tests.ExprLCNFSpecLock
