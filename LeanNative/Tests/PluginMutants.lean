import LeanNative.Plugins.CertifiedRewrite
import LeanNative.Plugins.Loader
import LeanNative.Plugins.Hot.LevelIsEquiv
import LeanNative.Plugins.Hot.LevelIsEquivList
import LeanNative.Proofs.CertChecker
import LeanNative.Transform.Plugins

/-!
# Phase 5 Lane 5: Mutant-Rejection, Fallback Parity & Certificate-Chain Suite (`PluginMutants`)

Covers Gates L5-G2, L5-G3, L5-G4, and L5-G5 with **zero `sorryAx`** and **zero `ofReduceBool`/`ofReduceNat`**:
- **L5-G2 (Binding mutants)**: closed `decide` witnesses proving wrong `compilerEpoch`,
  `origDeclHash + 1`, `origDeclHash - 1`, wrong `targetTriple`, and body mismatch each yield
  `Loader.admit = none`.
- **L5-G3 (Semantic mutants)**:
  - S1: swapped `true`/`false` replacement `R` (`symbolicCodeRefines = false` + `¬ CodeRefinesRc`),
  - S2: dropped `decRef` replacement `R` (`symbolicCodeRefines = false` + `¬ CodeRefinesRc`
    via explicit `HeapRcSim.objRcEq` contradiction),
  - S3: forced-`true` guard on a non-satisfying input (`symbolicCodeRefines = false` +
    `¬ CodeRefinesRc` via explicit `evalCode` divergence).
- **L5-G4 (Fallback parity & positive fast-path witnesses)**:
  - Guard-false inputs on both hot plugins evaluate identically to `orig`.
  - Guard-true inputs hit the fast path and match `orig` modulo `HeapRcSim`.
- **L5-G5 (`CertChecker` epoch/triple & hash-chain verification)**:
  - Matching `(epoch, triple)` + valid hash chain passes `verifySingleCertBound` /
    `verifyDeclCertsBound` and JSON roundtrip; mismatched `epoch`, mismatched `triple`,
    empty `epoch`/`triple`, and broken hash chains are rejected fail-closed.
-/

namespace LeanNative.Tests.PluginMutants

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Proofs
open LeanNative.Proofs.H3.HeapRcEquiv
open LeanNative.Transform
open LeanNative.Plugins
open LeanNative.Plugins.Loader
open LeanNative.Plugins.Hot.LevelIsEquiv
open LeanNative.Plugins.Hot.LevelIsEquivList

/-! ## Gate L5-G2: Binding Mutants (Closed Kernel Witnesses) -/

private def testEpoch : String := defaultCompilerEpoch
private def testTriple : String := defaultTargetTriple

private def validListPlugin : CertifiedRewrite :=
  levelIsEquivListPlugin testEpoch testTriple

private def validEquivPlugin : CertifiedRewrite :=
  levelIsEquivPlugin testEpoch testTriple

private def mutantWrongEpoch : CertifiedRewrite :=
  { validListPlugin with
    binding := { validListPlugin.binding with compilerEpoch := "lean-native-0.4.9-stale" } }

private def mutantHashPlusOne : CertifiedRewrite :=
  { validListPlugin with
    binding := { validListPlugin.binding with origDeclHash := validListPlugin.binding.origDeclHash + 1 } }

private def mutantHashMinusOne : CertifiedRewrite :=
  { validListPlugin with
    binding := { validListPlugin.binding with origDeclHash := validListPlugin.binding.origDeclHash - 1 } }

private def mutantWrongTriple : CertifiedRewrite :=
  { validListPlugin with
    binding := { validListPlugin.binding with targetTriple := "aarch64-apple-darwin" } }

private def mutantBodyMismatchDecl : LNIRDecl :=
  { levelIsEquivListDecl with body := .letBind 7 .i1 (.scalar (.constBool false)) (.ret 7) }

/-- L5-G2a: Wrong `compilerEpoch` yields `Loader.admit = none`. -/
theorem mutant_wrong_epoch_rejected :
    Loader.admit testEpoch testTriple mutantWrongEpoch levelIsEquivListDecl = none := by
  apply Loader.admit_none_of_binding_ne
  intro h
  have hEp := congrArg Binding.compilerEpoch h
  simp [mutantWrongEpoch, validListPlugin, testEpoch, defaultCompilerEpoch, Binding.ofDecl] at hEp

private theorem uint64_add_one_ne (x : UInt64) : x + 1 ≠ x := by
  intro h
  have hbv := congrArg UInt64.toBitVec h
  have hn := congrArg BitVec.toNat hbv
  simp only [UInt64.toBitVec_add, BitVec.toNat_add, UInt64.toBitVec_ofNat, BitVec.toNat_ofNat] at hn
  have hlt := x.toBitVec.isLt
  omega

private theorem uint64_sub_one_ne (x : UInt64) : x - 1 ≠ x := by
  intro h
  have hbv := congrArg UInt64.toBitVec h
  have hn := congrArg BitVec.toNat hbv
  simp only [UInt64.toBitVec_sub, BitVec.toNat_sub, UInt64.toBitVec_ofNat, BitVec.toNat_ofNat] at hn
  have hlt := x.toBitVec.isLt
  omega

/-- L5-G2b: `origDeclHash + 1` yields `Loader.admit = none`. -/
theorem mutant_hash_plus_one_rejected :
    Loader.admit testEpoch testTriple mutantHashPlusOne levelIsEquivListDecl = none := by
  apply Loader.admit_none_of_binding_ne
  intro h
  have hH := congrArg Binding.origDeclHash h
  simp only [mutantHashPlusOne, validListPlugin, levelIsEquivListPlugin,
    CertifiedRewrite.ofGuardedValidator, Binding.ofDecl] at hH
  exact uint64_add_one_ne _ hH

/-- L5-G2c: `origDeclHash - 1` yields `Loader.admit = none`. -/
theorem mutant_hash_minus_one_rejected :
    Loader.admit testEpoch testTriple mutantHashMinusOne levelIsEquivListDecl = none := by
  apply Loader.admit_none_of_binding_ne
  intro h
  have hH := congrArg Binding.origDeclHash h
  simp only [mutantHashMinusOne, validListPlugin, levelIsEquivListPlugin,
    CertifiedRewrite.ofGuardedValidator, Binding.ofDecl] at hH
  exact uint64_sub_one_ne _ hH

/-- L5-G2d: Wrong `targetTriple` yields `Loader.admit = none`. -/
theorem mutant_wrong_triple_rejected :
    Loader.admit testEpoch testTriple mutantWrongTriple levelIsEquivListDecl = none := by
  apply Loader.admit_none_of_binding_ne
  intro h
  have hTr := congrArg Binding.targetTriple h
  simp [mutantWrongTriple, validListPlugin, testTriple, defaultTargetTriple, Binding.ofDecl] at hTr

/-- L5-G2e: Closed `decide` witness on concrete `Binding` values proving all 4 binding mutations
    (epoch, hash + 1, hash - 1, triple) are distinct from the expected binding. -/
private def sampleBinding : Binding :=
  { compilerEpoch := testEpoch, origDeclHash := 0x123456789abcdef0, targetTriple := testTriple }

theorem mutant_binding_decide_all :
    ({ sampleBinding with compilerEpoch := "wrong-epoch" } ≠ sampleBinding) ∧
    ({ sampleBinding with origDeclHash := sampleBinding.origDeclHash + 1 } ≠ sampleBinding) ∧
    ({ sampleBinding with origDeclHash := sampleBinding.origDeclHash - 1 } ≠ sampleBinding) ∧
    ({ sampleBinding with targetTriple := "wasm32-unknown-unknown" } ≠ sampleBinding) := by
  decide

-- Live runtime `#guard` pins executing `Loader.admit` with concrete `LNIRDecl.structuralHash`
-- across all 4 binding mutants (`epoch`, `hash + 1`, `hash - 1`, `triple`).
#guard (Loader.admit testEpoch testTriple mutantWrongEpoch levelIsEquivListDecl).isNone
#guard (Loader.admit testEpoch testTriple mutantHashPlusOne levelIsEquivListDecl).isNone
#guard (Loader.admit testEpoch testTriple mutantHashMinusOne levelIsEquivListDecl).isNone
#guard (Loader.admit testEpoch testTriple mutantWrongTriple levelIsEquivListDecl).isNone
#guard (Loader.admit testEpoch testTriple validListPlugin levelIsEquivListDecl).isSome
#guard (Loader.admit testEpoch testTriple validEquivPlugin levelIsEquivDecl).isSome

/-- L5-G2f: Even if two declarations hypothetically collided in 64-bit `origDeclHash`,
    `Loader.admit` rejects body mismatch fail-closed. -/
theorem mutant_body_mismatch_rejected :
    Loader.admit testEpoch testTriple validListPlugin mutantBodyMismatchDecl = none := by
  apply Loader.admit_none_of_body_ne
  decide

/-! ## Gate L5-G3: Semantic Mutants (Validator Rejection + `¬ CodeRefinesRc` Refutation) -/

/-- S1: Swapped `true`/`false` replacement for `levelIsEquivListOrig` (returns `false` when
    lengths match and `true` when lengths differ). -/
def mutantSwappedBoolRepl : LNIRCode :=
  .letBind 3 .i1 (.scalar (.binOp .eq (.var 0) (.var 1)))
    (.letBind 8 .i1 (.scalar (.binOp .eq (.var 2) (.constBool false)))
      (.letBind 5 .i1 (.scalar (.var 3))
        (.letBind 6 .i1 (.scalar (.var 8))
          (.ite 5
            (.ret 6)
            (.letBind 7 .i1 (.scalar (.constBool true)) (.ret 7))))))

theorem mutant_s1_swapped_bool_validator_false :
    symbolicCodeRefines levelIsEquivListOrig mutantSwappedBoolRepl = false := by
  decide

theorem mutant_s1_swapped_bool_refutes_refinement :
    ¬ CodeRefinesRc levelIsEquivListOrig mutantSwappedBoolRepl := by
  intro hRef
  let env : VarEnv := ((VarEnv.empty.bind 0 (.u64 3)).bind 1 (.u64 3)).bind 2 (.bool true)
  let st : HeapState := HeapState.empty
  have hwf : HeapIdsWF st :=
    ⟨trivial, trivial, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  have hOrig : evalCode 10 env st levelIsEquivListOrig = .ok (.bool true, st) := rfl
  obtain ⟨st2', hMut, _⟩ := hRef 10 env st st (.bool true) st (HeapRcRel.refl_of_wf hwf) hOrig
  have hMutFalse : evalCode 10 env st mutantSwappedBoolRepl = .ok (.bool false, st) := rfl
  rw [hMutFalse] at hMut
  cases hMut

/-- S2: Dropped `decRef` replacement (`incRef 0 1; ctorGetScalar 0 0; decRef 0 1; ret 2`
    mutated to drop `decRef 0 1`, leaking +1 reference count on object 1). -/
def mutantDroppedDecRefOrig : LNIRCode :=
  .incRef 0 1 (.letBind 2 .i64 (.ctorGetScalar 0 0 .i64) (.decRef 0 1 (.ret 2)))

def mutantDroppedDecRefRepl : LNIRCode :=
  .incRef 0 1 (.letBind 2 .i64 (.ctorGetScalar 0 0 .i64) (.ret 2))

theorem mutant_s2_dropped_decRef_validator_false :
    symbolicCodeRefines mutantDroppedDecRefOrig mutantDroppedDecRefRepl = false := by
  decide

theorem mutant_s2_dropped_decRef_refutes_refinement :
    ¬ CodeRefinesRc mutantDroppedDecRefOrig mutantDroppedDecRefRepl := by
  intro hRef
  let st : HeapState := {
    buffers := []
    nextId := 1
    refCounts := [(true, 1, 1)]
    heapObjs := [{ id := 1, tag := 0, objFields := [], scalarFields := [.u64 42] }]
  }
  let env : VarEnv := VarEnv.empty.bind 0 (.objPtr 1)
  have hwf : HeapIdsWF st := by
    refine ⟨?_, trivial, (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩
    · simp [st, NoDupRcKeys, lookupRc]
    · intro id rc hr
      simp only [st, lookupRc, List.find?] at hr
      split at hr <;> simp_all [st]
  have hOrig : evalCode 10 env st mutantDroppedDecRefOrig = .ok (.u64 42, st) := rfl
  obtain ⟨st2', hMut, hSim'⟩ := hRef 10 env st st (.u64 42) st (HeapRcRel.refl_of_wf hwf) hOrig
  let stLeak : HeapState := { st with refCounts := [(true, 1, 2)] }
  have hMutEval : evalCode 10 env st mutantDroppedDecRefRepl = .ok (.u64 42, stLeak) := rfl
  rw [hMutEval] at hMut
  injection hMut with hPair
  injection hPair with _ hStEq
  subst hStEq
  have hObj := hSim'.objRcEq 1
  simp [st, stLeak, lookupRc] at hObj

/-- S3: Forced-`true` guard replacement: forces `guard := true` and jumps unconditionally to a
    fast path returning `true`, violating semantics on inputs where `lsLen ≠ rsLen`. -/
def mutantForcedTrueGuarded : LNIRCode :=
  scalarGuardPre 10 (.constBool true)
    (.ite 10 (.letBind 7 .i1 (.scalar (.constBool true)) (.ret 7)) levelIsEquivListOrig)

theorem mutant_s3_forced_true_validator_false :
    symbolicCodeRefines levelIsEquivListOrig mutantForcedTrueGuarded = false := by
  decide

theorem mutant_s3_forced_true_refutes_refinement :
    ¬ CodeRefinesRc levelIsEquivListOrig mutantForcedTrueGuarded := by
  intro hRef
  let env : VarEnv := ((VarEnv.empty.bind 0 (.u64 2)).bind 1 (.u64 5)).bind 2 (.bool true)
  let st : HeapState := HeapState.empty
  have hwf : HeapIdsWF st :=
    ⟨trivial, trivial, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  have hOrig : evalCode 10 env st levelIsEquivListOrig = .ok (.bool false, st) := rfl
  obtain ⟨st2', hMut, _⟩ := hRef 10 env st st (.bool false) st (HeapRcRel.refl_of_wf hwf) hOrig
  have hMutTrue : evalCode 10 env st mutantForcedTrueGuarded = .ok (.bool true, st) := rfl
  rw [hMutTrue] at hMut
  cases hMut

/-! ## Gate L5-G4: Fallback Parity & Positive Fast-Path Witnesses -/

/-- L5-G4a: `ConLeche.Level.isEquivList` guard-false fallback (`lsLen = 2 ≠ rsLen = 5`):
    `guarded` executes `orig` and returns `.ok (.bool false, HeapState.empty)`. -/
theorem fallback_parity_levelIsEquivList_guard_false :
    let env : VarEnv := ((VarEnv.empty.bind 0 (.u64 2)).bind 1 (.u64 5)).bind 2 (.bool true)
    evalCode 10 env HeapState.empty validListPlugin.guarded =
      evalCode 10 env HeapState.empty levelIsEquivListOrig ∧
    evalCode 10 env HeapState.empty validListPlugin.guarded =
      .ok (.bool false, HeapState.empty) :=
  ⟨rfl, rfl⟩

/-- L5-G4b: `ConLeche.Level.isEquivList` guard-true fast path (`lsLen = 3 = rsLen = 3, headEq = true`):
    `guarded` executes unboxed `repl` and returns `.ok (.bool true, HeapState.empty)`. -/
theorem fastpath_parity_levelIsEquivList_guard_true :
    let env : VarEnv := ((VarEnv.empty.bind 0 (.u64 3)).bind 1 (.u64 3)).bind 2 (.bool true)
    evalCode 10 env HeapState.empty validListPlugin.guarded =
      evalCode 10 env HeapState.empty levelIsEquivListOrig ∧
    evalCode 10 env HeapState.empty validListPlugin.guarded =
      .ok (.bool true, HeapState.empty) :=
  ⟨rfl, rfl⟩

/-- L5-G4c: `ConLeche.Level.isEquiv` guard-false fallback (distinct structural hashes `11 ≠ 99`):
    `guarded` falls back verbatim into `levelIsEquivOrig` with identical result. -/
theorem fallback_parity_levelIsEquiv_guard_false :
    let st : HeapState := {
      buffers := []
      nextId := 2
      refCounts := [(true, 1, 1), (true, 2, 1)]
      heapObjs := [
        { id := 1, tag := 0, objFields := [], scalarFields := [.u64 11] },
        { id := 2, tag := 0, objFields := [], scalarFields := [.u64 99] }
      ]
    }
    let env : VarEnv := (VarEnv.empty.bind 0 (.objPtr 1)).bind 1 (.objPtr 2)
    evalCode 10 env st validEquivPlugin.guarded = evalCode 10 env st levelIsEquivOrig :=
  rfl

/-- L5-G4d: `ConLeche.Level.isEquiv` guard-true fast path (matching structural hash `42 == 42`):
    `guarded` returns `.ok (.bool true, st)` with zero RC mutation while `orig` performs
    2 `incRef`/`decRef` pairs and returns `.bool true` in an `RcEquiv` heap. -/
theorem fastpath_witness_levelIsEquiv_guard_true :
    let st : HeapState := {
      buffers := []
      nextId := 2
      refCounts := [(true, 1, 1), (true, 2, 1)]
      heapObjs := [
        { id := 1, tag := 0, objFields := [], scalarFields := [.u64 42] },
        { id := 2, tag := 0, objFields := [], scalarFields := [.u64 42] }
      ]
    }
    let env : VarEnv := (VarEnv.empty.bind 0 (.objPtr 1)).bind 1 (.objPtr 2)
    evalCode 10 env st validEquivPlugin.guarded = .ok (.bool true, st) :=
  rfl

/-! ## Gate L5-G5: `CertChecker` Epoch/Triple Binding & Hash-Chain Verification -/

private def sampleAdmittedListDecl : LNIRDecl :=
  { levelIsEquivListDecl with body := validListPlugin.guarded }

private def sampleBoundCertKernel : OptimizationCert :=
  { passName := validListPlugin.name
    declName := levelIsEquivListDecl.name
    inputHash := "a1b2c3d4e5f60708"
    outputHash := "1122334455667788"
    changed := true
    assurance := .verifiedKernelProof
    theoremRef := ``LeanNative.Plugins.Hot.LevelIsEquivList.levelIsEquivList_plugin_sound
    notes := "CertifiedRewrite(hot:ConLeche.Level.isEquivList)"
    epoch := testEpoch
    triple := testTriple }

private def sampleBoundCertKernel2 : OptimizationCert :=
  { passName := "identity-tail"
    declName := levelIsEquivListDecl.name
    inputHash := "1122334455667788"
    outputHash := "1122334455667788"
    changed := false
    assurance := .verifiedKernelProof
    theoremRef := ``LeanNative.Plugins.Loader.admit_sound
    notes := "chain continuation"
    epoch := testEpoch
    triple := testTriple }

private def sampleBrokenChainCert : OptimizationCert :=
  { sampleBoundCertKernel2 with inputHash := "0000000000000000" }

private def sampleLiveBoundCert : OptimizationCert :=
  certifiedRewriteToOptCert testEpoch testTriple validListPlugin
    ``LeanNative.Plugins.Hot.LevelIsEquivList.levelIsEquivList_plugin_sound
    levelIsEquivListDecl sampleAdmittedListDecl

/-- L5-G5a: Valid `(epoch, triple)`-bound certificate passes `verifySingleCertBound`,
    `verifyHashChain`, and `verifyDeclCertsBound`. -/
theorem cert_bound_valid_passes :
    (verifySingleCertBound testEpoch testTriple sampleBoundCertKernel).1 = true ∧
    (verifyHashChain [sampleBoundCertKernel, sampleBoundCertKernel2]).1 = true ∧
    (verifyDeclCertsBound testEpoch testTriple levelIsEquivListDecl.name
      [sampleBoundCertKernel, sampleBoundCertKernel2]).2.isEmpty = true := by
  decide

/-- L5-G5b: Mismatched `epoch`, mismatched `triple`, empty `epoch`, and broken hash chain
    are all rejected fail-closed by `CertChecker`. -/
theorem cert_bound_mutants_rejected :
    (verifySingleCertBound "lean-native-0.4.0-wrong" testTriple sampleBoundCertKernel).1 = false ∧
    (verifySingleCertBound testEpoch "aarch64-unknown-linux-gnu" sampleBoundCertKernel).1 = false ∧
    (verifySingleCertBound testEpoch testTriple { sampleBoundCertKernel with epoch := "" }).1 = false ∧
    (verifySingleCertBound testEpoch testTriple { sampleBoundCertKernel with triple := "" }).1 = false ∧
    (verifyHashChain [sampleBoundCertKernel, sampleBrokenChainCert]).1 = false := by
  decide

-- L5-G5c: Live `certifiedRewriteToOptCert` + JSON roundtrip preserves `epoch` and `triple` binding.
#guard (verifySingleCertBound testEpoch testTriple sampleLiveBoundCert).1
#guard (match OptimizationCert.parseJson sampleLiveBoundCert.toJson with
  | .ok c => c == sampleLiveBoundCert && c.epoch == testEpoch && c.triple == testTriple
  | .error _ => false)

/-- L5-G5d: `verifyCertifiedOptPluginGate` accepts the exact admitted rewrite and rejects
    a tampered candidate body (kernel-proved via `levelIsEquivList_admit_accepts` + `decide`). -/
theorem certified_plugin_gate_accepts_and_rejects_tampered :
    verifyCertifiedOptPluginGate testEpoch testTriple validListPlugin
      levelIsEquivListDecl sampleAdmittedListDecl
      { pluginName := validListPlugin.name, kind := "certified_rewrite_v5",
        theoremOrRule := "levelIsEquivList_plugin_sound", costBefore := 10, costAfter := 5 } = true ∧
    verifyCertifiedOptPluginGate testEpoch testTriple validListPlugin
      levelIsEquivListDecl { sampleAdmittedListDecl with body := mutantSwappedBoolRepl }
      { pluginName := validListPlugin.name, kind := "certified_rewrite_v5",
        theoremOrRule := "levelIsEquivList_plugin_sound", costBefore := 10, costAfter := 5 } = false := by
  have hAdm := levelIsEquivList_admit_accepts testEpoch testTriple
  simp only [verifyCertifiedOptPluginGate, validListPlugin, sampleAdmittedListDecl] at *
  rw [hAdm]
  decide

/-! ## P0-1, P1-2 & P2-4 Adversarial Forgery, Type-Tag Collision & Bound Chain Mutants -/

/-- P0-1: `verifyCertifiedOptPluginGate` rejects 6 forged declaration/certificate cases
    (`retainedFacts`, parameter `ty`, parameter `borrow`, `retTy`, `assurance`, and
    `cert.pluginName`); `lnirDeclExactEq` structurally checks all 7 `LNIRDecl` fields
    (including `isGpuCand`). -/
theorem mutant_gate_forged_metadata_and_type_tags_rejected :
    let validCert : OptPluginCertificate :=
      { pluginName := validListPlugin.name, kind := "certified_rewrite_v5",
        theoremOrRule := "levelIsEquivList_plugin_sound", costBefore := 10, costAfter := 5 }
    let forgedFacts : LNIRDecl :=
      { sampleAdmittedListDecl with retainedFacts := [.noOverflowAdd 0 1 true true, .exclusiveObj 0] }
    let forgedParamTy : LNIRDecl :=
      { sampleAdmittedListDecl with
        params := [{ id := 0, name := "lsLen", ty := .i8 },
                   { id := 1, name := "rsLen", ty := .i64 },
                   { id := 2, name := "headEq", ty := .i1 }] }
    let forgedParamBorrow : LNIRDecl :=
      { sampleAdmittedListDecl with
        params := [{ id := 0, name := "lsLen", ty := .i64, borrow := true },
                   { id := 1, name := "rsLen", ty := .i64 },
                   { id := 2, name := "headEq", ty := .i1 }] }
    let forgedRetTy : LNIRDecl :=
      { sampleAdmittedListDecl with retTy := .i64 }
    let forgedAssurance : LNIRDecl :=
      { sampleAdmittedListDecl with assurance := .unverifiedFallback }
    let forgedCertName : OptPluginCertificate :=
      { validCert with pluginName := "forged:imposter" }
    verifyCertifiedOptPluginGate testEpoch testTriple validListPlugin levelIsEquivListDecl forgedFacts validCert = false ∧
    verifyCertifiedOptPluginGate testEpoch testTriple validListPlugin levelIsEquivListDecl forgedParamTy validCert = false ∧
    verifyCertifiedOptPluginGate testEpoch testTriple validListPlugin levelIsEquivListDecl forgedParamBorrow validCert = false ∧
    verifyCertifiedOptPluginGate testEpoch testTriple validListPlugin levelIsEquivListDecl forgedRetTy validCert = false ∧
    verifyCertifiedOptPluginGate testEpoch testTriple validListPlugin levelIsEquivListDecl forgedAssurance validCert = false ∧
    verifyCertifiedOptPluginGate testEpoch testTriple validListPlugin
      levelIsEquivListDecl sampleAdmittedListDecl forgedCertName = false := by
  have hAdm := levelIsEquivList_admit_accepts testEpoch testTriple
  simp only [verifyCertifiedOptPluginGate, validListPlugin, sampleAdmittedListDecl] at *
  rw [hAdm]
  decide

private def boxI64Body : LNIRCode :=
  .letBind 1 .objPtr (.boxScalar 0 .i64) (.ret 1)

private def boxI8Body : LNIRCode :=
  .letBind 1 .objPtr (.boxScalar 0 .i8) (.ret 1)

private def boxI64Decl : LNIRDecl :=
  { name := "BoxMutant.f"
    params := [{ id := 0, name := "x", ty := .i64 }]
    retTy := .objPtr
    body := boxI64Body }

private def boxI8Decl : LNIRDecl :=
  { boxI64Decl with body := boxI8Body }

private def boxI64Plugin : CertifiedRewrite where
  name := "test:boxI64"
  -- Hypothetical 64-bit hash collision: plugin carries `boxI8Decl`'s exact binding while
  -- its certified `orig` is `boxI64Body` (`.boxScalar 0 .i64` vs `.boxScalar 0 .i8`).
  binding := Binding.ofDecl testEpoch boxI8Decl testTriple
  orig := boxI64Body
  repl := boxI64Body
  guard := 2
  guardPre := scalarGuardPre 2 (.constBool true)
  sound := by
    apply codeRefines_to_codeRefinesRc
    intro fuel env st v st' h
    simp only [scalarGuardPre, evalCode, evalExpr, evalScalarExpr, VarEnv.bind_self]
    rw [evalCode_bind_not_uses fuel boxI64Body env st 2 (.bool true) rfl]
    exact h

private def boxI64SelfPlugin : CertifiedRewrite where
  name := "test:boxI64-self"
  binding := Binding.ofDecl testEpoch boxI64Decl testTriple
  orig := boxI64Body
  repl := boxI64Body
  guard := 2
  guardPre := scalarGuardPre 2 (.constBool true)
  sound := boxI64Plugin.sound

private theorem boxI64Self_admit_accepts :
    Loader.admit testEpoch testTriple boxI64SelfPlugin boxI64Decl =
      some { boxI64Decl with body := boxI64SelfPlugin.guarded } := by
  simp only [Loader.admit, boxI64SelfPlugin, boxI64Decl, Binding.ofDecl, ↓reduceIte,
    lnirCodeExactEq_refl]
  have hRefl : symbolicCodeRefines boxI64Body boxI64Body = true := by decide
  simp [hRefl]

/-- P1-2 & P0-1: Even when type-erasing `symbolicCodeRefines` returns `true` in BOTH directions
    between `.boxScalar 0 .i64` and `.boxScalar 0 .i8`:
    1. `Loader.admit` rejects the same-binding `.i8` vs `.i64` collision fail-closed (`none`), AND
    2. `verifyCertifiedOptPluginGate` rejects a candidate mutating `.boxScalar 0 .i64` to
       `.boxScalar 0 .i8` inside the guarded body! -/
theorem mutant_admit_and_gate_boxScalar_type_tag_rejected :
    symbolicCodeRefines boxI64Body boxI8Body = true ∧
    symbolicCodeRefines boxI8Body boxI64Body = true ∧
    Loader.admit testEpoch testTriple boxI64Plugin boxI8Decl = none ∧
    verifyCertifiedOptPluginGate testEpoch testTriple boxI64SelfPlugin boxI64Decl
      { boxI64Decl with body := scalarGuardPre 2 (.constBool true) (.ite 2 boxI8Body boxI64Body) }
      { pluginName := boxI64SelfPlugin.name, kind := "certified_rewrite_v5",
        theoremOrRule := "admit_sound", costBefore := 4, costAfter := 4 } = false := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · apply Loader.admit_none_of_body_beq_false
    decide
  · simp only [verifyCertifiedOptPluginGate]
    rw [boxI64Self_admit_accepts]
    decide

-- Runtime `#guard` corroborating `==` agreement on `.boxScalar 0 .i8` vs `.boxScalar 0 .i64`.
#guard (boxI64Body == boxI8Body) == false
#guard (Loader.admit testEpoch testTriple boxI64Plugin boxI8Decl).isNone

/-- P2-4: `verifyDeclCertsBound` rejects `steps = []` (never returning `.verifiedKernelProof`!)
    and rejects a step whose `c.declName != declName`; `verifyModuleCertsBound` passes on valid
    bound certs and rejects empty or mismatched module certs fail-closed. -/
theorem cert_bound_empty_and_declname_mismatch_rejected :
    let emptyDecl := verifyDeclCertsBound testEpoch testTriple levelIsEquivListDecl.name []
    let wrongDeclCert : OptimizationCert := { sampleBoundCertKernel with declName := "Other.Decl" }
    let mismatchDecl := verifyDeclCertsBound testEpoch testTriple levelIsEquivListDecl.name [wrongDeclCert]
    let validMod := verifyModuleCertsBound testEpoch testTriple "HotMod"
      [sampleBoundCertKernel, sampleBoundCertKernel2]
    let emptyMod := verifyModuleCertsBound testEpoch testTriple "HotMod" []
    let badEpochMod := verifyModuleCertsBound "wrong-epoch" testTriple "HotMod"
      [sampleBoundCertKernel]
    emptyDecl.1.chainValid = false ∧
    emptyDecl.1.theoremsValid = false ∧
    emptyDecl.1.overallAssurance = .unsupported ∧
    emptyDecl.2.isEmpty = false ∧
    mismatchDecl.1.chainValid = false ∧
    mismatchDecl.1.theoremsValid = false ∧
    mismatchDecl.1.overallAssurance = .unsupported ∧
    mismatchDecl.2.isEmpty = false ∧
    validMod.verified = true ∧
    emptyMod.verified = false ∧
    emptyMod.overallAssurance = .unsupported ∧
    badEpochMod.verified = false := by
  decide

end LeanNative.Tests.PluginMutants
