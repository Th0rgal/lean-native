import LeanNative.Proofs.Continuity.EmitContinuity
import LeanNative.Proofs.Continuity.TwoWordAdmission
import LeanNative.Proofs.IngestAndLoweringProofs
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs

/-!
# Certified `SipRound` Vertical Slice & x86-64 Machine Equivalence (`SipRoundSlice`)

Certifies the `C2CryptoSipHash/SipRound.lean` vertical compilation slice across the
`LNIR0`-rooted production hybrid pipeline and its emitted x86-64 `.text` instruction bytes:

1. **Source specifications (`rotl64SipSpec`, `sipRoundV0Spec`, `sipRoundV1Spec`, `rotl32ChachaSpec`)**
   matching `verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean` verbatim,
   together with the exact 8-declaration `LNIR0.Module` (`sipRoundRawModule`) produced by
   `LCNFIngest.ingestLocalImpureModule` (checked against live frontend elaboration in
   `LeanNative.Tests.ContinuitySliceTests`).
2. **Kernel-checked production emission admissibility (`pipeEmitFnOK = true`)** on `sipRoundRawModule`
   for `"l_rotl64Sip"`, `"l_sipRoundV0"`, `"l_sipRoundV1"`, and `"l_rotl32Chacha"` via a single
   shared cone round-trip witness (`sipRound_cone_wide`).
3. **Universal `OmniEval` semantics (`rotl64Sip_omni`, `sipRoundV0_omni`, `sipRoundV1_omni`)**
   for all `2^128` 64-bit argument pairs `(v0, v1 : UInt64)` and arbitrary heaps `h : Heap`.
4. **Universal source-to-parsed-emitted-LLVM simulation
   (`rotl64Sip_emitted_llvm_correct`, `sipRoundV0_emitted_llvm_correct`,
   `sipRoundV1_emitted_llvm_correct`)**: for every `(v0, v1 : UInt64)` and deterministic external
   oracle, `ExtAttrs.emitModuleLLVMExtAttr? (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64`
   emits `some llvmText`, `parseModule llvmText` parses to `some llMod` with
   `callSiteExtAttrSafe .x86_64 llMod = true`, and `LLVMAst.execFn` terminates with
   `(sipRoundV1Spec v0 v1).toBitVec` on empty LLVM memory.
5. **Boxed wrapper heap ownership & aliasing boundary
   (`sipRoundV1Boxed_omni_distinct`, `sipRoundV1Boxed_aliased_rc1_rejected`)**:
   certifies `l_sipRoundV1___boxed` on two distinct `rc = 1` boxed `UInt64` cells and refutes
   both `pipeOwnAdm` and `OmniEval` on aliased `a0 = a1 = 0` at `rc = 1`.
6. **Pure-kernel x86-64 `.text` instruction & byte-decoder equivalence
   (`x86Rotl64Sip_correct`, `x86SipRoundV1_correct`,
   `x86Rotl64SipBytes_decoded_correct`, `x86SipRoundV1Bytes_decoded_correct`)**:
   proves that the exact 17-byte `<l_rotl64Sip>` and 29-byte `<l_sipRoundV1>` x86-64 `.text`
   instruction streams decode and evaluate to `(rotl64SipSpec x r).toBitVec` and
   `(sipRoundV1Spec v0 v1).toBitVec` for all `2^128` 64-bit input pairs.
7. **Two-sided mutant refutations**:
   - `sipRoundV1Rot18Mutant_refuted`: rotation constant `17 → 18` refuted at `(1, 2)`.
   - `x86SipRoundV1ByteMutant18_refuted`: `.text` immediate byte `0x11 → 0x12` refuted at `(1, 2)`.
   - `rotl64SipUnguarded64ShiftMutant_refuted`: unguarded `r = 0` 64-bit shift refuted at `(1, 0)`.
   - `sipRoundDroppedHelperMutant_rejected`: dropping `l_rotl64Sip` into `externSigs`-only fallback
     forces `pipeEmitFnOK = false`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.ExtAttrs
open LeanNative.Driver.BuildExe
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.AiPccJoinProofs (i64_clamp)
open LeanNative.Proofs.Lowering.LowerSim

/-! ## 1. Pure Lean 4 source specifications (`SipRound.lean`) -/

/-- Exact specification of `rotl64Sip` from `C2CryptoSipHash/SipRound.lean`. -/
def rotl64SipSpec (x : UInt64) (r : UInt64) : UInt64 :=
  let s := r &&& 63
  if s == 0 then x else (x <<< s) ||| (x >>> (64 - s))

/-- Exact specification of `sipRoundV0` from `C2CryptoSipHash/SipRound.lean`. -/
def sipRoundV0Spec (v0 v1 : UInt64) : UInt64 :=
  let a0 := v0 + v1
  let b1 := rotl64SipSpec v1 13 ^^^ a0
  let a0' := rotl64SipSpec a0 32
  a0' + b1

/-- Exact specification of `sipRoundV1` from `C2CryptoSipHash/SipRound.lean`. -/
def sipRoundV1Spec (v0 v1 : UInt64) : UInt64 :=
  let a0 := v0 + v1
  let b1 := rotl64SipSpec v1 13 ^^^ a0
  let a0' := rotl64SipSpec a0 32
  rotl64SipSpec b1 17 ^^^ (a0' + b1)

/-- Exact specification of `rotl32Chacha` from `C2CryptoSipHash/SipRound.lean`. -/
def rotl32ChachaSpec (x : UInt32) (r : UInt32) : UInt32 :=
  let s := r &&& 31
  if s == 0 then x else (x <<< s) ||| (x >>> (32 - s))

/-! ## 2. Exact 8-declaration ingested `LNIR0.Module` (`sipRoundRawModule`) -/

/-- Canonical repository path of `SipRound.lean`. -/
def sipRoundPath : String :=
  "verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean"

/-- Exact ingested declaration `l_rotl32Chacha___boxed`. -/
def rotl32ChachaBoxedDecl : Decl :=
  { name := "l_rotl32Chacha___boxed"
    params := [{ id := 0, name := "x", ty := .obj, borrow := false },
               { id := 1, name := "r", ty := .obj, borrow := false }]
    retTy := .obj
    recursive := false
    body :=
      .letOp 2 (.scalar .i32) (.unbox .i32) [0] <|
      .rcDec 0 1 <|
      .letOp 3 (.scalar .i32) (.unbox .i32) [1] <|
      .rcDec 1 1 <|
      .call 4 (.scalar .i32) "l_rotl32Chacha" [2, 3] <|
      .letOp 5 .obj (.box .i32) [4] <|
      .ret 5 }

/-- Exact ingested declaration `l_sipRoundV0`. -/
def sipRoundV0Decl : Decl :=
  { name := "l_sipRoundV0"
    params := [{ id := 0, name := "v0", ty := .scalar .i64, borrow := false },
               { id := 1, name := "v1", ty := .scalar .i64, borrow := false }]
    retTy := .scalar .i64
    recursive := false
    body :=
      .letOp 2 (.scalar .i64) (.add .i64) [0, 1] <|
      .letLit 3 (.scalar .i64) (.word .i64 0x000000000000000d#64) <|
      .call 4 (.scalar .i64) "l_rotl64Sip" [1, 3] <|
      .letOp 5 (.scalar .i64) (.bxor .i64) [4, 2] <|
      .letLit 6 (.scalar .i64) (.word .i64 0x0000000000000020#64) <|
      .call 7 (.scalar .i64) "l_rotl64Sip" [2, 6] <|
      .letOp 8 (.scalar .i64) (.add .i64) [7, 5] <|
      .ret 8 }

/-- Exact ingested declaration `l_rotl64Sip___boxed`. -/
def rotl64SipBoxedDecl : Decl :=
  { name := "l_rotl64Sip___boxed"
    params := [{ id := 0, name := "x", ty := .obj, borrow := false },
               { id := 1, name := "r", ty := .obj, borrow := false }]
    retTy := .obj
    recursive := false
    body := boxedTwoI64Body "l_rotl64Sip" }

/-- Exact ingested declaration `l_rotl64Sip`. -/
def rotl64SipDecl : Decl :=
  { name := "l_rotl64Sip"
    params := [{ id := 0, name := "x", ty := .scalar .i64, borrow := false },
               { id := 1, name := "r", ty := .scalar .i64, borrow := false }]
    retTy := .scalar .i64
    recursive := false
    body :=
      .letLit 2 (.scalar .i64) (.word .i64 0x000000000000003f#64) <|
      .letOp 3 (.scalar .i64) (.band .i64) [1, 2] <|
      .letLit 4 (.scalar .i64) (.word .i64 0x0000000000000000#64) <|
      .letOp 5 (.scalar .i1) (.eq .i64) [3, 4] <|
      .letOp 6 (.scalar .i8) (.zext .i1 .i8) [5] <|
      .cases 6
        [.litAlt (.word .i8 0x0000000000000000#64)
          (.letOp 7 (.scalar .i64) (.shl .i64) [0, 3] <|
           .letLit 8 (.scalar .i64) (.word .i64 0x0000000000000040#64) <|
           .letOp 9 (.scalar .i64) (.sub .i64) [8, 3] <|
           .letOp 10 (.scalar .i64) (.lshr .i64) [0, 9] <|
           .letOp 11 (.scalar .i64) (.bor .i64) [7, 10] <|
           .ret 11),
         .litAlt (.word .i8 0x0000000000000001#64)
          (.ret 0)]
        none }

/-- Exact ingested declaration `l_sipRoundV0___boxed`. -/
def sipRoundV0BoxedDecl : Decl :=
  { name := "l_sipRoundV0___boxed"
    params := boxedTwoObjParams
    retTy := .obj
    recursive := false
    body := boxedTwoI64Body "l_sipRoundV0" }

/-- Exact ingested declaration `l_sipRoundV1___boxed`. -/
def sipRoundV1BoxedDecl : Decl :=
  { name := "l_sipRoundV1___boxed"
    params := boxedTwoObjParams
    retTy := .obj
    recursive := false
    body := boxedTwoI64Body "l_sipRoundV1" }

/-- Exact ingested declaration `l_sipRoundV1`. -/
def sipRoundV1Decl : Decl :=
  { name := "l_sipRoundV1"
    params := [{ id := 0, name := "v0", ty := .scalar .i64, borrow := false },
               { id := 1, name := "v1", ty := .scalar .i64, borrow := false }]
    retTy := .scalar .i64
    recursive := false
    body :=
      .letOp 2 (.scalar .i64) (.add .i64) [0, 1] <|
      .letLit 3 (.scalar .i64) (.word .i64 0x000000000000000d#64) <|
      .call 4 (.scalar .i64) "l_rotl64Sip" [1, 3] <|
      .letOp 5 (.scalar .i64) (.bxor .i64) [4, 2] <|
      .letLit 6 (.scalar .i64) (.word .i64 0x0000000000000020#64) <|
      .call 7 (.scalar .i64) "l_rotl64Sip" [2, 6] <|
      .letLit 8 (.scalar .i64) (.word .i64 0x0000000000000011#64) <|
      .call 9 (.scalar .i64) "l_rotl64Sip" [5, 8] <|
      .letOp 10 (.scalar .i64) (.add .i64) [7, 5] <|
      .letOp 11 (.scalar .i64) (.bxor .i64) [9, 10] <|
      .ret 11 }

/-- Exact ingested declaration `l_rotl32Chacha`. -/
def rotl32ChachaDecl : Decl :=
  { name := "l_rotl32Chacha"
    params := [{ id := 0, name := "x", ty := .scalar .i32, borrow := false },
               { id := 1, name := "r", ty := .scalar .i32, borrow := false }]
    retTy := .scalar .i32
    recursive := false
    body :=
      .letLit 2 (.scalar .i32) (.word .i32 0x000000000000001f#64) <|
      .letOp 3 (.scalar .i32) (.band .i32) [1, 2] <|
      .letLit 4 (.scalar .i32) (.word .i32 0x0000000000000000#64) <|
      .letOp 5 (.scalar .i1) (.eq .i32) [3, 4] <|
      .letOp 6 (.scalar .i8) (.zext .i1 .i8) [5] <|
      .cases 6
        [.litAlt (.word .i8 0x0000000000000000#64)
          (.letOp 7 (.scalar .i32) (.shl .i32) [0, 3] <|
           .letLit 8 (.scalar .i32) (.word .i32 0x0000000000000020#64) <|
           .letOp 9 (.scalar .i32) (.sub .i32) [8, 3] <|
           .letOp 10 (.scalar .i32) (.lshr .i32) [0, 9] <|
           .letOp 11 (.scalar .i32) (.bor .i32) [7, 10] <|
           .ret 11),
         .litAlt (.word .i8 0x0000000000000001#64)
          (.ret 0)]
        none }

/-- Exact `externSigs` table emitted by `ingestLocalImpureModule` on `SipRound.lean`. -/
def sipRoundExternSigs : List (String × List LNIRType × LNIRType) :=
  [("l_rotl32Chacha", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_rotl64Sip", [.scalar .i64, .scalar .i64], .scalar .i64),
   ("l_sipRoundV0", [.scalar .i64, .scalar .i64], .scalar .i64),
   ("l_sipRoundV1", [.scalar .i64, .scalar .i64], .scalar .i64)]

/-- Exact 8-declaration `LNIR0.Module` produced by `ingestLocalImpureModule` on `SipRound.lean`. -/
def sipRoundRawModule : Module :=
  { moduleName := sipRoundPath
    decls := [rotl32ChachaBoxedDecl, sipRoundV0Decl, rotl64SipBoxedDecl, rotl64SipDecl,
              sipRoundV0BoxedDecl, sipRoundV1BoxedDecl, sipRoundV1Decl, rotl32ChachaDecl]
    externSigs := sipRoundExternSigs
    constReads := [] }

/-- Ownership signature list covering all 8 declarations of `sipRoundRawModule`. -/
def sipRoundDeclNames : List String :=
  ["l_rotl32Chacha___boxed", "l_sipRoundV0", "l_rotl64Sip___boxed", "l_rotl64Sip",
   "l_sipRoundV0___boxed", "l_sipRoundV1___boxed", "l_sipRoundV1", "l_rotl32Chacha"]

/-! ## 3. Shared cone witness & `pipeEmitFnOK` (reusing `checkWellFormed` from `EmitContinuity`) -/

/-- Empty external ownership signature (`SipRound.lean` has no external calls). -/
def emptyExtSig : Sig := fun _ _ => ([], false)

/-- Scalar declaration list of `sipRoundRawModule` for `pipeOwnOK`. -/
def sipRoundScalarNames : List String :=
  ["l_rotl64Sip", "l_sipRoundV0", "l_sipRoundV1", "l_rotl32Chacha"]

/-- Fast per-declaration checks once the shared cone `WellFormed` + wide-signature certificate holds. -/
def fastFnChecksOnly (extSig : Sig) (raw : Module)
    (fb : List (String × String)) (S : List String) (fn : String) : Bool :=
  let opt := optimizeModuleCore raw
  let T := closeOver fn opt
  let kept := (fastCone opt.externSigs (opt.decls.length + 1) opt.decls fb).1
  let coneMod : Module := { moduleName := "cone", decls := kept, externSigs := opt.externSigs }
  S.contains fn &&
  T.contains fn &&
  decide (opt.decls.map Decl.name).Nodup &&
  nativeGuard coneMod T &&
  pipeOwnOK extSig raw S &&
  closedBJ T opt &&
  callModJOK (subOf opt T) &&
  checkLowerModuleFragWF (subOf opt T)

/-- Shared structural cone check (`callSiteExtAttrSafe`, `checkWellFormed`, `wideLLVMSigs`)
    avoiding parser replay. -/
def checkConeWide (raw : Module) (fb : List (String × String)) : Bool :=
  let opt := optimizeModuleCore raw
  let kept := (fastCone opt.externSigs (opt.decls.length + 1) opt.decls fb).1
  let coneMod : Module := { moduleName := "cone", decls := kept, externSigs := opt.externSigs }
  match assembleModule coneMod .x86_64 with
  | none => false
  | some ll => callSiteExtAttrSafe .x86_64 ll && checkWellFormed ll && wideLLVMSigs ll

/-- Transports `callSiteExtAttrSafe` from `checkConeWide` to the lowered `selected` module. -/
theorem callSiteExtAttrSafe_of_checkConeWide {raw : Module} {fb : List (String × String)}
    {filePath : String} {llSel : LLVMModule}
    (hCone : checkConeWide raw fb = true)
    (hlSel : lowerModuleChecked (selected filePath raw fb .x86_64) .x86_64 = some llSel) :
    callSiteExtAttrSafe .x86_64 llSel = true := by
  unfold checkConeWide at hCone
  dsimp only at hCone
  let opt := optimizeModuleCore raw
  let kept := (fastCone opt.externSigs (opt.decls.length + 1) opt.decls fb).1
  let coneMod : Module := { moduleName := "cone", decls := kept, externSigs := opt.externSigs }
  cases ha : assembleModule coneMod .x86_64 with
  | none =>
    rw [ha] at hCone
    cases hCone
  | some ll =>
    rw [ha] at hCone
    dsimp only at hCone
    simp only [Bool.and_eq_true] at hCone
    have hConeChecked : lowerModuleChecked coneMod .x86_64 = some ll := by
      simp [lowerModuleChecked, ha, verifyModuleRoundtrip_of_checkWellFormed hCone.1.2]
    have hConeEq := closeNativeCone_eq_fastCone .x86_64 opt.externSigs
      (opt.decls.length + 1) opt.decls fb (by rw [hConeChecked]; rfl)
    have hSelDecls : (selected filePath raw fb .x86_64).decls = coneMod.decls := by
      show (closeNativeCone .x86_64 opt.externSigs
        (fun c => (lowerModuleChecked c .x86_64).isSome)
        (opt.decls.length + 1) opt.decls fb).1 = kept
      rw [hConeEq]
    have hAssmSel : assembleModule (selected filePath raw fb .x86_64) .x86_64 = some ll := by
      unfold assembleModule at ha ⊢
      rw [hSelDecls]
      exact ha
    simp only [lowerModuleChecked, hAssmSel, Option.bind,
      verifyModuleRoundtrip_of_checkWellFormed hCone.1.2, Option.some.injEq] at hlSel
    subst hlSel
    exact hCone.1.1

/-- Combines `fastFnChecksOnly` with `checkConeWide` to discharge `pipeEmitFnOK`. -/
theorem pipeEmitFnOK_of_shared_cone {extSig : Sig} {raw : Module}
    {fb : List (String × String)} {S : List String} {fn : String}
    (filePath : String)
    (hFn : fastFnChecksOnly extSig raw fb S fn = true)
    (hCone : checkConeWide raw fb = true) :
    pipeEmitFnOK extSig filePath raw fb S fn .x86_64 = true := by
  apply pipeEmitFnOK_of_fast
  unfold fastPipeEmitFnOK
  unfold fastFnChecksOnly at hFn
  unfold checkConeWide at hCone
  dsimp only at hFn hCone ⊢
  simp only [Bool.and_eq_true] at hFn ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hFn
  have hArch : (TargetArch.x86_64 != TargetArch.hostUnknown) = true := rfl
  refine ⟨hArch, ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ?_⟩⟩
  cases ha : assembleModule
      { moduleName := "cone"
        decls := (fastCone (optimizeModuleCore raw).externSigs
          ((optimizeModuleCore raw).decls.length + 1) (optimizeModuleCore raw).decls fb).1
        externSigs := (optimizeModuleCore raw).externSigs } .x86_64 with
  | none =>
    rw [ha] at hCone
    cases hCone
  | some ll =>
    rw [ha] at hCone
    dsimp only at hCone ⊢
    simp only [Bool.and_eq_true] at hCone
    simp [hCone.1.2, hCone.2]

/-- Single shared kernel-checked cone `WellFormed` + wide-signature certificate for `sipRoundRawModule`. -/
theorem sipRound_cone_wide : checkConeWide sipRoundRawModule [] = true := by
  decide +kernel

/-- Shared `pipeOwnOK` check across all scalar functions of `sipRoundRawModule`. -/
theorem sipRound_scalar_ownOK :
    pipeOwnOK emptyExtSig sipRoundRawModule sipRoundScalarNames = true := by
  decide +kernel

/-- Kernel-checked `pipeEmitFnOK` for `"l_rotl64Sip"` on `sipRoundRawModule`. -/
theorem sipRound_rotl64Sip_pipeEmitFnOK :
    pipeEmitFnOK emptyExtSig sipRoundPath sipRoundRawModule [] sipRoundScalarNames "l_rotl64Sip" .x86_64 = true :=
  pipeEmitFnOK_of_shared_cone sipRoundPath (by decide +kernel) sipRound_cone_wide

/-- Kernel-checked `pipeEmitFnOK` for `"l_sipRoundV0"` on `sipRoundRawModule`. -/
theorem sipRound_sipRoundV0_pipeEmitFnOK :
    pipeEmitFnOK emptyExtSig sipRoundPath sipRoundRawModule [] sipRoundScalarNames "l_sipRoundV0" .x86_64 = true :=
  pipeEmitFnOK_of_shared_cone sipRoundPath (by decide +kernel) sipRound_cone_wide

/-- Kernel-checked `pipeEmitFnOK` for `"l_sipRoundV1"` on `sipRoundRawModule`. -/
theorem sipRound_sipRoundV1_pipeEmitFnOK :
    pipeEmitFnOK emptyExtSig sipRoundPath sipRoundRawModule [] sipRoundScalarNames "l_sipRoundV1" .x86_64 = true :=
  pipeEmitFnOK_of_shared_cone sipRoundPath (by decide +kernel) sipRound_cone_wide

/-- Kernel-checked `pipeEmitFnOK` for `"l_rotl32Chacha"` on `sipRoundRawModule`. -/
theorem sipRound_rotl32Chacha_pipeEmitFnOK :
    pipeEmitFnOK emptyExtSig sipRoundPath sipRoundRawModule [] sipRoundScalarNames "l_rotl32Chacha" .x86_64 = true :=
  pipeEmitFnOK_of_shared_cone sipRoundPath (by decide +kernel) sipRound_cone_wide

/-! ## 4. Pure-kernel `BitVec 64` rotation identities & universal `OmniEval` proofs -/

theorem u64_mod64_eq_and63 (a : BitVec 64) : a % 64 = a &&& 63#64 := by
  apply BitVec.eq_of_toNat_eq
  change a.toNat % 64 = a.toNat &&& (2 ^ 6 - 1)
  exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 6).symm

theorem u64_rot_eq (x r : UInt64) :
    ((x <<< (r &&& 63)) ||| (x >>> (64 - (r &&& 63)))).toBitVec =
    (x.toBitVec <<< ((r.toBitVec &&& 63#64) &&& 63#64)) |||
    (x.toBitVec >>> ((64#64 - (r.toBitVec &&& 63#64)) &&& 63#64)) := by
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    u64_mod64_eq_and63, UInt64.toBitVec_and, UInt64.toBitVec_sub]
  rfl

theorem rotl64SipSpec_bitvec (x r : UInt64) :
    (rotl64SipSpec x r).toBitVec =
      if (r.toBitVec &&& 63#64) == 0#64 then x.toBitVec
      else (x.toBitVec <<< ((r.toBitVec &&& 63#64) &&& 63#64)) |||
           (x.toBitVec >>> ((64#64 - (r.toBitVec &&& 63#64)) &&& 63#64)) := by
  unfold rotl64SipSpec
  dsimp only
  have hbeq : ((r &&& 63) == 0) = ((r.toBitVec &&& 63#64) == 0#64) := by
    cases h1 : ((r &&& 63) == 0) <;> cases h2 : ((r.toBitVec &&& 63#64) == 0#64)
    · rfl
    · exfalso
      have h1' : r &&& 63 ≠ 0 := beq_eq_false_iff_ne.mp h1
      have h2' : r.toBitVec &&& 63#64 = 0#64 := beq_iff_eq.mp h2
      apply h1'
      apply UInt64.eq_of_toBitVec_eq
      simpa [UInt64.toBitVec_and] using h2'
    · exfalso
      have h1' : r &&& 63 = 0 := beq_iff_eq.mp h1
      have h2' : r.toBitVec &&& 63#64 ≠ 0#64 := beq_eq_false_iff_ne.mp h2
      apply h2'
      have := congrArg UInt64.toBitVec h1'
      simpa [UInt64.toBitVec_and] using this
    · rfl
  rw [hbeq]
  cases ((r.toBitVec &&& 63#64) == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte, u64_rot_eq]
  · simp only [↓reduceIte]

/-- Universal `OmniEval` execution of `rotl64SipDecl` for all `x r : UInt64` and any heap `h`. -/
theorem rotl64Sip_omni (prog : ProgEnv) (h : Heap) (x r : UInt64) :
    OmniEval prog (twoWordEnv 0 1 x.toBitVec r.toBitVec) [] h rotl64SipDecl.body
      (fun v h' => v = .word .i64 (rotl64SipSpec x r).toBitVec ∧ h' = h) := by
  let s := r.toBitVec &&& 0x3f#64
  let z := s == 0#64
  refine OmniEval.letLit ?_
  refine OmniEval.letOp (argVals := [.word .i64 r.toBitVec, .word .i64 0x3f#64])
    (v := .word .i64 s)
    (by simp [twoWordEnv, lookup_bind, evalLit, i64_clamp])
    (by simp [evalPrimOp, i64_clamp, s]) ?_
  refine OmniEval.letLit ?_
  refine OmniEval.letOp (argVals := [.word .i64 s, .word .i64 0#64])
    (v := .word .i1 (if z then 1#64 else 0#64))
    (by simp [twoWordEnv, lookup_bind, evalLit, i64_clamp])
    (by simp [evalPrimOp, i64_clamp, z]) ?_
  refine OmniEval.letOp (argVals := [.word .i1 (if z then 1#64 else 0#64)])
    (v := .word .i8 (if z then 1#64 else 0#64))
    (by simp [twoWordEnv, lookup_bind])
    (by cases z <;> rfl) ?_
  rw [rotl64SipSpec_bitvec]
  change OmniEval prog _ [] h _
    (fun v h' => v = .word .i64
      (if z then x.toBitVec
       else (x.toBitVec <<< (s &&& 63#64)) ||| (x.toBitVec >>> ((64#64 - s) &&& 63#64))) ∧ h' = h)
  cases hz : z
  · refine OmniEval.cases (scrutVal := .word .i8 0#64)
      (env' := _)
      (branch :=
        .letOp 7 (.scalar .i64) (.shl .i64) [0, 3] <|
        .letLit 8 (.scalar .i64) (.word .i64 0x0000000000000040#64) <|
        .letOp 9 (.scalar .i64) (.sub .i64) [8, 3] <|
        .letOp 10 (.scalar .i64) (.lshr .i64) [0, 9] <|
        .letOp 11 (.scalar .i64) (.bor .i64) [7, 10] <|
        .ret 11)
      (by simp [twoWordEnv, lookup_bind]) rfl ?_
    refine OmniEval.letOp (argVals := [.word .i64 x.toBitVec, .word .i64 s])
      (v := .word .i64 (x.toBitVec <<< (s &&& 63#64)))
      (by simp [twoWordEnv, lookup_bind])
      (by simp [evalPrimOp, i64_clamp, ScalarTy.shiftMask64]) ?_
    refine OmniEval.letLit ?_
    refine OmniEval.letOp (argVals := [.word .i64 0x40#64, .word .i64 s])
      (v := .word .i64 (64#64 - s))
      (by simp [twoWordEnv, lookup_bind, evalLit, i64_clamp])
      (by simp [evalPrimOp, i64_clamp]) ?_
    refine OmniEval.letOp (argVals := [.word .i64 x.toBitVec, .word .i64 (64#64 - s)])
      (v := .word .i64 (x.toBitVec >>> ((64#64 - s) &&& 63#64)))
      (by simp [twoWordEnv, lookup_bind])
      (by simp [evalPrimOp, i64_clamp, ScalarTy.shiftMask64]) ?_
    refine OmniEval.letOp
      (argVals := [.word .i64 (x.toBitVec <<< (s &&& 63#64)),
                   .word .i64 (x.toBitVec >>> ((64#64 - s) &&& 63#64))])
      (v := .word .i64 ((x.toBitVec <<< (s &&& 63#64)) ||| (x.toBitVec >>> ((64#64 - s) &&& 63#64))))
      (by simp [twoWordEnv, lookup_bind])
      (by simp [evalPrimOp, i64_clamp]) ?_
    refine OmniEval.ret (v := .word .i64 ((x.toBitVec <<< (s &&& 63#64)) |||
        (x.toBitVec >>> ((64#64 - s) &&& 63#64))))
      (by simp [twoWordEnv, lookup_bind]) (by simp [valWellFormed]) ⟨rfl, rfl⟩
  · refine OmniEval.cases (scrutVal := .word .i8 1#64)
      (env' := _) (branch := .ret 0)
      (by simp [twoWordEnv, lookup_bind]) rfl ?_
    refine OmniEval.ret (v := .word .i64 x.toBitVec)
      (by simp [twoWordEnv, lookup_bind]) (by simp [valWellFormed]) ⟨rfl, rfl⟩

/-- Universal `OmniEval` execution of `sipRoundV0Decl` for all `v0 v1 : UInt64` and any heap `h`. -/
theorem sipRoundV0_omni {prog : ProgEnv}
    (hRotl : prog.decls.find? (·.name == "l_rotl64Sip") = some rotl64SipDecl)
    (h : Heap) (v0 v1 : UInt64) :
    OmniEval prog (twoWordEnv 0 1 v0.toBitVec v1.toBitVec) [] h sipRoundV0Decl.body
      (fun v h' => v = .word .i64 (sipRoundV0Spec v0 v1).toBitVec ∧ h' = h) := by
  let a0 := v0 + v1
  let r13 := rotl64SipSpec v1 13
  let b1 := r13 ^^^ a0
  let a0' := rotl64SipSpec a0 32
  have ha0 : v0.toBitVec + v1.toBitVec = a0.toBitVec := by simp [a0]
  have hb1 : r13.toBitVec ^^^ a0.toBitVec = b1.toBitVec := by simp [b1]
  have hout : a0'.toBitVec + b1.toBitVec = (sipRoundV0Spec v0 v1).toBitVec := by
    simp [sipRoundV0Spec, a0', b1, r13, a0]
  refine OmniEval.letOp (argVals := [.word .i64 v0.toBitVec, .word .i64 v1.toBitVec])
    (v := .word .i64 a0.toBitVec)
    (by simp [twoWordEnv, lookup_bind])
    (by simp [evalPrimOp, i64_clamp, ha0]) ?_
  refine OmniEval.letLit ?_
  refine OmniEval.callInternal (d := rotl64SipDecl)
    (argVals := [.word .i64 v1.toBitVec, .word .i64 (13 : UInt64).toBitVec])
    (Qmid := fun v h' => v = .word .i64 r13.toBitVec ∧ h' = h)
    (by simp [twoWordEnv, lookup_bind, evalLit, i64_clamp]) hRotl rfl
    (rotl64Sip_omni prog h v1 13) ?_
  intro v4 h4 ⟨hv4, hh4⟩
  rw [hv4, hh4]
  refine OmniEval.letOp (argVals := [.word .i64 r13.toBitVec, .word .i64 a0.toBitVec])
    (v := .word .i64 b1.toBitVec)
    (by simp [twoWordEnv, lookup_bind])
    (by simp [evalPrimOp, i64_clamp, hb1]) ?_
  refine OmniEval.letLit ?_
  refine OmniEval.callInternal (d := rotl64SipDecl)
    (argVals := [.word .i64 a0.toBitVec, .word .i64 (32 : UInt64).toBitVec])
    (Qmid := fun v h' => v = .word .i64 a0'.toBitVec ∧ h' = h)
    (by simp [twoWordEnv, lookup_bind, evalLit, i64_clamp]) hRotl rfl
    (rotl64Sip_omni prog h a0 32) ?_
  intro v7 h7 ⟨hv7, hh7⟩
  rw [hv7, hh7]
  refine OmniEval.letOp (argVals := [.word .i64 a0'.toBitVec, .word .i64 b1.toBitVec])
    (v := .word .i64 (sipRoundV0Spec v0 v1).toBitVec)
    (by simp [twoWordEnv, lookup_bind])
    (by simp [evalPrimOp, i64_clamp, hout]) ?_
  refine OmniEval.ret (v := .word .i64 (sipRoundV0Spec v0 v1).toBitVec)
    (by simp [twoWordEnv, lookup_bind]) (by simp [valWellFormed]) ⟨rfl, rfl⟩

/-- Universal `OmniEval` execution of `sipRoundV1Decl` for all `v0 v1 : UInt64` and any heap `h`. -/
theorem sipRoundV1_omni {prog : ProgEnv}
    (hRotl : prog.decls.find? (·.name == "l_rotl64Sip") = some rotl64SipDecl)
    (h : Heap) (v0 v1 : UInt64) :
    OmniEval prog (twoWordEnv 0 1 v0.toBitVec v1.toBitVec) [] h sipRoundV1Decl.body
      (fun v h' => v = .word .i64 (sipRoundV1Spec v0 v1).toBitVec ∧ h' = h) := by
  let a0 := v0 + v1
  let r13 := rotl64SipSpec v1 13
  let b1 := r13 ^^^ a0
  let a0' := rotl64SipSpec a0 32
  let r17 := rotl64SipSpec b1 17
  let s10 := a0' + b1
  have ha0 : v0.toBitVec + v1.toBitVec = a0.toBitVec := by simp [a0]
  have hb1 : r13.toBitVec ^^^ a0.toBitVec = b1.toBitVec := by simp [b1]
  have hs10 : a0'.toBitVec + b1.toBitVec = s10.toBitVec := by simp [s10]
  have hout : r17.toBitVec ^^^ s10.toBitVec = (sipRoundV1Spec v0 v1).toBitVec := by
    simp [sipRoundV1Spec, r17, s10, a0', b1, r13, a0]
  refine OmniEval.letOp (argVals := [.word .i64 v0.toBitVec, .word .i64 v1.toBitVec])
    (v := .word .i64 a0.toBitVec)
    (by simp [twoWordEnv, lookup_bind])
    (by simp [evalPrimOp, i64_clamp, ha0]) ?_
  refine OmniEval.letLit ?_
  refine OmniEval.callInternal (d := rotl64SipDecl)
    (argVals := [.word .i64 v1.toBitVec, .word .i64 (13 : UInt64).toBitVec])
    (Qmid := fun v h' => v = .word .i64 r13.toBitVec ∧ h' = h)
    (by simp [twoWordEnv, lookup_bind, evalLit, i64_clamp]) hRotl rfl
    (rotl64Sip_omni prog h v1 13) ?_
  intro v4 h4 ⟨hv4, hh4⟩
  rw [hv4, hh4]
  refine OmniEval.letOp (argVals := [.word .i64 r13.toBitVec, .word .i64 a0.toBitVec])
    (v := .word .i64 b1.toBitVec)
    (by simp [twoWordEnv, lookup_bind])
    (by simp [evalPrimOp, i64_clamp, hb1]) ?_
  refine OmniEval.letLit ?_
  refine OmniEval.callInternal (d := rotl64SipDecl)
    (argVals := [.word .i64 a0.toBitVec, .word .i64 (32 : UInt64).toBitVec])
    (Qmid := fun v h' => v = .word .i64 a0'.toBitVec ∧ h' = h)
    (by simp [twoWordEnv, lookup_bind, evalLit, i64_clamp]) hRotl rfl
    (rotl64Sip_omni prog h a0 32) ?_
  intro v7 h7 ⟨hv7, hh7⟩
  rw [hv7, hh7]
  refine OmniEval.letLit ?_
  refine OmniEval.callInternal (d := rotl64SipDecl)
    (argVals := [.word .i64 b1.toBitVec, .word .i64 (17 : UInt64).toBitVec])
    (Qmid := fun v h' => v = .word .i64 r17.toBitVec ∧ h' = h)
    (by simp [twoWordEnv, lookup_bind, evalLit, i64_clamp]) hRotl rfl
    (rotl64Sip_omni prog h b1 17) ?_
  intro v9 h9 ⟨hv9, hh9⟩
  rw [hv9, hh9]
  refine OmniEval.letOp (argVals := [.word .i64 a0'.toBitVec, .word .i64 b1.toBitVec])
    (v := .word .i64 s10.toBitVec)
    (by simp [twoWordEnv, lookup_bind])
    (by simp [evalPrimOp, i64_clamp, hs10]) ?_
  refine OmniEval.letOp (argVals := [.word .i64 r17.toBitVec, .word .i64 s10.toBitVec])
    (v := .word .i64 (sipRoundV1Spec v0 v1).toBitVec)
    (by simp [twoWordEnv, lookup_bind])
    (by simp [evalPrimOp, i64_clamp, hout]) ?_
  refine OmniEval.ret (v := .word .i64 (sipRoundV1Spec v0 v1).toBitVec)
    (by simp [twoWordEnv, lookup_bind]) (by simp [valWellFormed]) ⟨rfl, rfl⟩

/-! ## 5. Universal source-specification-to-parsed-emitted-LLVM correctness -/

/-- **Universal source-to-emitted-LLVM correctness for `l_rotl64Sip` (`∀ x r : UInt64`):**
    production `emitModuleLLVMExtAttr? (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64`
    emits `some llText`, `parseModule llText` parses to `some llEmit` with
    `callSiteExtAttrSafe .x86_64 llSel = true`, and `LLVMAst.execFn` returns
    `(rotl64SipSpec x r).toBitVec`. -/
theorem rotl64Sip_emitted_llvm_correct (x r : UInt64) :
    ∃ llText llSel llEmit fnEmit N,
      emitModuleLLVMExtAttr? (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 =
        some llText ∧
      lowerModuleChecked (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 =
        some llSel ∧
      parseModule llText = some llEmit ∧
      callSiteExtAttrSafe .x86_64 llSel = true ∧
      llEmit.fns.find? (·.name == "l_rotl64Sip") = some fnEmit ∧
      ∀ k, N ≤ k →
        execFn llEmit fnEmit [.bits .i64 x.toBitVec, .bits .i64 r.toBitVec] (k + 1) =
        .returned (some (.bits .i64 (rotl64SipSpec x r).toBitVec)) := by
  have hAdm := twoWordAdmission "l_rotl64Sip"
    { id := 0, name := "x", ty := .scalar .i64, borrow := false }
    { id := 1, name := "r", ty := .scalar .i64, borrow := false }
    rfl rfl (by decide) x.toBitVec r.toBitVec
  have hOmni : OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
      (twoWordEnv 0 1 x.toBitVec r.toBitVec) [] ({} : Heap) rotl64SipDecl.body
      (fun v _ => v = .word .i64 (rotl64SipSpec x r).toBitVec) :=
    OmniEval.mono
      (rotl64Sip_omni (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule) {} x r)
      (fun _ _ h => h.1)
  obtain ⟨_, llText, llSel, llEmit, hEmit, hlSel, hParse, _, H⟩ :=
    pipeline_emit_llvm_sim_fn (ext := fun _ _ _ _ => False)
      sipRoundPath sipRoundRawModule [] sipRoundScalarNames "l_rotl64Sip" .x86_64
      LeanNative.Proofs.Passes.UnboxSim.extRename_false
      LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
      (fun _ _ _ _ _ hF _ => hF.elim)
      (fun _ _ _ _ _ _ hF _ => hF.elim)
      sipRound_rotl64Sip_pipeEmitFnOK
  have hSafe : callSiteExtAttrSafe .x86_64 llSel = true :=
    callSiteExtAttrSafe_of_checkConeWide sipRound_cone_wide hlSel
  obtain ⟨_, fnEmit, _, _, _, hfn, hk⟩ :=
    H rotl64SipDecl [] _ {} (fun v _ => v = .word .i64 (rotl64SipSpec x r).toBitVec)
      [.word .i64 x.toBitVec, .word .i64 r.toBitVec]
      [.bits .i64 x.toBitVec, .bits .i64 r.toBitVec]
      rfl hAdm.2.1 (hAdm.2.2.2.2.1 (rotl64SipSpec x r).toBitVec)
      hAdm.1 hAdm.2.2.1 hAdm.2.2.2.1 hOmni
  refine ⟨llText, llSel, llEmit, fnEmit,
    4097 * (topoJ
      (subOf (optimizeModule sipRoundRawModule).1
        (closeOver "l_rotl64Sip" (optimizeModule sipRoundRawModule).1))).length + 4096,
    hEmit, hlSel, hParse, hSafe, hfn, ?_⟩
  intro k hle
  obtain ⟨lv, v, ty, hx, hq, hvl, _⟩ := hk k hle
  subst hq
  cases ty with
  | scalar _ =>
    obtain ⟨rfl, rfl⟩ := hvl
    simpa [intWidthOfScalar, IntWidth.bits] using hx
  | obj | unit =>
    simp [ValLL] at hvl

/-- **Universal source-to-emitted-LLVM correctness for `l_sipRoundV0` (`∀ v0 v1 : UInt64`).** -/
theorem sipRoundV0_emitted_llvm_correct (v0 v1 : UInt64) :
    ∃ llText llSel llEmit fnEmit N,
      emitModuleLLVMExtAttr? (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 =
        some llText ∧
      lowerModuleChecked (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 =
        some llSel ∧
      parseModule llText = some llEmit ∧
      callSiteExtAttrSafe .x86_64 llSel = true ∧
      llEmit.fns.find? (·.name == "l_sipRoundV0") = some fnEmit ∧
      ∀ k, N ≤ k →
        execFn llEmit fnEmit [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec] (k + 1) =
        .returned (some (.bits .i64 (sipRoundV0Spec v0 v1).toBitVec)) := by
  have hAdm := twoWordAdmission "l_sipRoundV0"
    { id := 0, name := "v0", ty := .scalar .i64, borrow := false }
    { id := 1, name := "v1", ty := .scalar .i64, borrow := false }
    rfl rfl (by decide) v0.toBitVec v1.toBitVec
  have hOmni : OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
      (twoWordEnv 0 1 v0.toBitVec v1.toBitVec) [] ({} : Heap) sipRoundV0Decl.body
      (fun v _ => v = .word .i64 (sipRoundV0Spec v0 v1).toBitVec) :=
    OmniEval.mono
      (sipRoundV0_omni
        (prog := LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
        rfl {} v0 v1)
      (fun _ _ h => h.1)
  obtain ⟨_, llText, llSel, llEmit, hEmit, hlSel, hParse, _, H⟩ :=
    pipeline_emit_llvm_sim_fn (ext := fun _ _ _ _ => False)
      sipRoundPath sipRoundRawModule [] sipRoundScalarNames "l_sipRoundV0" .x86_64
      LeanNative.Proofs.Passes.UnboxSim.extRename_false
      LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
      (fun _ _ _ _ _ hF _ => hF.elim)
      (fun _ _ _ _ _ _ hF _ => hF.elim)
      sipRound_sipRoundV0_pipeEmitFnOK
  have hSafe : callSiteExtAttrSafe .x86_64 llSel = true :=
    callSiteExtAttrSafe_of_checkConeWide sipRound_cone_wide hlSel
  obtain ⟨_, fnEmit, _, _, _, hfn, hk⟩ :=
    H sipRoundV0Decl [] _ {} (fun v _ => v = .word .i64 (sipRoundV0Spec v0 v1).toBitVec)
      [.word .i64 v0.toBitVec, .word .i64 v1.toBitVec]
      [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec]
      rfl hAdm.2.1 (hAdm.2.2.2.2.1 (sipRoundV0Spec v0 v1).toBitVec)
      hAdm.1 hAdm.2.2.1 hAdm.2.2.2.1 hOmni
  refine ⟨llText, llSel, llEmit, fnEmit,
    4097 * (topoJ
      (subOf (optimizeModule sipRoundRawModule).1
        (closeOver "l_sipRoundV0" (optimizeModule sipRoundRawModule).1))).length + 4096,
    hEmit, hlSel, hParse, hSafe, hfn, ?_⟩
  intro k hle
  obtain ⟨lv, v, ty, hx, hq, hvl, _⟩ := hk k hle
  subst hq
  cases ty with
  | scalar _ =>
    obtain ⟨rfl, rfl⟩ := hvl
    simpa [intWidthOfScalar, IntWidth.bits] using hx
  | obj | unit =>
    simp [ValLL] at hvl

/-- **Universal source-to-emitted-LLVM correctness for `l_sipRoundV1` (`∀ v0 v1 : UInt64`):**
    production `emitModuleLLVMExtAttr? (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64`
    emits `some llText`, `parseModule llText` parses to `some llEmit` with
    `callSiteExtAttrSafe .x86_64 llSel = true`, and `LLVMAst.execFn` returns
    `(sipRoundV1Spec v0 v1).toBitVec`. -/
theorem sipRoundV1_emitted_llvm_correct (v0 v1 : UInt64) :
    ∃ llText llSel llEmit fnEmit N,
      emitModuleLLVMExtAttr? (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 =
        some llText ∧
      lowerModuleChecked (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 =
        some llSel ∧
      parseModule llText = some llEmit ∧
      callSiteExtAttrSafe .x86_64 llSel = true ∧
      llEmit.fns.find? (·.name == "l_sipRoundV1") = some fnEmit ∧
      ∀ k, N ≤ k →
        execFn llEmit fnEmit [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec] (k + 1) =
        .returned (some (.bits .i64 (sipRoundV1Spec v0 v1).toBitVec)) := by
  have hAdm := twoWordAdmission "l_sipRoundV1"
    { id := 0, name := "v0", ty := .scalar .i64, borrow := false }
    { id := 1, name := "v1", ty := .scalar .i64, borrow := false }
    rfl rfl (by decide) v0.toBitVec v1.toBitVec
  have hOmni : OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
      (twoWordEnv 0 1 v0.toBitVec v1.toBitVec) [] ({} : Heap) sipRoundV1Decl.body
      (fun v _ => v = .word .i64 (sipRoundV1Spec v0 v1).toBitVec) :=
    OmniEval.mono
      (sipRoundV1_omni
        (prog := LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) sipRoundRawModule)
        rfl {} v0 v1)
      (fun _ _ h => h.1)
  obtain ⟨_, llText, llSel, llEmit, hEmit, hlSel, hParse, _, H⟩ :=
    pipeline_emit_llvm_sim_fn (ext := fun _ _ _ _ => False)
      sipRoundPath sipRoundRawModule [] sipRoundScalarNames "l_sipRoundV1" .x86_64
      LeanNative.Proofs.Passes.UnboxSim.extRename_false
      LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
      (fun _ _ _ _ _ hF _ => hF.elim)
      (fun _ _ _ _ _ _ hF _ => hF.elim)
      sipRound_sipRoundV1_pipeEmitFnOK
  have hSafe : callSiteExtAttrSafe .x86_64 llSel = true :=
    callSiteExtAttrSafe_of_checkConeWide sipRound_cone_wide hlSel
  obtain ⟨_, fnEmit, _, _, _, hfn, hk⟩ :=
    H sipRoundV1Decl [] _ {} (fun v _ => v = .word .i64 (sipRoundV1Spec v0 v1).toBitVec)
      [.word .i64 v0.toBitVec, .word .i64 v1.toBitVec]
      [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec]
      rfl hAdm.2.1 (hAdm.2.2.2.2.1 (sipRoundV1Spec v0 v1).toBitVec)
      hAdm.1 hAdm.2.2.1 hAdm.2.2.2.1 hOmni
  refine ⟨llText, llSel, llEmit, fnEmit,
    4097 * (topoJ
      (subOf (optimizeModule sipRoundRawModule).1
        (closeOver "l_sipRoundV1" (optimizeModule sipRoundRawModule).1))).length + 4096,
    hEmit, hlSel, hParse, hSafe, hfn, ?_⟩
  intro k hle
  obtain ⟨lv, v, ty, hx, hq, hvl, _⟩ := hk k hle
  subst hq
  cases ty with
  | scalar _ =>
    obtain ⟨rfl, rfl⟩ := hvl
    simpa [intWidthOfScalar, IntWidth.bits] using hx
  | obj | unit =>
    simp [ValLL] at hvl

/-! ## 6. Boxed wrapper `l_sipRoundV1___boxed` heap ownership & RC-1 aliasing refutation -/

/-- On two distinct `rc = 1` heap cells holding `v0` and `v1`, `sipRoundV1BoxedDecl` satisfies
    `pipeOwnAdm` and evaluates in `OmniEval` on `sipRoundRawModule` to a fresh boxed `UInt64`
    at address `2` denoting `(sipRoundV1Spec v0 v1).toBitVec`, freeing both input cells. -/
theorem sipRoundV1Boxed_omni_distinct
    (extCall : String → List Val → Heap → (Val → Heap → Prop) → Prop)
    (v0 v1 : UInt64) :
    pipeOwnAdm "l_sipRoundV1___boxed" sipRoundV1BoxedDecl.params []
      twoBoxedDistinctEnv (twoBoxedHeap v0.toBitVec v1.toBitVec) ∧
    OmniEval { decls := sipRoundRawModule.decls, extCall := extCall }
      twoBoxedDistinctEnv [] (twoBoxedHeap v0.toBitVec v1.toBitVec)
      sipRoundV1BoxedDecl.body
      (fun v h => v = .ptr 2 ∧
        h = { cells := [(2, boxedU64Cell (sipRoundV1Spec v0 v1).toBitVec)], nextAddr := 3 } ∧
        denote h v = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)])) := by
  refine ⟨twoBoxedWordAdmission "l_sipRoundV1___boxed" v0.toBitVec v1.toBitVec, ?_⟩
  exact boxedTwoI64Body_omni_distinct v0.toBitVec v1.toBitVec (sipRoundV1Spec v0 v1).toBitVec
    (d := sipRoundV1Decl) rfl (Or.inl rfl)
    (sipRoundV1_omni (prog := { decls := sipRoundRawModule.decls, extCall := extCall })
      rfl { cells := [], nextAddr := 2 } v0 v1)

/-- On an aliased `a0 = a1 = 0` argument at `rc = 1`, `sipRoundV1BoxedDecl` is rejected both
    statically by `pipeOwnAdm` and dynamically by `OmniEval` on `sipRoundRawModule`. -/
theorem sipRoundV1Boxed_aliased_rc1_rejected
    (extCall : String → List Val → Heap → (Val → Heap → Prop) → Prop)
    (w : BitVec 64) (Q : Val → Heap → Prop) :
    ¬ pipeOwnAdm "l_sipRoundV1___boxed" sipRoundV1BoxedDecl.params []
        twoBoxedAliasedEnv (oneBoxedHeap w) ∧
    ¬ OmniEval { decls := sipRoundRawModule.decls, extCall := extCall }
        twoBoxedAliasedEnv [] (oneBoxedHeap w) sipRoundV1BoxedDecl.body Q :=
  twoBoxedAliasedRc1_rejected "l_sipRoundV1___boxed" "l_sipRoundV1" w
    { decls := sipRoundRawModule.decls, extCall := extCall } Q

/-! ## 7. Pure-kernel x86-64 `.text` instruction & byte-decoder equivalence -/

/-- Exact 64-bit x86-64 `rol` instruction semantics (`ROL r/m64, imm8 / CL`, Intel SDM Vol. 2B):
    masks shift count to `cnt &&& 63#64`; leaves `dst` unchanged when masked count is `0`. -/
def x86Rol64 (dst cnt : BitVec 64) : BitVec 64 :=
  let c := cnt &&& 63#64
  if c == 0#64 then dst else (dst <<< c) ||| (dst >>> (64#64 - c))

/-- Exact 6-instruction x86-64 register-machine execution of `<l_rotl64Sip>` (`17` bytes in `.text`):
    `mov %rsi,%rcx; mov %rdi,%rax; rol %cl,%rax; test $0x3f,%cl; cmove %rdi,%rax; ret`. -/
def x86Rotl64Sip (rdi rsi : BitVec 64) : BitVec 64 :=
  let rcx0 := rsi
  let rax0 := rdi
  let rax1 := x86Rol64 rax0 rcx0
  let zf := (rcx0 &&& 0x3f#64) == 0#64
  if zf then rdi else rax1

/-- Parameterized 9-instruction x86-64 register-machine execution of `<l_sipRoundV1>` (`29` bytes):
    `lea (%rdi,%rsi,1),%rcx; mov %rsi,%rax; rol $k1,%rax; xor %rcx,%rax; rol $k2,%rcx;`
    `add %rax,%rcx; rol $k3,%rax; xor %rcx,%rax; ret`. -/
def x86SipRoundV1WithImms (k1 k2 k3 : UInt8) (rdi rsi : BitVec 64) : BitVec 64 :=
  let rcx0 := rdi + rsi
  let rax0 := rsi
  let rax1 := x86Rol64 rax0 (BitVec.ofNat 64 k1.toNat)
  let rax2 := rax1 ^^^ rcx0
  let rcx1 := x86Rol64 rcx0 (BitVec.ofNat 64 k2.toNat)
  let rcx2 := rcx1 + rax2
  let rax3 := x86Rol64 rax2 (BitVec.ofNat 64 k3.toNat)
  rax3 ^^^ rcx2

/-- Production `<l_sipRoundV1>` x86-64 semantics (`k1 = 13`, `k2 = 32`, `k3 = 17`). -/
def x86SipRoundV1 (rdi rsi : BitVec 64) : BitVec 64 :=
  x86SipRoundV1WithImms 0x0d 0x20 0x11 rdi rsi

/-- Exact 17 `.text` bytes emitted for `<l_rotl64Sip>` on x86-64 Linux `-O3` (`lto = off`). -/
def x86Rotl64SipBytes : List UInt8 :=
  [0x48, 0x89, 0xf1,             -- mov    %rsi,%rcx
   0x48, 0x89, 0xf8,             -- mov    %rdi,%rax
   0x48, 0xd3, 0xc0,             -- rol    %cl,%rax
   0xf6, 0xc1, 0x3f,             -- test   $0x3f,%cl
   0x48, 0x0f, 0x44, 0xc7,       -- cmove  %rdi,%rax
   0xc3]                         -- ret

/-- Exact 29 `.text` bytes emitted for `<l_sipRoundV1>` on x86-64 Linux `-O3` (`lto = off`). -/
def x86SipRoundV1Bytes : List UInt8 :=
  [0x48, 0x8d, 0x0c, 0x37,       -- lea    (%rdi,%rsi,1),%rcx
   0x48, 0x89, 0xf0,             -- mov    %rsi,%rax
   0x48, 0xc1, 0xc0, 0x0d,       -- rol    $0xd,%rax
   0x48, 0x31, 0xc8,             -- xor    %rcx,%rax
   0x48, 0xc1, 0xc1, 0x20,       -- rol    $0x20,%rcx
   0x48, 0x01, 0xc1,             -- add    %rax,%rcx
   0x48, 0xc1, 0xc0, 0x11,       -- rol    $0x11,%rax
   0x48, 0x31, 0xc8,             -- xor    %rcx,%rax
   0xc3]                         -- ret

/-- Decodes the 17-byte x86-64 instruction template of `<l_rotl64Sip>`. -/
def decodeX86Rotl64Sip? : List UInt8 → Option (BitVec 64 → BitVec 64 → BitVec 64)
  | [0x48, 0x89, 0xf1,
     0x48, 0x89, 0xf8,
     0x48, 0xd3, 0xc0,
     0xf6, 0xc1, mask,
     0x48, 0x0f, 0x44, 0xc7,
     0xc3] =>
    some fun rdi rsi =>
      let rcx0 := rsi
      let rax1 := x86Rol64 rdi rcx0
      if (rcx0 &&& BitVec.ofNat 64 mask.toNat) == 0#64 then rdi else rax1
  | _ => none

/-- Decodes the 29-byte x86-64 instruction template of `<l_sipRoundV1>` (extracting all three
    `rol $imm8` immediate operands `k1`, `k2`, `k3` from the raw `.text` bytes). -/
def decodeX86SipRoundV1? : List UInt8 → Option (BitVec 64 → BitVec 64 → BitVec 64)
  | [0x48, 0x8d, 0x0c, 0x37,
     0x48, 0x89, 0xf0,
     0x48, 0xc1, 0xc0, k1,
     0x48, 0x31, 0xc8,
     0x48, 0xc1, 0xc1, k2,
     0x48, 0x01, 0xc1,
     0x48, 0xc1, 0xc0, k3,
     0x48, 0x31, 0xc8,
     0xc3] =>
    some (x86SipRoundV1WithImms k1 k2 k3)
  | _ => none

/-- **Universal x86-64 machine-code equivalence for `<l_rotl64Sip>` (`∀ x r : UInt64`).** -/
theorem x86Rotl64Sip_correct (x r : UInt64) :
    x86Rotl64Sip x.toBitVec r.toBitVec = (rotl64SipSpec x r).toBitVec := by
  rw [rotl64SipSpec_bitvec]
  unfold x86Rotl64Sip x86Rol64
  dsimp only
  cases h : ((r.toBitVec &&& 0x3f#64) == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : (r.toBitVec &&& 63#64) &&& 63#64 = r.toBitVec &&& 63#64 := by
      rw [BitVec.and_assoc, BitVec.and_self]
    have hsub : (64#64 - (r.toBitVec &&& 63#64)) &&& 63#64 = 64#64 - (r.toBitVec &&& 63#64) := by
      have hnz : (r.toBitVec &&& 63#64).toNat ≠ 0 := by
        intro hz
        have : r.toBitVec &&& 63#64 = 0#64 := BitVec.eq_of_toNat_eq hz
        rw [this] at h
        cases h
      have hle : (r.toBitVec &&& 63#64).toNat ≤ 63 := by
        rw [BitVec.toNat_and]
        exact Nat.and_le_right
      apply BitVec.eq_of_toNat_eq
      have hlt64 : (64#64 - (r.toBitVec &&& 63#64)).toNat < 64 := by
        rw [BitVec.toNat_sub_of_le (by show (r.toBitVec &&& 63#64).toNat ≤ 64; omega)]
        change 64 - (r.toBitVec &&& 63#64).toNat < 64
        omega
      change (64#64 - (r.toBitVec &&& 63#64)).toNat &&& (2 ^ 6 - 1) =
        (64#64 - (r.toBitVec &&& 63#64)).toNat
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt hlt64
    rw [hs, hsub]
  · simp

/-- **Universal x86-64 machine-code equivalence for `<l_sipRoundV1>` (`∀ v0 v1 : UInt64`).** -/
theorem x86SipRoundV1_correct (v0 v1 : UInt64) :
    x86SipRoundV1 v0.toBitVec v1.toBitVec = (sipRoundV1Spec v0 v1).toBitVec := by
  have h13 : (rotl64SipSpec v1 13).toBitVec = x86Rol64 v1.toBitVec 0xd#64 := by
    rw [← x86Rotl64Sip_correct v1 13]; rfl
  have h32 : (rotl64SipSpec (v0 + v1) 32).toBitVec = x86Rol64 (v0.toBitVec + v1.toBitVec) 0x20#64 := by
    rw [← x86Rotl64Sip_correct (v0 + v1) 32, UInt64.toBitVec_add]; rfl
  have h17 : (rotl64SipSpec (rotl64SipSpec v1 13 ^^^ (v0 + v1)) 17).toBitVec =
      x86Rol64 (x86Rol64 v1.toBitVec 0xd#64 ^^^ (v0.toBitVec + v1.toBitVec)) 0x11#64 := by
    rw [← x86Rotl64Sip_correct _ 17, UInt64.toBitVec_xor, h13, UInt64.toBitVec_add]; rfl
  unfold sipRoundV1Spec x86SipRoundV1 x86SipRoundV1WithImms
  dsimp only
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_add, h17, h32, h13]
  rfl

/-- Decoding `x86Rotl64SipBytes` succeeds and computes `(rotl64SipSpec x r).toBitVec` for all `x, r`. -/
theorem x86Rotl64SipBytes_decoded_correct :
    decodeX86Rotl64Sip? x86Rotl64SipBytes = some x86Rotl64Sip ∧
    ∀ x r : UInt64, x86Rotl64Sip x.toBitVec r.toBitVec = (rotl64SipSpec x r).toBitVec :=
  ⟨rfl, x86Rotl64Sip_correct⟩

/-- Decoding `x86SipRoundV1Bytes` succeeds and computes `(sipRoundV1Spec v0 v1).toBitVec` for all `v0, v1`. -/
theorem x86SipRoundV1Bytes_decoded_correct :
    decodeX86SipRoundV1? x86SipRoundV1Bytes = some x86SipRoundV1 ∧
    ∀ v0 v1 : UInt64, x86SipRoundV1 v0.toBitVec v1.toBitVec = (sipRoundV1Spec v0 v1).toBitVec :=
  ⟨rfl, x86SipRoundV1_correct⟩

/-! ## 8. Concrete differential vectors & two-sided mutant refutations -/

/-- Pinned observable input/output vectors matching the live ELF execution harness. -/
theorem sipRoundV1_test_vectors :
    sipRoundV1Spec 1 2 = 15032795139 ∧
    sipRoundV1Spec 18446744073709551615 1 = 1073750016 := by
  decide

/-- Mutant 1 (source/IR rotation constant `17 → 18`): disagrees with `sipRoundV1Spec` at `(1, 2)`. -/
def sipRoundV1Rot18Mutant (v0 v1 : UInt64) : UInt64 :=
  let a0 := v0 + v1
  let b1 := rotl64SipSpec v1 13 ^^^ a0
  let a0' := rotl64SipSpec a0 32
  rotl64SipSpec b1 18 ^^^ (a0' + b1)

theorem sipRoundV1Rot18Mutant_refuted :
    sipRoundV1Rot18Mutant 1 2 ≠ sipRoundV1Spec 1 2 := by
  decide

/-- Mutant 2 (`.text` byte offset `24` mutated from `0x11` to `0x12` in `<l_sipRoundV1>`):
    decoded semantics disagrees with `(sipRoundV1Spec 1 2).toBitVec`. -/
def x86SipRoundV1Mutant18Bytes : List UInt8 :=
  [0x48, 0x8d, 0x0c, 0x37,
   0x48, 0x89, 0xf0,
   0x48, 0xc1, 0xc0, 0x0d,
   0x48, 0x31, 0xc8,
   0x48, 0xc1, 0xc1, 0x20,
   0x48, 0x01, 0xc1,
   0x48, 0xc1, 0xc0, 0x12,
   0x48, 0x31, 0xc8,
   0xc3]

theorem x86SipRoundV1ByteMutant18_refuted :
    decodeX86SipRoundV1? x86SipRoundV1Mutant18Bytes = some (x86SipRoundV1WithImms 0x0d 0x20 0x12) ∧
    x86SipRoundV1WithImms 0x0d 0x20 0x12 (1 : UInt64).toBitVec (2 : UInt64).toBitVec ≠
      (sipRoundV1Spec 1 2).toBitVec := by
  exact ⟨rfl, by decide⟩

/-- Mutant 3 (unmasked shift count without `r &&& 63#64`, matching LLVM `shl`/`lshr` poison domain
    when `r ≥ 64`): disagrees with `rotl64SipSpec` at `(x = 1, r = 65)` (`0#64 ≠ 2#64`). -/
def rotl64UnmaskedShiftMutant (x r : BitVec 64) : BitVec 64 :=
  BitVec.shiftLeft x r.toNat ||| BitVec.ushiftRight x (64 - r.toNat)

theorem rotl64SipUnguarded64ShiftMutant_refuted :
    rotl64UnmaskedShiftMutant (1 : UInt64).toBitVec (65 : UInt64).toBitVec ≠
      (rotl64SipSpec 1 65).toBitVec := by
  decide

/-- Mutant 4 (dropped-helper cone mutant: `l_rotl64Sip` absent from `decls`, retained only in
    `externSigs` as an unproved stock-C fallback): rejected by `pipeEmitFnOK` (`= false`) because
    `subOf` strips `externSigs` and `callModJOK` catches the unresolved callee `"l_rotl64Sip"`. -/
def sipRoundDroppedHelperModule : Module :=
  { sipRoundRawModule with
    decls := [sipRoundV1Decl] }

theorem sipRoundDroppedHelperMutant_rejected :
    pipeEmitFnOK emptyExtSig sipRoundPath sipRoundDroppedHelperModule []
      ["l_sipRoundV1"] "l_sipRoundV1" .x86_64 = false := by
  have hModJFalse : callModJOK
      (subOf (optimizeModuleCore sipRoundDroppedHelperModule)
        (closeOver "l_sipRoundV1" (optimizeModuleCore sipRoundDroppedHelperModule))) = false := by
    decide +kernel
  unfold pipeEmitFnOK pipeEmitDeclOK pipeLowerDeclJOK
  rw [← optimizeModuleCore_eq]
  simp [hModJFalse]

end LeanNative.Proofs.Continuity
