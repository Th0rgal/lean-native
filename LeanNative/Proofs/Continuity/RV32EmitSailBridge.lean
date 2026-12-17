import LeanNative.Proofs.Continuity.SipRoundSlice
import LeanNative.Proofs.Lowering.PipeLowerDecl
import LeanNative.Proofs.RV32Scalar
import LeanNative.Proofs.RV32ScalarTactic

/-!
# RV32 Kernels LNIR0 → Emitted LLVM → `RV32Scalar.FirstExit` ELF Bridge (`RV32EmitSailBridge`)

Certifies the `LeanNative/Tests/RV32Kernels.lean` vertical slice for `mix`, `difference`, and
`maskedRotate`.

## Scope and Trust Boundary

This module bridges `LNIR0` (`OmniEval`) -> `emitModuleLLVMExtAttr? _ .riscv64` -> parsed
`LLVMAst.execFn` directly to `LeanNative.RV32Scalar.FirstExit` (`RV32Memory.run` over the
`clang-18 --target=riscv32-unknown-elf` static ELF `.text` bytes in `LeanNative.Proofs.RV32Images`:
`mixPC`/`mixBytes`, `differencePC`/`differenceBytes`, `maskedRotatePC`/`maskedRotateBytes`).
The downstream `RV32Scalar.FirstExit -> Sail RV32IMAC` refinement lives in `verification/rv32-sail`.

Specifically, this module proves:

1. **Exact 30-declaration ingested `LNIR0.Module` (`rv32KernelsRawModule`)** matching live
   `LCNFIngest.ingestLocalImpureModule` (verified at elaboration time with `IngestCert.validateDecl`
   in `LeanNative.Tests.WaveT5bRV32BridgeSpecLock`).
2. **Kernel-checked emission admissibility** (`pipeEmitFnOK` at `.riscv64`) for
   `"l_LeanNative_RV32Kernels_mix"`, `"l_LeanNative_RV32Kernels_difference"`, and
   `"l_LeanNative_RV32Kernels_maskedRotate"` via shared cone witnesses.
3. **Universal `OmniEval` semantics** for all `x y : UInt32` and arbitrary heaps `h : Heap`.
4. **Genuine cross-semantic composition on admitted initial RV32 states**: for every `x y : UInt32`,
   admitted initial RV32 CPU state `s` (`s.pc = pc`, `s.regs 10 = x`, `s.regs 11 = y`,
   `RV32Scalar.aligned imageUsesRVC (s.regs 1)`, `RV32Scalar.image pc bytes (s.regs 1) = none`),
   loaded `fetch`, `allowed`, and `data`, exposes together:
   - `LNIR0` `OmniEval` returning `rv32I32Obs` for the kernel specification value,
   - parsed emitted `LLVMAst.execFn` returning `.returned (some (.bits .i32 res.toBitVec))`,
   - `RV32Memory.run fetch allowed steps ⟨s, data⟩ = some ⟨s', data⟩` exiting first at `s.regs 1`,
   - explicit cross-semantic equality `res = s'.regs 10` (`= s'.read 10` = spec value),
   - plus concrete non-vacuity initial-state witnesses showing the RV32 initial-state hypotheses
     are satisfiable.
5. **Binary-mutation negative control**: flipping the conditional branch byte of `differenceBytes`
   (`0x66 -> 0x76`, `bltu -> bgeu`) refutes `FirstExit imageUsesRVC`.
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
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.AiPccJoinProofs (obsClosed_word)
open LeanNative.Proofs.Lowering.LowerSim

/-! ## 1. Exact ingested `LNIR0.Module` (`rv32KernelsRawModule`) -/

/-- Canonical repository path of `RV32Kernels.lean`. -/
def rv32KernelsPath : String :=
  "LeanNative/Tests/RV32Kernels.lean"

/-- The generated `___boxed` wrapper body emitted by `LCNFIngest` for a two-`i32` scalar kernel. -/
def rv32BoxedTwoI32Body (callee : String) : Code :=
  .letOp 2 (.scalar .i32) (.unbox .i32) [0] <|
  .rcDec 0 1 <|
  .letOp 3 (.scalar .i32) (.unbox .i32) [1] <|
  .rcDec 1 1 <|
  .call 4 (.scalar .i32) callee [2, 3] <|
  .letOp 5 .obj (.box .i32) [4] <|
  .ret 5

/-- The exact `___boxed` wrapper `Decl` for a two-`i32` scalar kernel. -/
def rv32BoxedDecl (name callee : String) (p0 : String := "x") (p1 : String := "y") : Decl :=
  { name := name
    params := [{ id := 0, name := p0, ty := .obj, borrow := false },
               { id := 1, name := p1, ty := .obj, borrow := false }]
    retTy := .obj
    recursive := false
    body := rv32BoxedTwoI32Body callee }

/-- The exact two-`i32` scalar parameter list (`x`, `y`). -/
def rv32I32Params : List Param :=
  [{ id := 0, name := "x", ty := .scalar .i32, borrow := false },
   { id := 1, name := "y", ty := .scalar .i32, borrow := false }]

/-- The exact two-`i32` scalar parameter list (`acc`, `count`). -/
def rv32AccCountParams : List Param :=
  [{ id := 0, name := "acc", ty := .scalar .i32, borrow := false },
   { id := 1, name := "count", ty := .scalar .i32, borrow := false }]

/-- The exact two-`i32` scalar `Decl` header. -/
def rv32I32Decl (name : String) (recursive : Bool) (body : Code)
    (params : List Param := rv32I32Params) : Decl :=
  { name := name
    params := params
    retTy := .scalar .i32
    recursive := recursive
    body := body }

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_mix`. -/
def rv32MixDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_mix" false
    (.letOp 2 (.scalar .i32) (.bxor .i32) [0, 1]
      (.letLit 3 (.scalar .i32) (.word .i32 0x7#64)
        (.letOp 4 (.scalar .i32) (.shl .i32) [2, 3]
          (.letOp 5 (.scalar .i32) (.add .i32) [4, 0] (.ret 5)))))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_mix2`. -/
def rv32Mix2Decl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_mix2" false
    (.letOp 2 (.scalar .i32) (.add .i32) [0, 1]
      (.letLit 3 (.scalar .i32) (.word .i32 0x3#64)
        (.letOp 4 (.scalar .i32) (.lshr .i32) [2, 3]
          (.letOp 5 (.scalar .i32) (.bxor .i32) [4, 1] (.ret 5)))))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_product`. -/
def rv32ProductDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_product" false
    (.letOp 2 (.scalar .i32) (.mul .i32) [0, 1] (.ret 2))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_minimum`. -/
def rv32MinimumDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_minimum" false
    (.letOp 2 (.scalar .i1) (.ule .i32) [0, 1]
      (.letOp 3 (.scalar .i8) (.zext .i1 .i8) [2]
        (.cases 3 [.litAlt (.word .i8 0x0#64) (.ret 1),
                   .litAlt (.word .i8 0x1#64) (.ret 0)] none)))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_maximum`. -/
def rv32MaximumDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_maximum" false
    (.letOp 2 (.scalar .i1) (.ule .i32) [0, 1]
      (.letOp 3 (.scalar .i8) (.zext .i1 .i8) [2]
        (.cases 3 [.litAlt (.word .i8 0x0#64) (.ret 0),
                   .litAlt (.word .i8 0x1#64) (.ret 1)] none)))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_difference`. -/
def rv32DifferenceDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_difference" false
    (.letOp 2 (.scalar .i1) (.ult .i32) [0, 1]
      (.letOp 3 (.scalar .i8) (.zext .i1 .i8) [2]
        (.cases 3
          [.litAlt (.word .i8 0x0#64) (.letOp 4 (.scalar .i32) (.sub .i32) [0, 1] (.ret 4)),
           .litAlt (.word .i8 0x1#64) (.letOp 5 (.scalar .i32) (.sub .i32) [1, 0] (.ret 5))]
          none)))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_cappedSum`. -/
def rv32CappedSumDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_cappedSum" false
    (.letLit 2 (.scalar .i32) (.word .i32 0x7#64)
      (.letOp 3 (.scalar .i32) (.add .i32) [0, 2]
        (.letOp 4 (.scalar .i1) (.ule .i32) [3, 1]
          (.letOp 5 (.scalar .i8) (.zext .i1 .i8) [4]
            (.cases 5 [.litAlt (.word .i8 0x0#64) (.ret 1),
                       .litAlt (.word .i8 0x1#64) (.ret 3)] none)))))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_mixedMax`. -/
def rv32MixedMaxDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_mixedMax" false
    (.letOp 2 (.scalar .i32) (.add .i32) [0, 1]
      (.letOp 3 (.scalar .i32) (.bxor .i32) [0, 1]
        (.letOp 4 (.scalar .i1) (.ule .i32) [2, 3]
          (.letOp 5 (.scalar .i8) (.zext .i1 .i8) [4]
            (.cases 5 [.litAlt (.word .i8 0x0#64) (.ret 2),
                       .litAlt (.word .i8 0x1#64) (.ret 3)] none)))))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_rotate`. -/
def rv32RotateDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_rotate" false
    (.letOp 2 (.scalar .i32) (.shl .i32) [0, 1]
      (.letLit 3 (.scalar .i32) (.word .i32 0x20#64)
        (.letOp 4 (.scalar .i32) (.sub .i32) [3, 1]
          (.letOp 5 (.scalar .i32) (.lshr .i32) [0, 4]
            (.letOp 6 (.scalar .i32) (.bor .i32) [2, 5] (.ret 6))))))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_maskedRotate`. -/
def rv32MaskedRotateDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_maskedRotate" false
    (.letLit 2 (.scalar .i32) (.word .i32 0x1f#64)
      (.letOp 3 (.scalar .i32) (.band .i32) [1, 2]
        (.letOp 4 (.scalar .i32) (.shl .i32) [0, 3]
          (.letLit 5 (.scalar .i32) (.word .i32 0x20#64)
            (.letOp 6 (.scalar .i32) (.sub .i32) [5, 3]
              (.letOp 7 (.scalar .i32) (.lshr .i32) [0, 6]
                (.letOp 8 (.scalar .i32) (.bor .i32) [4, 7] (.ret 8))))))))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_reorder`. -/
def rv32ReorderDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_reorder" false
    (.letLit 2 (.scalar .i32) (.word .i32 0x11#64)
      (.letOp 3 (.scalar .i32) (.add .i32) [0, 2]
        (.letOp 4 (.scalar .i32) (.add .i32) [3, 1] (.ret 4))))

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_foldDown`. -/
def rv32FoldDownDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_foldDown" true
    (.letLit 2 (.scalar .i32) (.word .i32 0x0#64)
      (.letOp 3 (.scalar .i1) (.eq .i32) [1, 2]
        (.letOp 4 (.scalar .i8) (.zext .i1 .i8) [3]
          (.cases 4
            [.litAlt (.word .i8 0x0#64)
               (.letOp 5 (.scalar .i32) (.bxor .i32) [0, 1]
                 (.letLit 6 (.scalar .i32) (.word .i32 0x7#64)
                   (.letOp 7 (.scalar .i32) (.add .i32) [5, 6]
                     (.letLit 8 (.scalar .i32) (.word .i32 0x1#64)
                       (.letOp 9 (.scalar .i32) (.sub .i32) [1, 8]
                         (.call 10 (.scalar .i32) "l_LeanNative_RV32Kernels_foldDown" [7, 9]
                           (.ret 10))))))),
             .litAlt (.word .i8 0x1#64) (.ret 0)]
            none))))
    rv32AccCountParams

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_hashDown`. -/
def rv32HashDownDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_hashDown" true
    (.letLit 2 (.scalar .i32) (.word .i32 0x0#64)
      (.letOp 3 (.scalar .i1) (.eq .i32) [1, 2]
        (.letOp 4 (.scalar .i8) (.zext .i1 .i8) [3]
          (.cases 4
            [.litAlt (.word .i8 0x0#64)
               (.letLit 5 (.scalar .i32) (.word .i32 0x5#64)
                 (.letOp 6 (.scalar .i32) (.shl .i32) [0, 5]
                   (.letOp 7 (.scalar .i32) (.bxor .i32) [6, 1]
                     (.letLit 8 (.scalar .i32) (.word .i32 0x1#64)
                       (.letOp 9 (.scalar .i32) (.sub .i32) [1, 8]
                         (.call 10 (.scalar .i32) "l_LeanNative_RV32Kernels_hashDown" [7, 9]
                           (.ret 10))))))),
             .litAlt (.word .i8 0x1#64) (.ret 0)]
            none))))
    rv32AccCountParams

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_seededFold`. -/
def rv32SeededFoldDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_seededFold" false
    (.letLit 2 (.scalar .i32) (.word .i32 0x11#64)
      (.letOp 3 (.scalar .i32) (.add .i32) [0, 2]
        (.call 4 (.scalar .i32) "l_LeanNative_RV32Kernels_foldDown" [3, 1] (.ret 4))))
    rv32AccCountParams

/-- Exact ingested declaration `l_LeanNative_RV32Kernels_boundedHash`. -/
def rv32BoundedHashDecl : Decl :=
  rv32I32Decl "l_LeanNative_RV32Kernels_boundedHash" false
    (.letLit 2 (.scalar .i32) (.word .i32 0x2a#64)
      (.letOp 3 (.scalar .i32) (.bxor .i32) [0, 2]
        (.letLit 4 (.scalar .i32) (.word .i32 0xff#64)
          (.letOp 5 (.scalar .i32) (.band .i32) [1, 4]
            (.call 6 (.scalar .i32) "l_LeanNative_RV32Kernels_hashDown" [3, 5] (.ret 6))))))
    rv32AccCountParams

/-- Exact `externSigs` table emitted by `ingestLocalImpureModule` on `RV32Kernels.lean`. -/
def rv32KernelsExternSigs : List (String × List LNIRType × LNIRType) :=
  [("l_LeanNative_RV32Kernels_hashDown", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_foldDown", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_mix2", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_mix", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_cappedSum", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_minimum", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_seededFold", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_maximum", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_reorder", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_difference", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_mixedMax", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_product", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_rotate", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_maskedRotate", [.scalar .i32, .scalar .i32], .scalar .i32),
   ("l_LeanNative_RV32Kernels_boundedHash", [.scalar .i32, .scalar .i32], .scalar .i32)]

/-- Exact 30-declaration `LNIR0.Module` produced by `ingestLocalImpureModule` on `RV32Kernels.lean`. -/
def rv32KernelsRawModule : Module :=
  { moduleName := rv32KernelsPath
    decls := [rv32BoundedHashDecl,
              rv32BoxedDecl "l_LeanNative_RV32Kernels_foldDown___boxed" "l_LeanNative_RV32Kernels_foldDown" "acc" "count",
              rv32BoxedDecl "l_LeanNative_RV32Kernels_mix2___boxed" "l_LeanNative_RV32Kernels_mix2",
              rv32BoxedDecl "l_LeanNative_RV32Kernels_mix___boxed" "l_LeanNative_RV32Kernels_mix",
              rv32BoxedDecl "l_LeanNative_RV32Kernels_cappedSum___boxed" "l_LeanNative_RV32Kernels_cappedSum",
              rv32DifferenceDecl,
              rv32BoxedDecl "l_LeanNative_RV32Kernels_minimum___boxed" "l_LeanNative_RV32Kernels_minimum",
              rv32BoxedDecl "l_LeanNative_RV32Kernels_seededFold___boxed" "l_LeanNative_RV32Kernels_seededFold" "acc" "count",
              rv32BoxedDecl "l_LeanNative_RV32Kernels_maximum___boxed" "l_LeanNative_RV32Kernels_maximum",
              rv32MixedMaxDecl,
              rv32BoxedDecl "l_LeanNative_RV32Kernels_reorder___boxed" "l_LeanNative_RV32Kernels_reorder",
              rv32MinimumDecl,
              rv32SeededFoldDecl,
              rv32BoxedDecl "l_LeanNative_RV32Kernels_difference___boxed" "l_LeanNative_RV32Kernels_difference",
              rv32MaximumDecl,
              rv32ProductDecl,
              rv32ReorderDecl,
              rv32HashDownDecl,
              rv32BoxedDecl "l_LeanNative_RV32Kernels_mixedMax___boxed" "l_LeanNative_RV32Kernels_mixedMax",
              rv32BoxedDecl "l_LeanNative_RV32Kernels_product___boxed" "l_LeanNative_RV32Kernels_product",
              rv32FoldDownDecl,
              rv32BoxedDecl "l_LeanNative_RV32Kernels_rotate___boxed" "l_LeanNative_RV32Kernels_rotate",
              rv32BoxedDecl "l_LeanNative_RV32Kernels_maskedRotate___boxed" "l_LeanNative_RV32Kernels_maskedRotate",
              rv32Mix2Decl,
              rv32BoxedDecl "l_LeanNative_RV32Kernels_boundedHash___boxed" "l_LeanNative_RV32Kernels_boundedHash" "acc" "count",
              rv32CappedSumDecl,
              rv32MaskedRotateDecl,
              rv32RotateDecl,
              rv32MixDecl,
              rv32BoxedDecl "l_LeanNative_RV32Kernels_hashDown___boxed" "l_LeanNative_RV32Kernels_hashDown" "acc" "count"]
    externSigs := rv32KernelsExternSigs
    constReads := [] }

/-- Scalar declaration list of `rv32KernelsRawModule` for `pipeOwnOK`. -/
def rv32KernelsScalarNames : List String :=
  ["l_LeanNative_RV32Kernels_mix", "l_LeanNative_RV32Kernels_difference",
   "l_LeanNative_RV32Kernels_maskedRotate"]

/-! ## 2. Shared cone witnesses & `pipeEmitFnOK` at `.riscv64` -/

/-- Empty external ownership signature (`RV32Kernels.lean` has no external calls). -/
def rv32EmptyExtSig : Sig := fun _ _ => ([], false)

/-- Shared scalar cone check at `.riscv64` (`callSiteExtAttrSafe`, `checkWellFormed`, `wideLLVMSigs`). -/
def rv32CheckConeWide (raw : Module) (fb : List (String × String)) : Bool :=
  let opt := optimizeModuleCore raw
  let kept := (fastCone opt.externSigs (opt.decls.length + 1) opt.decls fb).1
  let coneMod : Module := { moduleName := "cone", decls := kept, externSigs := opt.externSigs }
  match assembleModule coneMod .riscv64 with
  | none => false
  | some ll => callSiteExtAttrSafe .riscv64 ll && checkWellFormed ll && wideLLVMSigs ll

/-- Fast per-declaration checks at `.riscv64` once the shared cone witness holds. -/
def rv32FastFnChecksOnly (extSig : Sig) (raw : Module)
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

/-- Transports `callSiteExtAttrSafe .riscv64` from `rv32CheckConeWide` to the lowered `selected` module. -/
theorem rv32_callSiteExtAttrSafe_of_checkConeWide {raw : Module} {fb : List (String × String)}
    {filePath : String} {llSel : LLVMModule}
    (hCone : rv32CheckConeWide raw fb = true)
    (hlSel : lowerModuleChecked (selected filePath raw fb .riscv64) .riscv64 = some llSel) :
    callSiteExtAttrSafe .riscv64 llSel = true := by
  unfold rv32CheckConeWide at hCone
  dsimp only at hCone
  let opt := optimizeModuleCore raw
  let kept := (fastCone opt.externSigs (opt.decls.length + 1) opt.decls fb).1
  let coneMod : Module := { moduleName := "cone", decls := kept, externSigs := opt.externSigs }
  cases ha : assembleModule coneMod .riscv64 with
  | none =>
    rw [ha] at hCone
    cases hCone
  | some ll =>
    rw [ha] at hCone
    dsimp only at hCone
    simp only [Bool.and_eq_true] at hCone
    have hConeChecked : lowerModuleChecked coneMod .riscv64 = some ll := by
      simp [lowerModuleChecked, ha, verifyModuleRoundtrip_of_checkWellFormed hCone.1.2]
    have hConeEq := closeNativeCone_eq_fastCone .riscv64 opt.externSigs
      (opt.decls.length + 1) opt.decls fb (by rw [hConeChecked]; rfl)
    have hSelDecls : (selected filePath raw fb .riscv64).decls = coneMod.decls := by
      show (closeNativeCone .riscv64 opt.externSigs
        (fun c => (lowerModuleChecked c .riscv64).isSome)
        (opt.decls.length + 1) opt.decls fb).1 = kept
      rw [hConeEq]
    have hAssmSel : assembleModule (selected filePath raw fb .riscv64) .riscv64 = some ll := by
      unfold assembleModule at ha ⊢
      rw [hSelDecls]
      exact ha
    simp only [lowerModuleChecked, hAssmSel, Option.bind,
      verifyModuleRoundtrip_of_checkWellFormed hCone.1.2, Option.some.injEq] at hlSel
    subst hlSel
    exact hCone.1.1

/-- Combines `rv32FastFnChecksOnly` with `rv32CheckConeWide` to discharge `pipeEmitFnOK` at `.riscv64`. -/
theorem rv32_pipeEmitFnOK_of_shared_cone {extSig : Sig} {raw : Module}
    {fb : List (String × String)} {S : List String} {fn : String}
    (filePath : String)
    (hFn : rv32FastFnChecksOnly extSig raw fb S fn = true)
    (hCone : rv32CheckConeWide raw fb = true) :
    pipeEmitFnOK extSig filePath raw fb S fn .riscv64 = true := by
  apply pipeEmitFnOK_of_fast
  unfold fastPipeEmitFnOK
  unfold rv32FastFnChecksOnly at hFn
  unfold rv32CheckConeWide at hCone
  dsimp only at hFn hCone ⊢
  simp only [Bool.and_eq_true] at hFn ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hFn
  have hArch : (TargetArch.riscv64 != TargetArch.hostUnknown) = true := rfl
  refine ⟨hArch, ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ?_⟩⟩
  cases ha : assembleModule
      { moduleName := "cone"
        decls := (fastCone (optimizeModuleCore raw).externSigs
          ((optimizeModuleCore raw).decls.length + 1) (optimizeModuleCore raw).decls fb).1
        externSigs := (optimizeModuleCore raw).externSigs } .riscv64 with
  | none =>
    rw [ha] at hCone
    cases hCone
  | some ll =>
    rw [ha] at hCone
    dsimp only at hCone ⊢
    simp only [Bool.and_eq_true] at hCone
    simp [hCone.1.2, hCone.2]

/-- Single shared kernel-checked cone witness for `rv32KernelsRawModule` at `.riscv64`. -/
theorem rv32Kernels_cone_wide : rv32CheckConeWide rv32KernelsRawModule [] = true := by
  decide +kernel

/-- Kernel-checked `pipeEmitFnOK` for `"l_LeanNative_RV32Kernels_mix"` at `.riscv64`. -/
theorem rv32_mix_pipeEmitFnOK :
    pipeEmitFnOK rv32EmptyExtSig rv32KernelsPath rv32KernelsRawModule [] rv32KernelsScalarNames
      "l_LeanNative_RV32Kernels_mix" .riscv64 = true :=
  rv32_pipeEmitFnOK_of_shared_cone rv32KernelsPath (by decide +kernel) rv32Kernels_cone_wide

/-- Kernel-checked `pipeEmitFnOK` for `"l_LeanNative_RV32Kernels_difference"` at `.riscv64`. -/
theorem rv32_difference_pipeEmitFnOK :
    pipeEmitFnOK rv32EmptyExtSig rv32KernelsPath rv32KernelsRawModule [] rv32KernelsScalarNames
      "l_LeanNative_RV32Kernels_difference" .riscv64 = true :=
  rv32_pipeEmitFnOK_of_shared_cone rv32KernelsPath (by decide +kernel) rv32Kernels_cone_wide

/-- Kernel-checked `pipeEmitFnOK` for `"l_LeanNative_RV32Kernels_maskedRotate"` at `.riscv64`. -/
theorem rv32_maskedRotate_pipeEmitFnOK :
    pipeEmitFnOK rv32EmptyExtSig rv32KernelsPath rv32KernelsRawModule [] rv32KernelsScalarNames
      "l_LeanNative_RV32Kernels_maskedRotate" .riscv64 = true :=
  rv32_pipeEmitFnOK_of_shared_cone rv32KernelsPath (by decide +kernel) rv32Kernels_cone_wide

/-! ## 3. Universal `OmniEval` semantics, `i32` admission, and end-to-end bridge -/

def rv32I32Env (x y : BitVec 64) : VarEnv :=
  (VarEnv.bind [] 0 (.word .i32 x)).bind 1 (.word .i32 y)

def rv32I32Obs (target : BitVec 64) : Val → Heap → Prop :=
  fun v _ => ∃ b : BitVec 64, v = .word .i32 b ∧ ScalarTy.i32.clamp b = ScalarTy.i32.clamp target

theorem rv32I32Obs_closed (target : BitVec 64) : ObsClosed [] (rv32I32Obs target) := by
  intro v1 h1 v2 h2 hE hQ
  obtain ⟨b1, rfl, hb1⟩ := hQ
  have hE' : ObsEquiv [] (.word .i32 b1) h1 v2 h2 := hE
  simp only [ObsEquiv, observe, List.map_nil, Prod.mk.injEq, and_true] at hE'
  cases v2 with
  | word ty b2 =>
    simp only [denote, denoteAux, Option.some.injEq, ValTree.word.injEq] at hE'
    obtain ⟨rfl, hb2⟩ := hE'
    exact ⟨b2, rfl, hb2.symm.trans hb1⟩
  | imm _ | unit => simp [denote, denoteAux] at hE'
  | ptr a =>
    simp only [denote, denoteAux] at hE'
    cases hl : h2.lookup? a with
    | none => simp [hl] at hE'
    | some o =>
      cases hc : denoteListAux h2.cells.length h2 o.objs with
      | none => simp [hl, hc] at hE'
      | some cs => simp [hl, hc] at hE'

theorem tr32_ofNat_u32 (u : UInt32) : tr ScalarTy.i32 (BitVec.ofNat 64 u.toNat) = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [tr_toNat, BitVec.toNat_ofNat, show W ScalarTy.i32 = 32 from rfl]
  have hlt : u.toNat < 2^32 := u.toBitVec.isLt
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64), Nat.mod_eq_of_lt hlt]
  rfl

theorem tr_i32_ofNat_u32 (u : UInt32) :
    tr ScalarTy.i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 u.toNat)) = u.toBitVec := by
  rw [tr_clamp]; exact tr32_ofNat_u32 u

theorem tr_i32_shl (a b : BitVec 64) :
    tr ScalarTy.i32 (ScalarTy.i32.clamp ((ScalarTy.i32.clamp a) <<< (b &&& ScalarTy.i32.shiftMask64)))
      = (a.setWidth 32) <<< ((b.setWidth 32) &&& (0x1F#32 : BitVec 32)) := by
  have h := tr_shl ScalarTy.i32 a b
  have hb : tr ScalarTy.i32 b &&& BitVec.ofNat (W ScalarTy.i32) (W ScalarTy.i32 - 1) = (b.setWidth 32) &&& (0x1F#32 : BitVec 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [amt_toNat]
    change (b &&& 31#64).toNat = (b.setWidth 32 &&& 31#32).toNat
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth]
    rw [show (31#64).toNat = 31 from rfl, show (31#32).toNat = 31 from rfl]
    exact (and_mod_pow b.toNat 31 32 (by decide)).symm
  rw [hb] at h
  exact h

theorem tr_i32_lshr (a b : BitVec 64) :
    tr ScalarTy.i32 (ScalarTy.i32.clamp ((ScalarTy.i32.clamp a) >>> (b &&& ScalarTy.i32.shiftMask64)))
      = (a.setWidth 32) >>> ((b.setWidth 32) &&& (0x1F#32 : BitVec 32)) := by
  have h := tr_lshr ScalarTy.i32 a b
  have hb : tr ScalarTy.i32 b &&& BitVec.ofNat (W ScalarTy.i32) (W ScalarTy.i32 - 1) = (b.setWidth 32) &&& (0x1F#32 : BitVec 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [amt_toNat]
    change (b &&& 31#64).toNat = (b.setWidth 32 &&& 31#32).toNat
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth]
    rw [show (31#64).toNat = 31 from rfl, show (31#32).toNat = 31 from rfl]
    exact (and_mod_pow b.toNat 31 32 (by decide)).symm
  rw [hb] at h
  exact h

theorem shl7_eq (a : BitVec 64) :
    tr ScalarTy.i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp a <<< (0x7#64 &&& ScalarTy.i32.shiftMask64)))
      = (tr ScalarTy.i32 a) <<< (7 : BitVec 32) := by
  rw [tr_i32_shl]
  rfl

theorem mix_tr_eq (x y : UInt32) :
    tr ScalarTy.i32 (ScalarTy.i32.clamp
        (ScalarTy.i32.clamp
          ((ScalarTy.i32.clamp
              ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) ^^^ (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))))
            <<< (0x7#64 &&& ScalarTy.i32.shiftMask64))
          + ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)))
      = (LeanNative.RV32Kernels.mix x y).toBitVec := by
  have hx : tr ScalarTy.i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) = x.toBitVec := tr_i32_ofNat_u32 x
  have hy : tr ScalarTy.i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) = y.toBitVec := tr_i32_ofNat_u32 y
  have hxor : tr ScalarTy.i32
      ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) ^^^ (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
      = x.toBitVec ^^^ y.toBitVec := by
    rw [← tr_clamp, tr_xor, hx, hy]; rfl
  rw [tr_add]
  have hsh : tr ScalarTy.i32 (ScalarTy.i32.clamp
      ((ScalarTy.i32.clamp
          ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) ^^^ (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))))
        <<< (0x7#64 &&& ScalarTy.i32.shiftMask64)))
      = (x.toBitVec ^^^ y.toBitVec) <<< 7 := by
    rw [shl7_eq]
    exact congrArg (fun z => z <<< (7 : BitVec 32)) hxor
  rw [hsh, hx]
  rw [LeanNative.RV32Kernels.mix]
  rw [UInt32.toBitVec_add]
  change (x.toBitVec ^^^ y.toBitVec) <<< 7 + x.toBitVec = _
  rw [UInt32.toBitVec_shiftLeft]
  rw [UInt32.toBitVec_xor]
  have h7' : (7 : UInt32).toBitVec = 7#32 := rfl
  rw [h7']
  rfl
theorem rv32Mix_omni (prog : ProgEnv) (h : Heap) (x y : UInt32) :
    OmniEval prog (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) [] h rv32MixDecl.body
      (rv32I32Obs (BitVec.ofNat 64 (LeanNative.RV32Kernels.mix x y).toNat)) := by
  have hx : (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))).lookup? 0 = some (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))) := by
    simp [rv32I32Env, lookup_bind]
  have hy : (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))).lookup? 1 = some (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) := by
    simp [rv32I32Env, lookup_bind]
  have hc7 : ScalarTy.i32.clamp (0x7#64) = 0x7#64 := by decide
  have hX : ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) ^^^ (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) = (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) ^^^ ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) := rfl
  refine OmniEval.letOp (argVals := [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)), .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))])
      (v := .word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) ^^^ ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))) (by simp [hx, hy]) ?_ ?_
  · simp [evalPrimOp]
  · refine OmniEval.letLit ?_
    refine OmniEval.letOp (argVals := [.word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) ^^^ ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))), .word .i32 (0x7#64)])
      (v := .word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) ^^^ ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) <<< (0x7#64 &&& ScalarTy.i32.shiftMask64)))) (by simp [rv32I32Env, lookup_bind, evalLit, hc7]) ?_ ?_
    · simp [evalPrimOp, clamp_idem]
    · refine OmniEval.letOp (argVals := [.word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) ^^^ ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) <<< (0x7#64 &&& ScalarTy.i32.shiftMask64))), .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))])
        (v := .word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) ^^^ ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) <<< (0x7#64 &&& ScalarTy.i32.shiftMask64)) + ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)))) (by simp [rv32I32Env, lookup_bind]) ?_ ?_
      · simp [evalPrimOp]
      · refine OmniEval.ret (v := .word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) ^^^ ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) <<< (0x7#64 &&& ScalarTy.i32.shiftMask64)) + ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)))) (by simp [rv32I32Env, lookup_bind])
            (by simp [valWellFormed]) <| ⟨ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) ^^^ ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) <<< (0x7#64 &&& ScalarTy.i32.shiftMask64)) + ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)), rfl, ?_⟩
        rw [clamp_eq_iff]
        exact (mix_tr_eq x y).trans (tr32_ofNat_u32 (LeanNative.RV32Kernels.mix x y)).symm

theorem i32_clamp_ofNat_toNat (u : UInt32) : (ScalarTy.i32.clamp (BitVec.ofNat 64 u.toNat)).toNat = u.toNat := by
  rw [clamp_toNat, BitVec.toNat_ofNat]
  have hlt : u.toNat < 2^32 := u.toBitVec.isLt
  have h32 : (2^32 : Nat) = 4294967296 := rfl
  have h64 : (2^64 : Nat) = 18446744073709551616 := rfl
  change u.toNat % 2^64 % 2^32 = u.toNat
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
  exact Nat.mod_eq_of_lt hlt

theorem i32_ult_iff (x y : UInt32) :
    (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)).ult (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) = decide (x < y) := by
  rw [BitVec.ult]
  simp only [i32_clamp_ofNat_toNat]
  rfl

theorem clamp_i32_idem_ofNat (u : UInt32) :
    ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 u.toNat))
      = ScalarTy.i32.clamp (BitVec.ofNat 64 u.toNat) :=
  clamp_idem ScalarTy.i32 (BitVec.ofNat 64 u.toNat)

theorem eval_ult_i32 (x y : UInt32) (h : Heap) :
    evalPrimOp (.ult .i32) [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)), .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))] h
      = some (.word .i1 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64))) := by
  rw [evalPrimOp]
  simp only [Bool.and_self, ↓reduceIte, beq_self_eq_true]
  rw [clamp_i32_idem_ofNat x, clamp_i32_idem_ofNat y]
  rw [i32_ult_iff x y]

theorem eval_zext_i1_i8 (c : BitVec 64) (hc : c = 0#64 ∨ c = 1#64) (h : Heap) :
    evalPrimOp (.zext .i1 .i8) [.word .i1 c] h = some (.word .i8 c) := by
  rw [evalPrimOp]
  simp only [beq_self_eq_true]
  apply congrArg some
  apply congrArg (Val.word .i8)
  apply BitVec.eq_of_toNat_eq
  rcases hc with rfl | rfl <;> decide

theorem hC01_lemma (x y : UInt32) :
    ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64)) = 0#64 ∨ ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64)) = 1#64 := by
  by_cases hlt : x < y
  · right
    simp only [hlt, decide_true, ite_true]
  · left
    have hnf : decide (x < y) = false := decide_eq_false hlt
    simp only [hnf, Bool.false_eq_true, ite_false]

theorem rv32Difference_omni (prog : ProgEnv) (h : Heap) (x y : UInt32) :
    OmniEval prog (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) [] h rv32DifferenceDecl.body
      (rv32I32Obs (BitVec.ofNat 64 (LeanNative.RV32Kernels.difference x y).toNat)) := by
  have hx : (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))).lookup? 0 = some (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))) := by
    simp [rv32I32Env, lookup_bind]
  have hy : (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))).lookup? 1 = some (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) := by
    simp [rv32I32Env, lookup_bind]
  have hult := eval_ult_i32 x y h
  refine OmniEval.letOp (argVals := [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)), .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))])
      (v := .word .i1 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64))) (by simp [hx, hy]) hult ?_
  have hz := eval_zext_i1_i8 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64)) (hC01_lemma x y) h
  refine OmniEval.letOp (argVals := [.word .i1 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64))])
      (v := .word .i8 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64))) (by simp [rv32I32Env, lookup_bind]) hz ?_
  by_cases hlt : x < y
  · have hC : ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64)) = 1#64 := by
      simp only [hlt, decide_true, ite_true]
    rw [hC]
    refine OmniEval.cases (scrutVal := .word .i8 (1#64))
        (env' := ((rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))).bind 2 (.word .i1 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64)))).bind 3 (.word .i8 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64))))
        (branch := .letOp 5 (.scalar .i32) (.sub .i32) [1, 0] (.ret 5))
        (by simp [rv32I32Env, lookup_bind]) ?_ ?_
    · have h0 : (Val.word .i8 (ScalarTy.i8.clamp (ScalarTy.i8.clamp 0#64)) == Val.word .i8 (1#64 : BitVec 64)) = false := by decide
      have h1 : (Val.word .i8 (ScalarTy.i8.clamp (ScalarTy.i8.clamp 1#64)) == Val.word .i8 (1#64 : BitVec 64)) = true := by decide
      simp only [matchCases, evalLit, Lit.normalized, h0, h1, Bool.false_eq_true, ite_false, ite_true, hC]
    · have hres : LeanNative.RV32Kernels.difference x y = y - x := by
        rw [LeanNative.RV32Kernels.difference, ite_eq_left hlt]
      have hsub : evalPrimOp (.sub .i32) [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)), .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))] h
          = some (.word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat) - ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)))) := by
        simp only [evalPrimOp, Bool.and_self, ↓reduceIte, beq_self_eq_true]
      refine OmniEval.letOp (argVals := [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)), .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))])
          (v := .word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat) - ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)))) (by simp [rv32I32Env, lookup_bind]) hsub ?_
      refine OmniEval.ret (v := .word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat) - ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))))
            (by simp [rv32I32Env, lookup_bind]) (by simp [valWellFormed]) <| ⟨_, rfl, ?_⟩
      rw [clamp_eq_iff, hres, tr32_ofNat_u32, UInt32.toBitVec_sub]
      rw [tr_sub, tr_i32_ofNat_u32, tr_i32_ofNat_u32]
      rfl
  · have hC : ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64)) = 0#64 := by
      have hnf : decide (x < y) = false := decide_eq_false hlt
      simp only [hnf, Bool.false_eq_true, ite_false]
    rw [hC]
    refine OmniEval.cases (scrutVal := .word .i8 (0#64))
        (env' := ((rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))).bind 2 (.word .i1 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64)))).bind 3 (.word .i8 ((if decide (x < y) = true then (1#64 : BitVec 64) else 0#64))))
        (branch := .letOp 4 (.scalar .i32) (.sub .i32) [0, 1] (.ret 4))
        (by simp [rv32I32Env, lookup_bind]) ?_ ?_
    · have h0 : (Val.word .i8 (ScalarTy.i8.clamp (ScalarTy.i8.clamp 0#64)) == Val.word .i8 (0#64 : BitVec 64)) = true := by decide
      simp only [matchCases, evalLit, Lit.normalized, h0, ite_true, hC]
    · have hres : LeanNative.RV32Kernels.difference x y = x - y := by
        rw [LeanNative.RV32Kernels.difference, ite_eq_right hlt]
      have hsub : evalPrimOp (.sub .i32) [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)), .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))] h
          = some (.word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) - ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))) := by
        simp only [evalPrimOp, Bool.and_self, ↓reduceIte, beq_self_eq_true]
      refine OmniEval.letOp (argVals := [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)), .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))])
          (v := .word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) - ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))) (by simp [rv32I32Env, lookup_bind]) hsub ?_
      refine OmniEval.ret (v := .word .i32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) - ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))))
            (by simp [rv32I32Env, lookup_bind]) (by simp [valWellFormed]) <| ⟨_, rfl, ?_⟩
      rw [clamp_eq_iff, hres, tr32_ofNat_u32, UInt32.toBitVec_sub]
      rw [tr_sub, tr_i32_ofNat_u32, tr_i32_ofNat_u32]
      rfl


theorem mod32_and31 (a : BitVec 32) : a % (32 : BitVec 32) = a &&& (0x1F#32 : BitVec 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and]
  have h32 : (32 : BitVec 32).toNat = 32 := rfl
  have h31 : (0x1F#32 : BitVec 32).toNat = 31 := rfl
  rw [h32, h31]
  exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 5).symm

abbrev tr32 (b : BitVec 64) : BitVec 32 := b.setWidth 32

theorem tr32_i32 (b : BitVec 64) : tr ScalarTy.i32 b = tr32 b := rfl

theorem tr32_ofNat_u32' (u : UInt32) : tr32 (BitVec.ofNat 64 u.toNat) = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [tr32, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt : u.toNat < 2^32 := u.toBitVec.isLt
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64), Nat.mod_eq_of_lt hlt]
  rfl

theorem tr32_i32_ofNat_u32' (u : UInt32) :
    tr32 (ScalarTy.i32.clamp (BitVec.ofNat 64 u.toNat)) = u.toBitVec := by
  rw [← tr32_i32, tr_clamp]; exact tr32_ofNat_u32 u

theorem tr32_and (a b : BitVec 64) : tr32 (ScalarTy.i32.clamp (a &&& b)) = tr32 a &&& tr32 b := by
  rw [← tr32_i32]; exact tr_and .i32 a b

theorem tr32_or (a b : BitVec 64) : tr32 (ScalarTy.i32.clamp (a ||| b)) = tr32 a ||| tr32 b := by
  rw [← tr32_i32]; exact tr_or .i32 a b

theorem tr32_sub (a b : BitVec 64) : tr32 (ScalarTy.i32.clamp (a - b)) = tr32 a - tr32 b := by
  rw [← tr32_i32]; exact tr_sub .i32 a b

theorem tr32_shl_raw (a b : BitVec 64) :
    tr32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp a <<< (b &&& ScalarTy.i32.shiftMask64)))
      = tr32 a <<< (tr32 b &&& (0x1F#32 : BitVec 32)) := by
  rw [← tr32_i32]; exact tr_i32_shl a b

theorem tr32_shl' (a b : BitVec 64) (ha : ScalarTy.i32.clamp a = a) :
    tr32 (ScalarTy.i32.clamp (a <<< (b &&& ScalarTy.i32.shiftMask64)))
      = tr32 a <<< (tr32 b &&& (0x1F#32 : BitVec 32)) := by
  have h := tr32_shl_raw a b
  rw [ha] at h
  exact h

theorem tr32_lshr_raw (a b : BitVec 64) :
    tr32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp a >>> (b &&& ScalarTy.i32.shiftMask64)))
      = tr32 a >>> (tr32 b &&& (0x1F#32 : BitVec 32)) := by
  rw [← tr32_i32]; exact tr_i32_lshr a b

theorem tr32_lshr' (a b : BitVec 64) (ha : ScalarTy.i32.clamp a = a) :
    tr32 (ScalarTy.i32.clamp (a >>> (b &&& ScalarTy.i32.shiftMask64)))
      = tr32 a >>> (tr32 b &&& (0x1F#32 : BitVec 32)) := by
  have h := tr32_lshr_raw a b
  rw [ha] at h
  exact h

theorem mr_tr_eq (x y : UInt32) :
    tr32 (ScalarTy.i32.clamp
      (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) <<<
          (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64)) &&& ScalarTy.i32.shiftMask64))
      |||
      ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) >>>
          (ScalarTy.i32.clamp (ScalarTy.i32.clamp (0x20#64) - ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64))) &&& ScalarTy.i32.shiftMask64))))
      = (LeanNative.RV32Kernels.maskedRotate x y).toBitVec := by
  have hX : tr32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) = x.toBitVec := tr32_i32_ofNat_u32' x
  have hXc : ScalarTy.i32.clamp (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
      = ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat) := clamp_idem ScalarTy.i32 _
  have hY : tr32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) = y.toBitVec := tr32_i32_ofNat_u32' y
  have hB : tr32 (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64)))
      = y.toBitVec &&& (0x1f#32 : BitVec 32) := by
    rw [tr32_and, hY]
    have h1f : tr32 (ScalarTy.i32.clamp (0x1f#64)) = (0x1f#32 : BitVec 32) := rfl
    rw [h1f]
  have hSUB : tr32 (ScalarTy.i32.clamp (ScalarTy.i32.clamp (0x20#64) - ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64))))
      = 32#32 - (y.toBitVec &&& (0x1f#32 : BitVec 32)) := by
    rw [tr32_sub]
    have h20 : tr32 (ScalarTy.i32.clamp (0x20#64)) = (32#32 : BitVec 32) := rfl
    rw [h20, hB]
  have hsplit : tr32 (ScalarTy.i32.clamp
      (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) <<<
          (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64)) &&& ScalarTy.i32.shiftMask64))
      |||
      ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) >>>
          (ScalarTy.i32.clamp (ScalarTy.i32.clamp (0x20#64) - ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64))) &&& ScalarTy.i32.shiftMask64))))
      = tr32 (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) <<<
          (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64)) &&& ScalarTy.i32.shiftMask64)))
        ||| tr32 (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) >>>
          (ScalarTy.i32.clamp (ScalarTy.i32.clamp (0x20#64) - ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64))) &&& ScalarTy.i32.shiftMask64))) := by
    rw [tr32_or]
  rw [hsplit]
  have hshl : tr32 (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) <<<
          (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64)) &&& ScalarTy.i32.shiftMask64)))
      = x.toBitVec <<< (y.toBitVec &&& 0x1f#32) := by
    rw [tr32_shl' _ _ hXc, hX, hB, BitVec.and_assoc, BitVec.and_self]
  have hlshr : tr32 (ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)) >>>
          (ScalarTy.i32.clamp (ScalarTy.i32.clamp (0x20#64) - ScalarTy.i32.clamp ((ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) &&& ScalarTy.i32.clamp (0x1f#64))) &&& ScalarTy.i32.shiftMask64)))
      = x.toBitVec >>> ((32#32 - (y.toBitVec &&& 0x1f#32)) &&& 0x1f#32) := by
    rw [tr32_lshr' _ _ hXc, hX, hSUB]
  rw [hshl, hlshr]
  unfold LeanNative.RV32Kernels.maskedRotate
  rw [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight]
  have ha : (y &&& 31).toBitVec = y.toBitVec &&& 0x1f#32 := by
    rw [UInt32.toBitVec_and]; rfl
  have hb : (32 - (y &&& 31)).toBitVec = 32#32 - (y.toBitVec &&& 0x1f#32) := by
    rw [UInt32.toBitVec_sub, ha]; rfl
  rw [ha, hb, mod32_and31, mod32_and31]
  rw [BitVec.and_assoc, BitVec.and_self]

section MRAbbrev

def eX (x : UInt32) : BitVec 64 := ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)
def eY (y : UInt32) : BitVec 64 := ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)
def e1f : BitVec 64 := ScalarTy.i32.clamp (0x1f#64)
def e20 : BitVec 64 := ScalarTy.i32.clamp (0x20#64)
def eB (y : UInt32) : BitVec 64 := ScalarTy.i32.clamp (eY y &&& e1f)
def eS4 (x y : UInt32) : BitVec 64 := ScalarTy.i32.clamp (eX x <<< (eB y &&& ScalarTy.i32.shiftMask64))
def eSUB (y : UInt32) : BitVec 64 := ScalarTy.i32.clamp (e20 - eB y)
def eS7 (x y : UInt32) : BitVec 64 := ScalarTy.i32.clamp (eX x >>> (eSUB y &&& ScalarTy.i32.shiftMask64))
def eS8 (x y : UInt32) : BitVec 64 := ScalarTy.i32.clamp (eS4 x y ||| eS7 x y)

theorem mr_tr_eq' (x y : UInt32) : tr32 (eS8 x y) = (LeanNative.RV32Kernels.maskedRotate x y).toBitVec := by
  unfold eS8 eS4 eS7 eSUB eB e20 e1f eX eY
  exact mr_tr_eq x y
end MRAbbrev

theorem rv32MaskedRotate_omni (prog : ProgEnv) (h : Heap) (x y : UInt32) :
    OmniEval prog (rv32I32Env (eX x) (eY y)) [] h rv32MaskedRotateDecl.body
      (rv32I32Obs (BitVec.ofNat 64 (LeanNative.RV32Kernels.maskedRotate x y).toNat)) := by
  have hx : (rv32I32Env (eX x) (eY y)).lookup? 0 = some (.word .i32 (eX x)) := by
    simp [rv32I32Env, lookup_bind, eX]
  have hy : (rv32I32Env (eX x) (eY y)).lookup? 1 = some (.word .i32 (eY y)) := by
    simp [rv32I32Env, lookup_bind, eY]
  refine OmniEval.letLit ?_
  refine OmniEval.letOp (argVals := [.word .i32 (eY y), .word .i32 e1f])
      (v := .word .i32 (eB y)) (by simp [rv32I32Env, lookup_bind, evalLit, e1f, eY]) ?_ ?_
  · simp [evalPrimOp, eB, eY, e1f]
  · refine OmniEval.letOp (argVals := [.word .i32 (eX x), .word .i32 (eB y)])
        (v := .word .i32 (eS4 x y)) (by simp [rv32I32Env, lookup_bind, eB]) ?_ ?_
    · simp [evalPrimOp, clamp_idem, eS4, eX, eB]
    · refine OmniEval.letLit ?_
      refine OmniEval.letOp (argVals := [.word .i32 e20, .word .i32 (eB y)])
          (v := .word .i32 (eSUB y)) (by simp [rv32I32Env, lookup_bind, evalLit, e20, eB]) ?_ ?_
      · simp [evalPrimOp, eSUB, e20, eB]
      · refine OmniEval.letOp (argVals := [.word .i32 (eX x), .word .i32 (eSUB y)])
            (v := .word .i32 (eS7 x y)) (by simp [rv32I32Env, lookup_bind, eSUB]) ?_ ?_
        · simp [evalPrimOp, clamp_idem, eS7, eX, eSUB]
        · refine OmniEval.letOp (argVals := [.word .i32 (eS4 x y), .word .i32 (eS7 x y)])
              (v := .word .i32 (eS8 x y)) (by simp [rv32I32Env, lookup_bind, eS4, eS7]) ?_ ?_
          · simp [evalPrimOp, eS8, eS4, eS7]
          · refine OmniEval.ret (v := .word .i32 (eS8 x y))
                (by simp [rv32I32Env, lookup_bind, eS8]) (by simp [valWellFormed]) <| ⟨_, rfl, ?_⟩
            rw [clamp_eq_iff]
            exact (mr_tr_eq' x y).trans (tr32_ofNat_u32' (LeanNative.RV32Kernels.maskedRotate x y)).symm

theorem rv32I32Admission (fn : String) (p q : Param)
    (hp : p.ty = .scalar .i32) (hq : q.ty = .scalar .i32) (hne : p.id ≠ q.id)
    (x y : BitVec 64) (hx : ScalarTy.i32.clamp x = x) (hy : ScalarTy.i32.clamp y = y) :
    bindParamList [p, q] [.word .i32 x, .word .i32 y] [] =
      some (VarEnv.bind (VarEnv.bind [] p.id (.word .i32 x)) q.id (.word .i32 y)) ∧
    pipeOwnAdm fn [p, q] [] (VarEnv.bind (VarEnv.bind [] p.id (.word .i32 x)) q.id (.word .i32 y)) ({} : Heap) ∧
    ArgsLL [p, q] [.word .i32 x, .word .i32 y] [.bits .i32 (BitVec.ofNat 32 x.toNat), .bits .i32 (BitVec.ofNat 32 y.toNat)] ∧
    ArgsNorm [.word .i32 x, .word .i32 y] ∧
    ObsClosed [] (rv32I32Obs x) ∧
    (VarEnv.bind (VarEnv.bind [] p.id (.word .i32 x)) q.id (.word .i32 y)).lookup? p.id = some (.word .i32 x) ∧
    (VarEnv.bind (VarEnv.bind [] p.id (.word .i32 x)) q.id (.word .i32 y)).lookup? q.id = some (.word .i32 y) := by
  let env := VarEnv.bind (VarEnv.bind [] p.id (.word .i32 x)) q.id (.word .i32 y)
  have hlx : env.lookup? p.id = some (.word .i32 x) := by
    simp [env, lookup_bind, hne]
  have hly : env.lookup? q.id = some (.word .i32 y) := by
    simp [env, lookup_bind]
  have other (i : VarId) (hi : i ≠ p.id) (hj : i ≠ q.id) : env.lookup? i = none := by
    have empty : VarEnv.lookup? [] i = none := rfl
    simp only [env, lookup_bind, hi, hj, ↓reduceIte, empty]
  have noPtr (i : VarId) (a : Addr) : env.lookup? i ≠ some (.ptr a) := by
    by_cases hi : i = p.id
    · simp [hi, hlx]
    · by_cases hj : i = q.id
      · simp [hj, hly]
      · simp [other i hi hj]
  have wf : HeapWF ({} : Heap) := callAdm_empty.1.1
  have bounded : ∀ i a, env.lookup? i = some (.ptr a) → a < ({} : Heap).nextAddr :=
    fun i a h => (noPtr i a h).elim
  have norm : EnvNorm env := by
    unfold env
    apply bind_norm
    · apply bind_norm
      · simp [EnvNorm]
      · exact hx
    · exact hy
  have own : ownAdm fn [p, q] [] env {} := by
    refine ⟨wf, bounded, by simp, [], ?_, by simp, ?_, ?_, ?_⟩
    · refine ⟨wf.1, wf.2.1, fun _ => ?_⟩
      simp [ownedVals, hp, hq, pc, refs, refsL, rcOf, Heap.lookup?]
    · simp [hp, hq]
    · exact fun r _ _ => noPtr r.id
    · simp [hp, hq]
  have present : ∀ r ∈ [p, q], env.lookup? r.id ≠ none := by
    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · simp [hr, hlx]
    · simp [List.mem_singleton.mp hr, hly]
  have adm : pipeOwnAdm fn [p, q] [] env {} := by
    refine ⟨⟨own, callAdm_empty.2.1, ?_, present⟩, ⟨wf, bounded, by simp, norm, ?_⟩⟩
    · intro i hi
      exact other i (fun e => hi (by simp [e])) (fun e => hi (by simp [e]))
    · simp [HeapNorm]
  have ll (w : BitVec 64) : ValLL (.scalar .i32) (.word .i32 w) (.bits .i32 (BitVec.ofNat 32 w.toNat)) := by
    exact ⟨rfl, rfl⟩
  refine ⟨rfl, adm, ?_, ?_, rv32I32Obs_closed x, hlx, hly⟩
  · change ValLL p.ty (.word .i32 x) (.bits .i32 (BitVec.ofNat 32 x.toNat)) ∧
      ValLL q.ty (.word .i32 y) (.bits .i32 (BitVec.ofNat 32 y.toNat)) ∧ True
    rw [hp, hq]
    exact ⟨ll x, ll y, trivial⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx
    · obtain rfl := List.mem_singleton.mp hv
      exact hy


theorem ofNat64_toBitVec (z : UInt32) :
    BitVec.ofNat 32 (BitVec.ofNat 64 z.toNat).toNat = z.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem clamp_ofNat_eq (u : UInt32) :
    ScalarTy.i32.clamp (BitVec.ofNat 64 u.toNat) = BitVec.ofNat 64 u.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [i32_clamp_ofNat_toNat, BitVec.toNat_ofNat]
  have hlt : u.toNat < 2^64 := Nat.lt_of_lt_of_le u.toBitVec.isLt (by decide)
  rw [Nat.mod_eq_of_lt hlt]



theorem bits_eq (b : BitVec 64) (u : UInt32) (hb : ScalarTy.i32.clamp b = ScalarTy.i32.clamp (BitVec.ofNat 64 u.toNat)) :
    BitVec.ofNat 32 b.toNat = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h := congrArg BitVec.toNat hb
  simp only [clamp_toNat, BitVec.toNat_ofNat] at h
  have hu : u.toBitVec.toNat = u.toNat := rfl
  rw [BitVec.toNat_ofNat]
  have hb32 : b.toNat % 2 ^ 32 = (BitVec.ofNat 64 u.toNat).toNat % 2 ^ 32 := h
  rw [BitVec.toNat_ofNat] at hb32
  have hlt : u.toNat < 2^64 := Nat.lt_of_lt_of_le (by rw [← hu]; exact u.toBitVec.isLt) (by decide)
  rw [Nat.mod_eq_of_lt hlt] at hb32
  rw [hb32]
  exact Nat.mod_eq_of_lt u.toBitVec.isLt

theorem rv32I32ValLL (u : UInt32) :
    ValLL (.scalar .i32) (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 u.toNat)))
      (LLVMVal.bits .i32 u.toBitVec) := by
  rw [clamp_ofNat_eq u]
  refine ⟨rfl, ?_⟩
  exact congrArg (LLVMVal.bits .i32) (ofNat64_toBitVec u).symm

/-- Canonical admitted initial RV32 register state for non-vacuity witnesses (`x1 = 0x400`, `x10 = x`, `x11 = y`). -/
def rv32InitRegs (x y : UInt32) : LeanNative.RV32Leaf.Reg → UInt32 :=
  fun reg => if reg = 10 then x else if reg = 11 then y else 0x400

/-- Canonical admitted initial RV32 CPU state at entry `pc` with `a0 = x`, `a1 = y`, `ra = 0x400`. -/
def rv32InitState (pc x y : UInt32) : LeanNative.RV32Leaf.State :=
  ⟨pc, rv32InitRegs x y⟩

/-- Non-vacuity witness: the admitted initial RV32 CPU state and loaded `fetch` hypotheses for
`mixPC`/`mixBytes` are satisfiable for all `x y : UInt32`. -/
theorem rv32_mix_initState_nonvacuous (x y : UInt32) :
    let s := rv32InitState LeanNative.RV32Kernels.mixPC x y
    let fetch := LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes
    s.pc = LeanNative.RV32Kernels.mixPC ∧
    s.regs 10 = x ∧
    s.regs 11 = y ∧
    LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) ∧
    LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes (s.regs 1) = none ∧
    LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, LeanNative.RV32Scalar.image_loaded (by decide +kernel)⟩
  · change (0x400 : UInt32).toNat % (if LeanNative.RV32Kernels.imageUsesRVC then 2 else 4) = 0
    decide +kernel
  · change LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes 0x400 = none
    decide +kernel

/-- Non-vacuity witness: the admitted initial RV32 CPU state and loaded `fetch` hypotheses for
`differencePC`/`differenceBytes` are satisfiable for all `x y : UInt32`. -/
theorem rv32_difference_initState_nonvacuous (x y : UInt32) :
    let s := rv32InitState LeanNative.RV32Kernels.differencePC x y
    let fetch := LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes
    s.pc = LeanNative.RV32Kernels.differencePC ∧
    s.regs 10 = x ∧
    s.regs 11 = y ∧
    LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) ∧
    LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes (s.regs 1) = none ∧
    LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, LeanNative.RV32Scalar.image_loaded (by decide +kernel)⟩
  · change (0x400 : UInt32).toNat % (if LeanNative.RV32Kernels.imageUsesRVC then 2 else 4) = 0
    decide +kernel
  · change LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes 0x400 = none
    decide +kernel

/-- Non-vacuity witness: the admitted initial RV32 CPU state and loaded `fetch` hypotheses for
`maskedRotatePC`/`maskedRotateBytes` are satisfiable for all `x y : UInt32`. -/
theorem rv32_maskedRotate_initState_nonvacuous (x y : UInt32) :
    let s := rv32InitState LeanNative.RV32Kernels.maskedRotatePC x y
    let fetch := LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes
    s.pc = LeanNative.RV32Kernels.maskedRotatePC ∧
    s.regs 10 = x ∧
    s.regs 11 = y ∧
    LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) ∧
    LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes (s.regs 1) = none ∧
    LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, LeanNative.RV32Scalar.image_loaded (by decide +kernel)⟩
  · change (0x400 : UInt32).toNat % (if LeanNative.RV32Kernels.imageUsesRVC then 2 else 4) = 0
    decide +kernel
  · change LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes 0x400 = none
    decide +kernel

theorem core_emit_fn (fn : String) (d : Decl) (x y : UInt32) (p q : Param)
    (f : UInt32 → UInt32 → UInt32) (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (s : LeanNative.RV32Leaf.State) (fetch : LeanNative.RV32Leaf.Fetch)
    (allowed : LeanNative.RV32Memory.Writable) (data : LeanNative.RV32Memory.Bytes)
    (hd : rv32KernelsRawModule.decls.find? (·.name == fn) = some d)
    (hpq : d.params = [p, q]) (hpp : rv32I32Params = [p, q])
    (hp : p.ty = .scalar .i32) (hq : q.ty = .scalar .i32) (hne : p.id ≠ q.id)
    (hOK : pipeEmitFnOK rv32EmptyExtSig rv32KernelsPath rv32KernelsRawModule [] rv32KernelsScalarNames fn .riscv64 = true)
    (hbody : OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) rv32KernelsRawModule)
      (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
        (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
      [] ({} : Heap) d.body
      (rv32I32Obs (BitVec.ofNat 64 (f x y).toNat)))
    (hAdm : bindParamList [p, q]
        [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)),
         .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))] [] =
        some (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
          (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))))
    (hFE : LeanNative.RV32Scalar.FirstExit compressed pc bytes f)
    (hPc : s.pc = pc)
    (hX : s.regs 10 = x)
    (hY : s.regs 11 = y)
    (hLink : LeanNative.RV32Scalar.aligned compressed (s.regs 1))
    (hOutside : LeanNative.RV32Scalar.image pc bytes (s.regs 1) = none)
    (hLoaded : LeanNative.RV32Leaf.Loaded fetch pc bytes) :
    ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat)
      (steps : Nat) (s' : LeanNative.RV32Leaf.State) (res : UInt32),
      OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) rv32KernelsRawModule)
        (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
          (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
        [] ({} : Heap) d.body
        (rv32I32Obs (BitVec.ofNat 64 res.toNat)) ∧
      emitModuleLLVMExtAttr? (selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
      lowerModuleChecked (selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
      parseModule llText = some llEmit ∧
      callSiteExtAttrSafe .riscv64 llSel = true ∧
      llEmit.fns.find? (·.name == fn) = some fnEmit ∧
      (∀ k, k₀ ≤ k →
        execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
          .returned (some (.bits .i32 res.toBitVec))) ∧
      0 < steps ∧
      LeanNative.RV32Memory.run fetch allowed steps ⟨s, data⟩ = some ⟨s', data⟩ ∧
      s'.pc = s.regs 1 ∧
      (∀ reg, LeanNative.RV32Scalar.temporary reg = false → s'.read reg = s.read reg) ∧
      (∀ index, index < steps → ∃ middle inst,
        LeanNative.RV32Memory.run fetch allowed index ⟨s, data⟩ = some ⟨middle, data⟩ ∧
        middle.pc ≠ s.regs 1 ∧
        LeanNative.RV32Leaf.fetchInst (LeanNative.RV32Scalar.image pc bytes) middle.pc = some inst ∧
        LeanNative.RV32Leaf.fetchInst fetch middle.pc = some inst) ∧
      res = s'.regs 10 ∧
      res = f x y := by
  have hAdmFull := rv32I32Admission fn p q hp hq hne
    (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
    (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))
    (clamp_i32_idem_ofNat x) (clamp_i32_idem_ofNat y)
  have hAdmLL : ArgsLL [p, q]
      [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)),
       .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))]
      [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] := by
    refine ⟨?_, ?_, trivial⟩
    · rw [hp]; exact rv32I32ValLL x
    · rw [hq]; exact rv32I32ValLL y
  have hAdmNorm : ArgsNorm [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)),
       .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))] := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact clamp_idem ScalarTy.i32 _
    · obtain rfl := List.mem_singleton.mp hv
      exact clamp_idem ScalarTy.i32 _
  obtain ⟨_, llText, llSel, llEmit, hEmit, hlSel, hParse, _, H⟩ :=
    pipeline_emit_llvm_sim_fn (ext := fun _ _ _ _ => False)
      rv32KernelsPath rv32KernelsRawModule [] rv32KernelsScalarNames fn .riscv64
      LeanNative.Proofs.Passes.UnboxSim.extRename_false
      LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
      (fun _ _ _ _ _ hF _ => hF.elim)
      (fun _ _ _ _ _ _ hF _ => hF.elim)
      hOK
  have hSafe : callSiteExtAttrSafe .riscv64 llSel = true :=
    rv32_callSiteExtAttrSafe_of_checkConeWide rv32Kernels_cone_wide hlSel
  -- `rv32I32Admission` produces the nested-bind spelling; normalize parameter ids to 0 and 1.
  have h2 := congrArg (fun l : List Param => l[0]?.map Param.id) hpp
  have h3 := congrArg (fun l : List Param => l[1]?.map Param.id) hpp
  simp [rv32I32Params] at h2 h3
  have hp0 : p.id = 0 := h2.symm
  have hq1 : q.id = 1 := h3.symm
  have hpq' : d.params = [p, q] := hpq
  have hadm' : pipeOwnAdm fn [p, q] []
      (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
        (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) ({} : Heap) := by
    have henv : VarEnv.bind (VarEnv.bind [] p.id (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))))
        q.id (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) =
        rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
          (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)) := by
      rw [rv32I32Env, hp0, hq1]
    rw [← henv]
    exact hAdmFull.2.1
  have hadm'' : pipeOwnAdm fn d.params []
      (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
        (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) ({} : Heap) := by
    rw [hpq']; exact hadm'
  have hAdmEnv : bindParamList d.params
      [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)),
       .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))] [] =
      some (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
        (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))) := by
    rw [hpq']; exact hAdm
  have hAdmLL' : ArgsLL d.params
      [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)),
       .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))]
      [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] := by
    rw [hpq']; exact hAdmLL
  obtain ⟨_, fnEmit, _, _, hParams, hfn, hk⟩ :=
    H d [] _ {} (rv32I32Obs (BitVec.ofNat 64 (f x y).toNat))
      [.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat)),
       .word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))]
      [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec]
      hd hadm'' (rv32I32Obs_closed _) hAdmEnv hAdmLL' hAdmNorm hbody
  -- Unpack `FirstExit` directly onto the admitted initial RV32 CPU state `s`.
  obtain ⟨_bound, hRuns⟩ := hFE
  obtain ⟨steps, hPos, _hBound, hExec⟩ := hRuns s.regs hLink hOutside
  obtain ⟨s', hRun, hExitPc, hRead10, hCalleeSaved, hFirst⟩ := hExec fetch hLoaded allowed data
  have hsEq : LeanNative.RV32Leaf.State.mk pc s.regs = s := by
    cases s
    cases hPc
    rfl
  rw [hsEq] at hRun hCalleeSaved hFirst
  have hResEq : s'.regs 10 = f x y := by
    have h10 : s'.read 10 = s'.regs 10 := by
      simp [LeanNative.RV32Leaf.State.read]
    rw [← h10, hRead10]
    dsimp only
    rw [hX, hY]
  refine ⟨llText, llSel, llEmit, fnEmit,
    4097 * (topoJ
      (subOf (optimizeModule rv32KernelsRawModule).1
        (closeOver fn (optimizeModule rv32KernelsRawModule).1))).length + 4096,
    steps, s', s'.regs 10, ?_, hEmit, hlSel, hParse, hSafe, hfn, ?_,
    hPos, hRun, hExitPc, hCalleeSaved, hFirst, rfl, hResEq⟩
  · rw [hResEq]
    exact hbody
  · intro k hle
    obtain ⟨lv, v, ty, hx, hq', hvl, _⟩ := hk k hle
    obtain ⟨b, rfl, hb⟩ := hq'
    cases ty with
    | scalar _ =>
      obtain ⟨rfl, rfl⟩ := hvl
      have hbit := bits_eq b _ hb
      rw [show LLVMVal.bits (intWidthOfScalar ScalarTy.i32) (BitVec.ofNat (intWidthOfScalar ScalarTy.i32).bits b.toNat)
        = LLVMVal.bits .i32 (BitVec.ofNat 32 b.toNat) from rfl] at hx
      rw [hx, hbit, hResEq]
    | obj | unit =>
      simp [ValLL] at hvl

theorem rv32_mix_lnir_to_elf_firstExit :
    ∀ (x y : UInt32) (s : LeanNative.RV32Leaf.State) (fetch : LeanNative.RV32Leaf.Fetch)
      (allowed : LeanNative.RV32Memory.Writable) (data : LeanNative.RV32Memory.Bytes),
      s.pc = LeanNative.RV32Kernels.mixPC →
      s.regs 10 = x →
      s.regs 11 = y →
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) →
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes (s.regs 1) = none →
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes →
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat)
        (steps : Nat) (s' : LeanNative.RV32Leaf.State) (res : UInt32),
        OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) rv32KernelsRawModule)
          (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
            (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
          [] ({} : Heap) rv32MixDecl.body
          (rv32I32Obs (BitVec.ofNat 64 res.toNat)) ∧
        emitModuleLLVMExtAttr?
          (selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        lowerModuleChecked
          (selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_mix") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 res.toBitVec))) ∧
        0 < steps ∧
        LeanNative.RV32Memory.run fetch allowed steps ⟨s, data⟩ = some ⟨s', data⟩ ∧
        s'.pc = s.regs 1 ∧
        (∀ reg, LeanNative.RV32Scalar.temporary reg = false → s'.read reg = s.read reg) ∧
        (∀ index, index < steps → ∃ middle inst,
          LeanNative.RV32Memory.run fetch allowed index ⟨s, data⟩ = some ⟨middle, data⟩ ∧
          middle.pc ≠ s.regs 1 ∧
          LeanNative.RV32Leaf.fetchInst (LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes) middle.pc = some inst ∧
          LeanNative.RV32Leaf.fetchInst fetch middle.pc = some inst) ∧
        res = s'.regs 10 ∧
        res = LeanNative.RV32Kernels.mix x y := by
  intro x y s fetch allowed data hPc hX hY hLink hOutside hLoaded
  exact core_emit_fn "l_LeanNative_RV32Kernels_mix" rv32MixDecl x y rv32I32Params[0] rv32I32Params[1]
    RV32Kernels.mix LeanNative.RV32Kernels.imageUsesRVC LeanNative.RV32Kernels.mixPC
    LeanNative.RV32Kernels.mixBytes s fetch allowed data (by rfl) rfl rfl rfl rfl (by decide)
    rv32_mix_pipeEmitFnOK
    (rv32Mix_omni _ {} x y)
    (by
      obtain ⟨hb, _, _, _, _, _, _⟩ := rv32I32Admission "l_LeanNative_RV32Kernels_mix"
        rv32I32Params[0] rv32I32Params[1] rfl rfl (by decide)
        (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
        (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))
        (clamp_i32_idem_ofNat x) (clamp_i32_idem_ofNat y)
      exact hb)
    (LeanNative.RV32Scalar.BoundedImplements.place
      (compressed := LeanNative.RV32Kernels.imageUsesRVC)
      (LeanNative.RV32Kernels.mix_correct.toBounded)
      (by unfold LeanNative.RV32Scalar.aligned; decide +kernel) (by decide +kernel) (by decide +kernel)
      |>.firstExit)
    hPc hX hY hLink hOutside hLoaded

theorem rv32_difference_lnir_to_elf_firstExit :
    ∀ (x y : UInt32) (s : LeanNative.RV32Leaf.State) (fetch : LeanNative.RV32Leaf.Fetch)
      (allowed : LeanNative.RV32Memory.Writable) (data : LeanNative.RV32Memory.Bytes),
      s.pc = LeanNative.RV32Kernels.differencePC →
      s.regs 10 = x →
      s.regs 11 = y →
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) →
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes (s.regs 1) = none →
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes →
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat)
        (steps : Nat) (s' : LeanNative.RV32Leaf.State) (res : UInt32),
        OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) rv32KernelsRawModule)
          (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
            (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
          [] ({} : Heap) rv32DifferenceDecl.body
          (rv32I32Obs (BitVec.ofNat 64 res.toNat)) ∧
        emitModuleLLVMExtAttr?
          (selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        lowerModuleChecked
          (selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_difference") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 res.toBitVec))) ∧
        0 < steps ∧
        LeanNative.RV32Memory.run fetch allowed steps ⟨s, data⟩ = some ⟨s', data⟩ ∧
        s'.pc = s.regs 1 ∧
        (∀ reg, LeanNative.RV32Scalar.temporary reg = false → s'.read reg = s.read reg) ∧
        (∀ index, index < steps → ∃ middle inst,
          LeanNative.RV32Memory.run fetch allowed index ⟨s, data⟩ = some ⟨middle, data⟩ ∧
          middle.pc ≠ s.regs 1 ∧
          LeanNative.RV32Leaf.fetchInst (LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes) middle.pc = some inst ∧
          LeanNative.RV32Leaf.fetchInst fetch middle.pc = some inst) ∧
        res = s'.regs 10 ∧
        res = LeanNative.RV32Kernels.difference x y := by
  intro x y s fetch allowed data hPc hX hY hLink hOutside hLoaded
  exact core_emit_fn "l_LeanNative_RV32Kernels_difference" rv32DifferenceDecl x y
    rv32I32Params[0] rv32I32Params[1]
    RV32Kernels.difference LeanNative.RV32Kernels.imageUsesRVC LeanNative.RV32Kernels.differencePC
    LeanNative.RV32Kernels.differenceBytes s fetch allowed data (by rfl) rfl rfl rfl rfl (by decide)
    rv32_difference_pipeEmitFnOK
    (rv32Difference_omni _ {} x y)
    (by
      obtain ⟨hb, _, _, _, _, _, _⟩ := rv32I32Admission "l_LeanNative_RV32Kernels_difference"
        rv32I32Params[0] rv32I32Params[1] rfl rfl (by decide)
        (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
        (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))
        (clamp_i32_idem_ofNat x) (clamp_i32_idem_ofNat y)
      exact hb)
    (LeanNative.RV32Scalar.BoundedImplements.place
      (compressed := LeanNative.RV32Kernels.imageUsesRVC)
      (LeanNative.RV32Kernels.difference_correct)
      (by unfold LeanNative.RV32Scalar.aligned; decide +kernel) (by decide +kernel) (by decide +kernel)
      |>.firstExit)
    hPc hX hY hLink hOutside hLoaded

theorem rv32_maskedRotate_lnir_to_elf_firstExit :
    ∀ (x y : UInt32) (s : LeanNative.RV32Leaf.State) (fetch : LeanNative.RV32Leaf.Fetch)
      (allowed : LeanNative.RV32Memory.Writable) (data : LeanNative.RV32Memory.Bytes),
      s.pc = LeanNative.RV32Kernels.maskedRotatePC →
      s.regs 10 = x →
      s.regs 11 = y →
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) →
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes (s.regs 1) = none →
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes →
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat)
        (steps : Nat) (s' : LeanNative.RV32Leaf.State) (res : UInt32),
        OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) rv32KernelsRawModule)
          (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
            (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
          [] ({} : Heap) rv32MaskedRotateDecl.body
          (rv32I32Obs (BitVec.ofNat 64 res.toNat)) ∧
        emitModuleLLVMExtAttr?
          (selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        lowerModuleChecked
          (selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_maskedRotate") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 res.toBitVec))) ∧
        0 < steps ∧
        LeanNative.RV32Memory.run fetch allowed steps ⟨s, data⟩ = some ⟨s', data⟩ ∧
        s'.pc = s.regs 1 ∧
        (∀ reg, LeanNative.RV32Scalar.temporary reg = false → s'.read reg = s.read reg) ∧
        (∀ index, index < steps → ∃ middle inst,
          LeanNative.RV32Memory.run fetch allowed index ⟨s, data⟩ = some ⟨middle, data⟩ ∧
          middle.pc ≠ s.regs 1 ∧
          LeanNative.RV32Leaf.fetchInst (LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes) middle.pc = some inst ∧
          LeanNative.RV32Leaf.fetchInst fetch middle.pc = some inst) ∧
        res = s'.regs 10 ∧
        res = LeanNative.RV32Kernels.maskedRotate x y := by
  intro x y s fetch allowed data hPc hX hY hLink hOutside hLoaded
  exact core_emit_fn "l_LeanNative_RV32Kernels_maskedRotate" rv32MaskedRotateDecl x y
    rv32I32Params[0] rv32I32Params[1]
    RV32Kernels.maskedRotate LeanNative.RV32Kernels.imageUsesRVC LeanNative.RV32Kernels.maskedRotatePC
    LeanNative.RV32Kernels.maskedRotateBytes s fetch allowed data (by rfl) rfl rfl rfl rfl (by decide)
    rv32_maskedRotate_pipeEmitFnOK
    (rv32MaskedRotate_omni _ {} x y)
    (by
      obtain ⟨hb, _, _, _, _, _, _⟩ := rv32I32Admission "l_LeanNative_RV32Kernels_maskedRotate"
        rv32I32Params[0] rv32I32Params[1] rfl rfl (by decide)
        (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
        (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat))
        (clamp_i32_idem_ofNat x) (clamp_i32_idem_ofNat y)
      exact hb)
    (LeanNative.RV32Scalar.BoundedImplements.place
      (compressed := LeanNative.RV32Kernels.imageUsesRVC)
      (LeanNative.RV32Kernels.maskedRotate_correct)
      (by unfold LeanNative.RV32Scalar.aligned; decide +kernel) (by decide +kernel) (by decide +kernel)
      |>.firstExit)
    hPc hX hY hLink hOutside hLoaded

namespace RV32Mutant

/-- The swapped-branch source proved by the validated flipped-branch image. -/
def rv32SwappedDifference (x y : UInt32) : UInt32 :=
  if x < y then x - y else y - x

theorem rv32SwappedDifference_bounded :
    LeanNative.RV32Scalar.BoundedImplements LeanNative.RV32Kernels.differencePC
      (LeanNative.RV32Kernels.differenceBytes.set 1 0x76) rv32SwappedDifference := by
  rv32_validate

end RV32Mutant

theorem rv32_difference_branch_mutant_refuted :
    ¬ LeanNative.RV32Scalar.FirstExit LeanNative.RV32Kernels.imageUsesRVC
        LeanNative.RV32Kernels.differencePC
        (LeanNative.RV32Kernels.differenceBytes.set 1 0x76)
        LeanNative.RV32Kernels.difference := by
  intro claimed
  have placed : LeanNative.RV32Scalar.Placed LeanNative.RV32Kernels.imageUsesRVC
      LeanNative.RV32Kernels.differencePC
      (LeanNative.RV32Kernels.differenceBytes.set 1 0x76)
      RV32Mutant.rv32SwappedDifference :=
    RV32Mutant.rv32SwappedDifference_bounded.place
      (compressed := LeanNative.RV32Kernels.imageUsesRVC)
      (by unfold LeanNative.RV32Scalar.aligned; decide +kernel) (by decide +kernel) (by decide +kernel)
  have same := claimed.unique placed.firstExit placed.witness (link := 0x400)
    (by unfold LeanNative.RV32Scalar.aligned; decide +kernel) (by decide +kernel)
  have clash := congrFun (congrFun same 1) 2
  revert clash
  decide +kernel

end LeanNative.Proofs.Continuity
