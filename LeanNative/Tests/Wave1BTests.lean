import LeanNative
import LeanNativeProofs

/-!
# Wave 1B Executable Test Suite (`LeanNative.Tests.Wave1BTests`)

Tests:
1. `LNIR0` constructors, exact structural equality, and `jp`/`jmp` loop + `cases` + `guard` lowering to `LLVMAst`
   with `PhiNode` attachment and `PP.ppModule` / `parseModule` roundtrip.
2. `OmniEval` heap reference counting (`heapAlloc`, `heapRcInc`, `heapRcDec` deep chain without false UB,
   and `heapReuse` exclusive `rc == 1` in-place vs shared `rc > 1` fresh allocation vs self-alias/dangling rejection).
3. LCNF lowering and validation distinguish ordinary decrement from shallow deletion.
4. `twins` detector (detects twin declarations and `"kept for"` / `"legacy"` / `"deprecated"` comments).
5. Line-locked `TRUSTED.md` gate (detects unlisted `unsafe`/`bv_decide`/`@[inline, extern]` markers and line-count drift).
-/

namespace LeanNative.Tests.Wave1BTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.FastCheck
open LeanNative.Lint.Twins
open LeanNative.Lint.TrustedGate
open LeanNative.Driver
open LeanNative.Semantics

-- 1. LNIR0 loop (`jp` + `jmp` + `cases` + `guard`) lowers cleanly to `LLVMAst` with `PhiNode`s and roundtrips!
def sumLoopLNIR0 : LNIR0.Decl := {
  name := "lnir0_sum_to_n"
  params := [{ id := 0, name := "n", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 0#64)
      (.letLit 2 (.scalar .i64) (.word .i64 1#64)
        (.guard (.nonZero .i64 0)
          (.jp 0 [{ id := 10, name := "i", ty := .scalar .i64 }, { id := 11, name := "acc", ty := .scalar .i64 }]
            (.letOp 12 (.scalar .i1) (.ult .i64) [10, 0]
              (.cases 12
                [ .litAlt (.word .i1 1#64)
                    (.letOp 13 (.scalar .i64) (.add .i64) [11, 10]
                      (.letOp 14 (.scalar .i64) (.add .i64) [10, 2]
                        (.jmp 0 [14, 13]))) ]
                (some (.ret 11))))
            (.jmp 0 [1, 1]))
          (.ret 1)))
}

#guard (lowerDeclChecked sumLoopLNIR0 .x86_64).isSome
#guard match lowerDeclChecked sumLoopLNIR0 .x86_64 with
  | some m =>
    m.fns.any (fun fn => fn.blocks.any (fun b => b.phis.length == 2)) &&
    LeanNative.Backend.LLVMAst.parseModule (LeanNative.Backend.LLVMAst.PP.ppModule m) == some m
  | none => false

-- 2. HeapObj & Perceus `heapReuse` exclusive vs shared vs self-alias rejection
#guard Id.run do
  let some (p0, h1) := heapAlloc {} 0 [] [(.i64, 42#64)] | return false
  -- Exclusive reuse (rc == 1): reuses the exact address of p0 in place!
  let some (pReused, h2) := heapReuse h1 p0 1 [] [(.i64, 99#64)] | return false
  if pReused != p0 then return false
  if denote h2 pReused != some (.node 1 [] [(.i64, 99#64)]) then return false
  -- Shared reuse (rc == 2): leaves p0 intact at 99 and allocates a fresh address!
  let some h3 := heapRcInc h2 pReused 1 | return false
  let some (pFresh, h4) := heapReuse h3 pReused 2 [] [(.i64, 77#64)] | return false
  if pFresh == pReused then return false
  if denote h4 pReused != some (.node 1 [] [(.i64, 99#64)]) then return false
  if denote h4 pFresh != some (.node 2 [] [(.i64, 77#64)]) then return false
  -- Self-alias reuse (`p0 ∈ objs` with `rc == 1`) must fail closed (`none`)!
  let some (pSelf, h5) := heapAlloc {} 0 [.imm 0] [] | return false
  if (heapReuse h5 pSelf 0 [pSelf] []).isSome then return false
  return true

-- 3. Deep `heapRcDec` chain ending in `.imm` does NOT hit off-by-1 fuel exhaustion
#guard Id.run do
  let some (n1, h1) := heapAlloc {} 0 [.imm 7] [] | return false
  let some (n2, h2) := heapAlloc h1 0 [n1] [] | return false
  let some (n3, h3) := heapAlloc h2 0 [n2] [] | return false
  match heapRcDec h3 n3 1 with
  | some hFinal => hFinal.cells.isEmpty
  | none => false

-- Keep both variables bound and the symbol identical so only the operation changes.
private def rcFixture (shallow : Bool) : Lean.Compiler.LCNF.Decl .impure :=
  let x : Lean.FVarId := ⟨`x⟩
  let y : Lean.FVarId := ⟨`y⟩
  let ty := Lean.mkConst `Nat
  let k : Lean.Compiler.LCNF.Code .impure := .return y
  { name := `rcExample
    levelParams := []
    type := .forallE `x ty (.forallE `y ty ty .default) .default
    params := #[{ fvarId := x, binderName := `x, type := ty, borrow := false },
                { fvarId := y, binderName := `y, type := ty, borrow := false }]
    safe := true
    value := .code (if shallow then .del x k else .dec x 1 true false none k)
    recursive := false
    inlineAttr? := none }

#guard match lowerImpureDecl (rcFixture true) with
  | .error msg => msg == "unsupported LCNF del: requires shallow constructor deletion"
  | .ok _ => false

-- The real decrement image doubles as a forged translation of the shallow deletion.
#guard Id.run do
  let src := rcFixture false
  let .ok d := lowerImpureDecl src | return false
  let .rcDec 0 1 (.ret 1) := d.body | return false
  return LeanNative.Proofs.Ingest.validateDecl src d &&
    !LeanNative.Proofs.Ingest.validateDecl (rcFixture true) d

-- 4. `twins` detector positive & negative pins
#guard (findTwinPairs [("LeanNative.Foo.eval", "A.lean", 1), ("LeanNative.Foo.parse", "A.lean", 5)]).isEmpty
#guard !(findTwinPairs [("LeanNative.Foo.eval", "A.lean", 1), ("LeanNative.Foo.evalLegacy", "A.lean", 5)]).isEmpty
#guard !(findTwinPairs [("LeanNative.Foo.step", "A.lean", 1), ("LeanNative.Foo.step2", "A.lean", 5)]).isEmpty
#guard !(findKeptCommentLines "  kept for compatibility  \n").isEmpty

-- 5. `TRUSTED.md` & `layering` gate positive & negative pins (including interpolated/raw strings, qualified attrs, Lean 4.36 module imports)
#guard !(scanLeanCode "Bad.lean" "@[inline, extern \"c_fn\"] def f : Nat := 0").2.isEmpty
#guard !(scanLeanCode "BadQual.lean" "@[Lean.extern \"c_fn\"] def f : Nat := 0").2.isEmpty
#guard !(scanLeanCode "BadImpl.lean" "@[Lean.implemented_by g] def f : Nat := 0").2.isEmpty
#guard !(scanLeanCode "Bad2.lean" "def t : Bool := by native_decide").1.isEmpty
#guard !(scanLeanCode "BadInterp.lean" (splitCommentsAndStrings "def x := s!\"{by sorry}\"").1).1.isEmpty
#guard !(scanLeanCode "BadRaw.lean" (splitCommentsAndStrings "def r := r#\"a \" b\"#\ndef u : Nat := by sorry").1).1.isEmpty
#guard !(checkCoreLayering "LeanNative/IR/LNIR0.lean" "import LeanNative.Proofs.WP").isEmpty
#guard !(checkCoreLayering "LeanNative/IR/LNIR0.lean" "private import LeanNative.Proofs.WP").isEmpty
#guard !(checkCoreLayering "LeanNative/IR/LNIR0.lean" "public meta import LeanNative.Proofs.WP").isEmpty
#guard !(checkCoreLayering "LeanNative/IR/LNIR0.lean" "import all LeanNative.Proofs.WP").isEmpty
#guard !(checkCoreLayering "LeanNative.lean" "import LeanNative.Metal.Syntax").isEmpty
#guard parseTrustedMd "`runtime/lean_native_rt.c`, 114 lines\n" == [("runtime/lean_native_rt.c", 114, 1)]

-- 6. BackendMode dispatch checks
#guard (planBackendDispatch .lnir "Mod" [{ name := "f", proved := true, compiledNative := false }]).isOk == false
#guard match planBackendDispatch .hybrid "Mod"
    [{ name := "f", proved := true, compiledNative := true }, { name := "main", proved := false, compiledNative := false }] with
  | .ok r => r.provedDecls == ["f"] && r.fallbackDecls == ["main"] && r.fullyProvedClosure == false
  | .error _ => false

-- 7. Adversarial audit regression pins (sdiv/srem INT_MIN/-1 & .i1, sproj byte offsets, 64-bit vs 32-bit box, sibling/dead JPs, unique SSA regs, ill-typed rejection)
#guard evalPrimOp (.sdiv .i8) [.word .i8 0x80#64, .word .i8 0xFF#64] {} == some (.word .i8 0x80#64)
#guard evalPrimOp (.srem .i8) [.word .i8 0x80#64, .word .i8 0xFF#64] {} == some (.word .i8 0x00#64)
#guard evalPrimOp (.sdiv .i1) [.word .i1 1#64, .word .i1 1#64] {} == some (.word .i1 1#64)
#guard evalPrimOp (.srem .i1) [.word .i1 1#64, .word .i1 1#64] {} == some (.word .i1 0#64)
#guard (evalPrimOp (.box .i64) [.word .i64 42#64] {}).isNone
#guard evalPrimOp (.box .i32) [.word .i32 42#64] {} == some (.imm 42)
#guard Id.run do
  -- `Pair (a : Object, b : UInt64, c : UInt64)` (`num_objs = 1`, `b` at byte 8, `c` at byte 16):
  let some (p, h1) := heapAlloc {} 0 [.imm 0] [(.i64, 111#64), (.i64, 222#64)] | return false
  evalPrimOp (.projScalar 8 .i64) [p] h1 == some (.word .i64 111#64) &&
  evalPrimOp (.projScalar 16 .i64) [p] h1 == some (.word .i64 222#64) &&
  (evalPrimOp (.projScalar 0 .i64) [p] h1).isNone

-- Sibling `.jp 0` + dead `.jp 9` + shadowed `VarId 5` in both branches of `.guard` lower with unique labels & unique SSA defs:
def siblingAndDeadJpDecl : LNIR0.Decl := {
  name := "lnir0_sibling_dead_jp"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .jp 9 [{ id := 20, name := "u", ty := .scalar .i64 }]
      (.guard (.nonZero .i64 20) (.ret 20) (.ret 0))
      (.guard (.nonZero .i64 0)
        (.letOp 5 (.scalar .i64) (.add .i64) [0, 0]
          (.jp 0 [{ id := 7, name := "a", ty := .scalar .i64 }] (.ret 7) (.jmp 0 [5])))
        (.letOp 5 (.scalar .i64) (.mul .i64) [0, 0]
          (.jp 0 [{ id := 8, name := "b", ty := .scalar .i64 }] (.ret 8) (.jmp 0 [5]))))
}

#guard match lowerDeclChecked siblingAndDeadJpDecl .x86_64 with
  | some m =>
    match m.fns with
    | [fn] =>
      let lbls := fn.blocks.map (·.label)
      hasNoDupStr lbls && fn.blocks.all (fun b => b.label != "jp0" || lbls.count "jp0" == 1)
    | _ => false
  | none => false

-- Ill-typed `ret i64 %v_i32` must fail closed (`none`) in `lowerDeclChecked`:
#guard (lowerDeclChecked {
  name := "bad_ret_ty"
  params := [{ id := 0, name := "x", ty := .scalar .i32 }]
  retTy := .scalar .i64
  body := .ret 0
} .x86_64).isNone

-- 6. D1 regression (C-ABI extension attributes, target-aware): on targets whose C ABI
--    extends narrow unsigned args/returns (x86-64 SysV, Darwin, RISC-V LP64) the `ExtAttrs`
--    post-pass marks narrow `declare`/`define` params and returns `zeroext`, so clang `-O2`
--    emits `movzbl`/`movzwl` at call sites. AArch64 Linux (AAPCS64) gets no attribute: clang
--    emits none for `uint8_t`/`uint16_t`, and a `zeroext` there drops masks stock C relies on.
def extAttrSampleU8 : LNIR0.Decl := {
  name := "ext_attr_u8"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i32
  body :=
    .letOp 1 (.scalar .i8) (.trunc .i64 .i8) [0]
      (.call 2 (.scalar .i32) "lean_native_rt_uint8_to_uint32" [1] (.ret 2))
}

def extAttrShimRet : LNIR0.Decl := {
  name := "ext_attr_shim_ret"
  params := [{ id := 0, name := "o", ty := .obj }, { id := 1, name := "w", ty := .scalar .i16 }]
  retTy := .scalar .i8
  body := .call 2 (.scalar .i8) "lean_native_rt_is_scalar" [0] (.ret 2)
}

def extAttrWitness : LNIR0.Module :=
  { moduleName := "ext_attr_m", decls := [extAttrSampleU8, extAttrShimRet] }

def extAttrText? (arch : TargetArch) : Option String :=
  LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? extAttrWitness arch

def hasAll (ll : String) (needles : List String) : Bool :=
  needles.all fun n => (ll.splitOn n).length == 2

def extAttrExpected : List String :=
  [ "declare i32 @lean_native_rt_uint8_to_uint32(i8 zeroext)",
    "declare zeroext i8 @lean_native_rt_is_scalar(ptr)",
    "define ccc zeroext i8 @ext_attr_shim_ret(ptr %v0_0, i16 zeroext %v1_1)" ]

-- Extending targets: every narrow declare/define param and return carries `zeroext`.
#guard [TargetArch.x86_64, .macosArm64, .macosX86_64, .riscv64].all fun a =>
  match extAttrText? a with
  | some ll => hasAll ll extAttrExpected
  | none => false

-- AArch64 Linux (AAPCS64): no extension attribute anywhere in the module.
#guard match extAttrText? .arm64 with
  | some ll =>
    (ll.splitOn "zeroext").length == 1 && (ll.splitOn "signext").length == 1 &&
      hasAll ll [ "declare i32 @lean_native_rt_uint8_to_uint32(i8)",
                  "declare i8 @lean_native_rt_is_scalar(ptr)",
                  "define ccc i8 @ext_attr_shim_ret(ptr %v0_0, i16 %v1_1)" ]
  | none => false

-- The frozen lowering itself carries no extension attributes on any target.
#guard match emitModuleLLVM? extAttrWitness .x86_64 with
  | some ll => (ll.splitOn "zeroext").length == 1
  | none => false

-- The post-pass output parses back, and `ppModule ∘ parseModule` is the identity on it.
#guard [TargetArch.x86_64, .arm64, .macosArm64].all fun a =>
  match extAttrText? a with
  | some ll =>
    match LeanNative.Backend.LLVMAst.parseModule ll with
    | some m => LeanNative.Backend.LLVMAst.PP.ppModule m == ll
    | none => false
  | none => false

-- Host detection: an unrecognised `System.Platform.target` maps to `.hostUnknown`, never `.x86_64`.
#guard TargetArch.ofPlatformTarget false "x86_64-unknown-linux-gnu" == .x86_64
#guard TargetArch.ofPlatformTarget false "aarch64-unknown-linux-gnu" == .arm64
#guard TargetArch.ofPlatformTarget false "arm64-unknown-linux-gnu" == .arm64
#guard TargetArch.ofPlatformTarget false "riscv64-unknown-linux-gnu" == .riscv64
#guard TargetArch.ofPlatformTarget true "arm64-apple-darwin" == .macosArm64
#guard TargetArch.ofPlatformTarget false "powerpc64le-unknown-linux-gnu" == .hostUnknown
#guard TargetArch.ofPlatformTarget false "s390x-ibm-linux" == .hostUnknown
#guard TargetArch.ofPlatformTarget false "" == .hostUnknown
#guard !LeanNative.Backend.ExtAttrs.extendsNarrowArgs .hostUnknown

-- Unknown host: its narrow-integer extension convention is unknown, so native emission fails closed.
#guard TargetArch.hostUnknown.triple == "" && TargetArch.hostUnknown.dataLayout == ""
#guard extAttrText? .hostUnknown == none
#guard (lowerModuleChecked extAttrWitness .hostUnknown).all fun ll =>
  (LeanNative.Backend.ExtAttrs.verifyAnnotatedExtAttrs? .hostUnknown ll).isNone

-- The re-gate rejects a module that does not roundtrip (a function with no blocks).
def malformedLL : LeanNative.Backend.LLVMAst.LLVMModule :=
  { fns := [{ name := "bad", retTy := .int .i8, params := [], blocks := [] }] }

#guard (verifyModuleRoundtrip malformedLL).isNone
#guard (LeanNative.Backend.ExtAttrs.verifyAnnotatedExtAttrs? .x86_64 malformedLL).isNone

-- The post-pass output is re-gated by `verifyModuleRoundtrip`: it is exactly the printed,
-- roundtrip-verified annotated module on every target.
#guard [TargetArch.x86_64, .arm64, .riscv64, .macosArm64, .macosX86_64].all fun a =>
  match lowerModuleChecked extAttrWitness a with
  | some ll =>
    let ann := LeanNative.Backend.ExtAttrs.annotateExtAttrs a ll
    (verifyModuleRoundtrip ann).isSome &&
      extAttrText? a == (verifyModuleRoundtrip ann).map LeanNative.Backend.LLVMAst.PP.ppModule
  | none => false

end LeanNative.Tests.Wave1BTests
