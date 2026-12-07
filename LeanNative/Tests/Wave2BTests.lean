import LeanNative
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole
import LeanNative.Backend.VeIRValidator
import LeanNative.Driver.BuildExe
import LeanNative.Driver.Optimize

/-!
# Wave 2B Executable Regression Suite (`LeanNative.Tests.Wave2BTests`)

Exercises at compile time via `#guard`:
1. All 4 deterministic verified default passes (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`),
   including adversarial regression pins for `.reuse` alias invalidation, self-shadowing bindings,
   `.isShared` borrow-cancellation exclusion, and type-checked `.obj`-only `.reuse` fusion.
2. `VeIRValidator` explicit `VeIRWord` (`.poison` vs `.bits`) leaf `LLVMFn` evaluation (positive algebraic XOR
   equivalence, overshift-poison detection, and poison-operand shift propagation).
3. `BuildExe.stripOverriddenCDefs` C definition body stripping (preventing intra-TU C inlining and
   macOS duplicate symbols) and fail-closed `--lto` validation.
4. Offline `Optimize` fail-closed `<1 ms` `FastCheck` filter, call-expanding Stage-1 `@[csimp]` pure-Lean
   renderer, Stage-2/3 `private theorem` `bv_decide` renderer, and fail-closed `parseBenchStdout`.
-/

namespace LeanNative.Tests.Wave2B

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.VeIRValidator
open LeanNative.Driver
open LeanNative.Driver.BuildExe
open LeanNative.Driver.Optimize

-- 1. Pass 1 (`InlineCases`): inlines `leaf_inc`, folds `cases`-of-`ctor` tag 1,
--    and NEVER folds stale `cases` after in-place `.reuse` of an uncounted `copy` alias!
def leafIncDecl : Decl := {
  name := "leaf_inc"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 0#64)
      (.letOp 2 (.scalar .i64) (.add .i64) [0, 1]
        (.ret 2))
}

def callerBoxCasesDecl : Decl := {
  name := "caller_box_cases"
  params := [{ id := 0, name := "a", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .call 1 (.scalar .i64) "leaf_inc" [0]
      (.alloc 2 1 [] [(1, .i64)]
        (.cases 2
          [ .ctorAlt 0 [] [(3, .i64)] (.ret 3)
          , .ctorAlt 1 [] [(4, .i64)] (.rcDec 2 1 (.ret 4)) ]
          none))
}

def sampleMod : Module := {
  moduleName := "Wave2BSample"
  decls := [leafIncDecl, callerBoxCasesDecl]
}

#guard
  let m1 := InlineCases.runModule sampleMod
  match m1.findDecl? "caller_box_cases" with
  | some d => d.body.isCallFree
  | none => false

-- Regression pin (Grok P0): `alloc y; copy x := y; reuse z x ...; cases y` must NOT fold `cases y` to `y`'s pre-reuse payload!
def aliasReuseCasesCode : Code :=
  .letLit 0 (.scalar .i64) (.word .i64 42#64)
    (.letLit 1 (.scalar .i64) (.word .i64 99#64)
      (.alloc 2 0 [] [(0, .i64)]
        (.letOp 3 .obj .copy [2]
          (.reuse 4 3 0 [] [(1, .i64)]
            (.cases 2 [ .ctorAlt 0 [] [(5, .i64)] (.ret 5) ] none)))))

#guard Code.exactEq (InlineCases.foldCasesCode [] aliasReuseCasesCode) aliasReuseCasesCode

-- 2. Pass 2 (`UnboxScalarTuple`): immediate `.i32` `box`->`unbox`, 64-bit `HeapObj` `alloc`->`projScalar 0`->`rcDec`,
--    and byte-offset `projScalar` on mixed tuples!
def boxUnboxI32Decl : Decl := {
  name := "box_unbox_roundtrip_i32"
  params := [{ id := 0, name := "x", ty := .scalar .i32 }]
  retTy := .scalar .i32
  body :=
    .letOp 1 .obj (.box .i32) [0]
      (.letOp 2 (.scalar .i32) (.unbox .i32) [1]
        (.ret 2))
}

#guard
  let d' := UnboxScalarTuple.runDecl boxUnboxI32Decl
  Code.exactEq d'.body (.letOp 2 (.scalar .i32) .copy [0] (.ret 2))

def boxUnboxI64Decl : Decl := {
  name := "box_unbox_roundtrip_i64"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .alloc 1 0 [] [(0, .i64)]
      (.letOp 2 (.scalar .i64) (.projScalar 0 .i64) [1]
        (.rcDec 1 1 (.ret 2)))
}

#guard
  let d' := UnboxScalarTuple.runDecl boxUnboxI64Decl
  Code.exactEq d'.body (.letOp 2 (.scalar .i64) .copy [0] (.ret 2))

def mixedTupleProjDecl : Decl := {
  name := "mixed_tuple_byte_offset"
  params := [
    { id := 0, name := "o", ty := .obj },
    { id := 1, name := "b", ty := .scalar .i8 },
    { id := 2, name := "w", ty := .scalar .i64 }
  ]
  retTy := .scalar .i64
  body :=
    .alloc 3 0 [0] [(1, .i8), (2, .i64)]
      (.letOp 4 (.scalar .i64) (.projScalar 9 .i64) [3]
        (.rcDec 3 1 (.ret 4)))
}

#guard
  let d' := UnboxScalarTuple.runDecl mixedTupleProjDecl
  Code.exactEq d'.body (.letOp 4 (.scalar .i64) .copy [2] (.rcDec 0 1 (.ret 4)))

-- 3. Pass 3 (`PerceusReuse`): cancels read-only RC borrow pair, blocks borrow cancel across `.isShared`,
--    fuses `rcDec 1 + alloc` on `.obj` slots, and refuses `.reuse` on scalar slots!
def borrowAcrossIsSharedCode : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i8) .isShared [0]
      (.rcDec 0 1
        (.ret 1)))

#guard Code.exactEq (PerceusReuse.perceusCode [0] borrowAcrossIsSharedCode) borrowAcrossIsSharedCode

def borrowAndReuseCode : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1
        (.rcDec 2 1
          (.alloc 3 0 [] [(1, .i64)]
            (.ret 3)))))

#guard
  let c' := PerceusReuse.perceusCode [0, 2] borrowAndReuseCode
  Code.exactEq c'
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.reuse 3 2 0 [] [(1, .i64)]
        (.ret 3)))

-- Scalar slot `2` (not in `objVars = [0]`) must NOT fuse into `.reuse`!
#guard
  let cScalar := PerceusReuse.perceusCode [0] borrowAndReuseCode
  Code.exactEq cScalar
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 2 1
        (.alloc 3 0 [] [(1, .i64)]
          (.ret 3))))

-- 4. Pass 4 (`WordPeephole`): folds `x * 8 -> x <<< 3`, and NEVER folds self-shadowed `v0 := bxor v0 v1; v2 := bxor v0 v1`!
def mul8PeepholeDecl : Decl := {
  name := "mul8_kernel"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 8#64)
      (.letOp 2 (.scalar .i64) (.mul .i64) [0, 1]
        (.ret 2))
}

#guard
  let dOpt := WordPeephole.runDecl mul8PeepholeDecl
  let fc := fastCheckDeclPair mul8PeepholeDecl dOpt
  fc.passed && fc.samplesTested > 0 && !Decl.exactEq mul8PeepholeDecl dOpt

def selfShadowXorDecl : Decl := {
  name := "self_shadow_xor"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }, { id := 1, name := "y", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letOp 0 (.scalar .i64) (.bxor .i64) [0, 1]
      (.letOp 2 (.scalar .i64) (.bxor .i64) [0, 1]
        (.ret 2))
}

#guard
  let dOpt := WordPeephole.runDecl selfShadowXorDecl
  let fc := fastCheckDeclPair selfShadowXorDecl dOpt
  fc.passed && fc.samplesTested > 0 && Code.exactEq dOpt.body selfShadowXorDecl.body

-- 5. Full 4-pass `Transform.optimizeModule` pipeline + `stripOverriddenCDefs` + `--lto` validation:
#guard
  let (mOpt, receipts) := Transform.optimizeModule sampleMod
  receipts.length == 8 &&
  match mOpt.findDecl? "caller_box_cases" with
  | some d =>
    d.body.isCallFree &&
    (LeanNative.Backend.LLVMLower.lowerDeclChecked d .x86_64).isSome
  | none => false

#guard
  let sampleC := "LEAN_EXPORT uint64_t l_keep(uint64_t a){\nreturn a;\n}\nLEAN_EXPORT uint64_t l_drop(uint64_t a){\nif (a){\nreturn a + 1;\n}\nreturn 0;\n}\n"
  let stripped := stripOverriddenCDefs sampleC ["l_drop"]
  (stripped.splitOn "LEAN_EXPORT uint64_t l_drop(uint64_t a);").length == 2 &&
  (stripped.splitOn "return a + 1;").length == 1 &&
  (stripped.splitOn "return a;").length == 2

#guard (planBackendDispatch .hybrid "M" [] "bogus_lto").isOk == false

-- 6. `VeIRValidator` explicit `VeIRWord` (`.poison` vs `.bits`) leaf `LLVMFn` checks:
def veirSafeFn : LLVMFn := {
  name := "safe_shl"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [
      .and_ "m" .i64 (.reg "b") (.constInt .i64 63#64),
      .shl "r" .none .i64 (.reg "a") (.reg "m")
    ]
    term := .ret (some (.int .i64, .reg "r"))
  }]
}

def veirOvershiftFn : LLVMFn := {
  name := "overshift_shl"
  retTy := .int .i64
  params := [{ name := "a", ty := .int .i64 }, { name := "b", ty := .int .i64 }]
  blocks := [{
    label := "entry"
    body := [.shl "r" .none .i64 (.reg "a") (.reg "b")]
    term := .ret (some (.int .i64, .reg "r"))
  }]
}

#guard evalVeIRLeafFn veirSafeFn [5#64, 64#64] == .ok (.bits .i64 5#64)
#guard evalVeIRLeafFn veirOvershiftFn [5#64, 64#64] == .ok .poison
#guard stepVeIRInstr [("a", .poison), ("b", .bits .i64 1#64)] (.shl "r" .none .i64 (.reg "a") (.reg "b")) ==
  some [("r", .poison), ("a", .poison), ("b", .bits .i64 1#64)]

-- 7. Offline `Optimize` call-expanding Stage-1/2 renderers & fail-closed `parseBenchStdout`:
def callerWithCallDecl : Decl := {
  name := "l_caller_with_call"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .call 1 (.scalar .i64) "mul8_kernel" [0] (.letOp 2 (.scalar .i64) (.not .i64) [1] (.ret 2))
}

#guard
  (renderPureLeanBody? callerWithCallDecl.body [mul8PeepholeDecl]).isSome &&
  (renderBitVecCertBody? callerWithCallDecl.body [mul8PeepholeDecl]).isSome &&
  medianNat [50, 10, 30, 20, 40] == 30 &&
  parseBenchStdout "1000000 0 98765\n" == (1000000, 0, 98765) &&
  (parseBenchStdout "unparseable\n").2.1 == 1 &&
  (parseBenchStdout "").2.1 == 1

end LeanNative.Tests.Wave2B
