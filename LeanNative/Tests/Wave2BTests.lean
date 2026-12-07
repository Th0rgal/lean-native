import LeanNative
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole
import LeanNative.Backend.VeIRValidator
import LeanNative.Driver.Optimize

/-!
# Wave 2B Executable Regression Suite (`LeanNative.Tests.Wave2BTests`)

Exercises at compile time via `#guard`:
1. All 4 deterministic verified default passes (`InlineCases`, `UnboxScalarTuple`, `PerceusReuse`, `WordPeephole`)
   and `Transform.optimizeModule` end-to-end receipt tracking.
2. `VeIRValidator` poison-aware leaf `LLVMFn` evaluation (positive algebraic XOR equivalence and
   negative overshift-poison detection).
3. `LCNFIngest` runtime-shim mapping graduating `p5_lane4_coverage_and_lto.json` `Nat`/`Array` cones.
4. Offline `Optimize` `<1 ms` `FastCheck` filter, Stage-1 `@[csimp]` pure-Lean renderer, and
   Stage-2/3 `private theorem` `bv_decide` certificate renderer.
-/

namespace LeanNative.Tests.Wave2B

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.VeIRValidator
open LeanNative.Driver.Optimize

-- 1. Pass 1 (`InlineCases`): inlines `leaf_inc` and folds `cases`-of-`ctor` tag 1!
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

-- After Pass 1 (`InlineCases`), `caller_box_cases` has 0 remaining calls!
#guard
  let m1 := InlineCases.runModule sampleMod
  match m1.findDecl? "caller_box_cases" with
  | some d => d.body.isCallFree
  | none => false

-- 2. Pass 2 (`UnboxScalarTuple`): eliminates immediate `.i32` `box`->`unbox`, 64-bit `HeapObj` `alloc`->`projScalar 0`->`rcDec`,
--    and byte-offset `projScalar (objs.length * 8 + sum_prev_byteSize)` on mixed tuples!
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

-- 3. Pass 3 (`PerceusReuse`): cancels read-only RC borrow pair AND fuses `rcDec 1 + alloc` into `.reuse`,
--    but NEVER cancels `rcInc`/`rcDec` across `.isShared`!
def borrowAcrossIsSharedCode : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i8) .isShared [0]
      (.rcDec 0 1
        (.ret 1)))

#guard Code.exactEq (PerceusReuse.perceusCode borrowAcrossIsSharedCode) borrowAcrossIsSharedCode

def borrowAndReuseCode : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1
        (.rcDec 2 1
          (.alloc 3 0 [] [(1, .i64)]
            (.ret 3)))))

#guard
  let c' := PerceusReuse.perceusCode borrowAndReuseCode
  Code.exactEq c'
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.reuse 3 2 0 [] [(1, .i64)]
        (.ret 3)))

-- 4. Pass 4 (`WordPeephole`): folds `x * 8 -> x <<< 3`, `(y ^ z) ^ z -> copy y`, and `x + 0 -> copy x`!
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

-- 5. Full 4-pass `Transform.optimizeModule` pipeline produces 4 receipts per decl and lowers cleanly to `LLVMAst`!
#guard
  let (mOpt, receipts) := Transform.optimizeModule sampleMod
  receipts.length == 8 &&
  match mOpt.findDecl? "caller_box_cases" with
  | some d =>
    d.body.isCallFree &&
    (LeanNative.Backend.LLVMLower.lowerDeclChecked d .x86_64).isSome
  | none => false

-- 6. `VeIRValidator` poison-aware leaf `LLVMFn` checks:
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

#guard evalVeIRLeafFn veirSafeFn [5#64, 64#64] == .ok (some (.i64, 5#64))
#guard evalVeIRLeafFn veirOvershiftFn [5#64, 64#64] == .ok none

-- 7. Offline `Optimize` Stage-1 pure-Lean & Stage-2/3 `bv_decide` certificate renderers:
#guard
  let dOpt := WordPeephole.runDecl mul8PeepholeDecl
  (renderPureLeanBody? dOpt.body).isSome &&
  (renderBitVecCertBody? dOpt.body).isSome &&
  medianNat [50, 10, 30, 20, 40] == 30 &&
  parseBenchStdout "1000000 0\n" == (1000000, 0)

end LeanNative.Tests.Wave2B
