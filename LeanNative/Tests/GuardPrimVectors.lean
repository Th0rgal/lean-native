import LeanNative
import LeanNativeProofs

/-!
# Guard-Condition & Conversion Primitive Differential Vectors (`LeanNative.Tests.GuardPrimVectors`)

Differential vectors for the guard-condition and conversion/select primitive surface (LN-A5):
reference-evaluator truth pins, heap-dependent cases on live cells, fail-closed cases on dead or
missing operands, and a lowering + print/parse roundtrip for a declaration exercising each family.
-/

namespace LeanNative.Tests.GuardPrimVectors

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMLower
open LeanNative.Semantics

/-! ## A. `GuardCond` truth pins via `evalGuard` (pure cases, no heap) -/

#guard evalGuard (.constBool true) [] {} == some true
#guard evalGuard (.constBool false) [] {} == some false

#guard evalGuard (.varTrue 0) [(0, .word .i1 1#64)] {} == some true
#guard evalGuard (.varTrue 0) [(0, .word .i1 0#64)] {} == some false
#guard evalGuard (.varTrue 0) [] {} == none

#guard evalGuard (.wordEq .i64 0 1) [(0, .word .i64 5#64), (1, .word .i64 5#64)] {} == some true
#guard evalGuard (.wordEq .i64 0 1) [(0, .word .i64 5#64), (1, .word .i64 6#64)] {} == some false
#guard evalGuard (.wordEq .i64 0 1) [(0, .word .i64 5#64)] {} == none

#guard evalGuard (.wordUlt .i64 0 1) [(0, .word .i64 1#64), (1, .word .i64 2#64)] {} == some true
#guard evalGuard (.wordUlt .i64 0 1) [(0, .word .i64 2#64), (1, .word .i64 1#64)] {} == some false
#guard evalGuard (.wordUlt .i64 0 1) [(0, .word .i64 2#64), (1, .word .i64 2#64)] {} == some false
-- Unsigned wraparound pins: the maximum 64-bit word is not `ult` 0, and 0 is `ult` it.
#guard evalGuard (.wordUlt .i64 0 1)
  [(0, .word .i64 0xFFFFFFFFFFFFFFFF#64), (1, .word .i64 0#64)] {} == some false
#guard evalGuard (.wordUlt .i64 0 1)
  [(0, .word .i64 0#64), (1, .word .i64 0xFFFFFFFFFFFFFFFF#64)] {} == some true
-- Narrow-width pins: `ult`/`eq` clamp to the declared width, so bits above it do not count.
-- `0x100000001` at `.i32` is `1`, which is `ult` `2` and `eq` to `1`.
#guard evalGuard (.wordUlt .i32 0 1) [(0, .word .i32 1#64), (1, .word .i32 2#64)] {} == some true
#guard evalGuard (.wordUlt .i32 0 1) [(0, .word .i32 2#64), (1, .word .i32 1#64)] {} == some false
#guard evalGuard (.wordUlt .i32 0 1) [(0, .word .i32 2#64), (1, .word .i32 2#64)] {} == some false
#guard evalGuard (.wordUlt .i32 0 1)
  [(0, .word .i32 0x100000001#64), (1, .word .i32 2#64)] {} == some true
#guard evalGuard (.wordUlt .i16 0 1) [(0, .word .i16 1#64), (1, .word .i16 2#64)] {} == some true
#guard evalGuard (.wordUlt .i16 0 1) [(0, .word .i16 2#64), (1, .word .i16 1#64)] {} == some false
#guard evalGuard (.wordUlt .i16 0 1) [(0, .word .i16 2#64), (1, .word .i16 2#64)] {} == some false
#guard evalGuard (.wordEq .i32 0 1) [(0, .word .i32 5#64), (1, .word .i32 5#64)] {} == some true
#guard evalGuard (.wordEq .i32 0 1) [(0, .word .i32 5#64), (1, .word .i32 6#64)] {} == some false
#guard evalGuard (.wordEq .i32 0 1)
  [(0, .word .i32 0x100000001#64), (1, .word .i32 1#64)] {} == some true
#guard evalGuard (.wordEq .i16 0 1) [(0, .word .i16 5#64), (1, .word .i16 5#64)] {} == some true
#guard evalGuard (.wordEq .i16 0 1) [(0, .word .i16 5#64), (1, .word .i16 6#64)] {} == some false

#guard evalGuard (.conj (.constBool true) (.constBool true)) [] {} == some true
#guard evalGuard (.conj (.constBool true) (.constBool false)) [] {} == some false
-- Behavior pin: `conj` evaluates its right conjunct even when the left is already false, so a
-- missing right operand yields `none` (fail-closed, no short-circuit).
#guard evalGuard (.conj (.constBool false) (.varTrue 0)) [] {} == none

/-! ## B. Heap-dependent `GuardCond`s on live, shared, and dead cells -/

-- `hasTag` on a live cell: the allocated tag matches, a different tag does not, and a dead
-- address fails closed. Behavior pin: a word operand yields `none` (fail-closed).
#guard Id.run do
  let some (p, h1) := heapAlloc {} 7 [] [] | return false
  let .ptr a := p | return false
  evalGuard (.hasTag 0 7) [(0, p)] h1 == some true &&
  evalGuard (.hasTag 0 8) [(0, p)] h1 == some false &&
  evalGuard (.hasTag 0 7) [(0, .word .i64 7#64)] h1 == none &&
  evalGuard (.hasTag 0 7) [(0, p)] (h1.eraseCell a) == none

-- `isUniqueObj`: `rc = 1` is unique; after `heapRcInc` (`rc = 2`) it is not; dead address fails closed.
#guard Id.run do
  let some (p, h1) := heapAlloc {} 0 [] [] | return false
  if evalGuard (.isUniqueObj 0) [(0, p)] h1 != some true then return false
  let some h2 := heapRcInc h1 p 1 | return false
  if evalGuard (.isUniqueObj 0) [(0, p)] h2 != some false then return false
  let .ptr a := p | return false
  evalGuard (.isUniqueObj 0) [(0, p)] (h2.eraseCell a) == none

-- `ptrDisjoint`: two distinct live allocations are disjoint, a pointer is not disjoint from
-- itself, and one dead operand fails closed.
#guard Id.run do
  let some (p, h1) := heapAlloc {} 0 [] [] | return false
  let some (q, h2) := heapAlloc h1 0 [] [] | return false
  if evalGuard (.ptrDisjoint 0 1) [(0, p), (1, q)] h2 != some true then return false
  if evalGuard (.ptrDisjoint 0 1) [(0, p), (1, p)] h2 != some false then return false
  let .ptr aq := q | return false
  evalGuard (.ptrDisjoint 0 1) [(0, p), (1, q)] (h2.eraseCell aq) == none

/-! ## C. Conversion / select `PrimOp` pins via `evalPrimOp` -/

#guard evalPrimOp (.sub .i64) [.word .i64 5#64, .word .i64 3#64] {} == some (.word .i64 2#64)
-- Two's-complement pin: `0 - 1` wraps to the maximum 64-bit word.
#guard evalPrimOp (.sub .i64) [.word .i64 0#64, .word .i64 1#64] {}
  == some (.word .i64 0xFFFFFFFFFFFFFFFF#64)

#guard evalPrimOp (.neg .i64) [.word .i64 0#64] {} == some (.word .i64 0#64)
-- Wrap pin: negating 1 at `.i64` gives the maximum 64-bit word.
#guard evalPrimOp (.neg .i64) [.word .i64 1#64] {} == some (.word .i64 0xFFFFFFFFFFFFFFFF#64)

#guard evalPrimOp (.zext .i8 .i64) [.word .i8 0xFF#64] {} == some (.word .i64 0xFF#64)
-- Sign-fill pin: `sext .i8 .i64` of `0xFF` fills every upper bit.
#guard evalPrimOp (.sext .i8 .i64) [.word .i8 0xFF#64] {}
  == some (.word .i64 0xFFFFFFFFFFFFFFFF#64)
-- Narrow-width pins: `.i16` and `.i32` zero-extend the low bits and sign-fill from their own
-- sign bit, not from bit 7.
#guard evalPrimOp (.zext .i16 .i64) [.word .i16 0xFFFF#64] {} == some (.word .i64 0xFFFF#64)
#guard evalPrimOp (.sext .i16 .i64) [.word .i16 0xFFFF#64] {}
  == some (.word .i64 0xFFFFFFFFFFFFFFFF#64)
#guard evalPrimOp (.zext .i32 .i64) [.word .i32 0xFFFFFFFF#64] {} == some (.word .i64 0xFFFFFFFF#64)
#guard evalPrimOp (.sext .i32 .i64) [.word .i32 0xFFFFFFFF#64] {}
  == some (.word .i64 0xFFFFFFFFFFFFFFFF#64)
#guard evalPrimOp (.trunc .i64 .i8) [.word .i64 0x1FF#64] {} == some (.word .i8 0xFF#64)
#guard evalPrimOp (.trunc .i64 .i16) [.word .i64 0x1FFFF#64] {} == some (.word .i16 0xFFFF#64)
#guard evalPrimOp (.trunc .i64 .i32) [.word .i64 0x1FFFFFFFF#64] {} == some (.word .i32 0xFFFFFFFF#64)

#guard evalPrimOp (.select .i64) [.word .i1 1#64, .word .i64 7#64, .word .i64 9#64] {}
  == some (.word .i64 7#64)
#guard evalPrimOp (.select .i64) [.word .i1 0#64, .word .i64 7#64, .word .i64 9#64] {}
  == some (.word .i64 9#64)
-- Behavior pin: a non-word condition operand fails closed.
#guard evalPrimOp (.select .i64) [.imm 0, .word .i64 7#64, .word .i64 9#64] {} == none

#guard evalPrimOp (.band .i64) [.word .i64 12#64, .word .i64 10#64] {} == some (.word .i64 8#64)
#guard evalPrimOp (.band .i64) [.word .i64 0xFFFFFFFFFFFFFFFF#64, .word .i64 1#64] {}
  == some (.word .i64 1#64)
#guard evalPrimOp (.bor .i64) [.word .i64 12#64, .word .i64 10#64] {} == some (.word .i64 14#64)
#guard evalPrimOp (.bor .i64) [.word .i64 0xFFFFFFFFFFFFFFFF#64, .word .i64 0#64] {}
  == some (.word .i64 0xFFFFFFFFFFFFFFFF#64)
#guard evalPrimOp (.ule .i64) [.word .i64 1#64, .word .i64 2#64] {} == some (.word .i1 1#64)
#guard evalPrimOp (.ule .i64) [.word .i64 2#64, .word .i64 2#64] {} == some (.word .i1 1#64)
-- False cases: `2` is not `ule` `1`, and a word is not `slt` itself.
#guard evalPrimOp (.ule .i64) [.word .i64 2#64, .word .i64 1#64] {} == some (.word .i1 0#64)
#guard evalPrimOp (.slt .i64) [.word .i64 2#64, .word .i64 2#64] {} == some (.word .i1 0#64)
#guard evalPrimOp (.slt .i64) [.word .i64 1#64, .word .i64 2#64] {} == some (.word .i1 1#64)
-- Signed-view pin: the maximum 64-bit word reads as `-1` to `slt`/`sle`, so it is below 0.
#guard evalPrimOp (.slt .i64) [.word .i64 0xFFFFFFFFFFFFFFFF#64, .word .i64 0#64] {}
  == some (.word .i1 1#64)
#guard evalPrimOp (.sle .i64) [.word .i64 2#64, .word .i64 2#64] {} == some (.word .i1 1#64)
#guard evalPrimOp (.sle .i64) [.word .i64 0#64, .word .i64 0xFFFFFFFFFFFFFFFF#64] {}
  == some (.word .i1 0#64)

/-! ## D. Lowering + print/parse round-trip smoke test for both vector families -/

-- Guards on a `.conj` of `.wordUlt` and `.hasTag`, then branches via `cases` and returns.
def guardConjLNIR0 : LNIR0.Decl := {
  name := "lnir0_guard_conj_vec"
  params := [{ id := 0, name := "x", ty := .scalar .i64 },
             { id := 1, name := "y", ty := .scalar .i64 },
             { id := 2, name := "o", ty := .obj }]
  retTy := .scalar .i64
  body :=
    .guard (.conj (.wordUlt .i64 0 1) (.hasTag 2 3))
      (.letOp 4 (.scalar .i1) (.ult .i64) [0, 1]
        (.cases 4
          [ .litAlt (.word .i1 1#64) (.ret 0) ]
          (some (.ret 1))))
      (.ret 1)
}

#guard (lowerDeclChecked guardConjLNIR0 .x86_64).isSome
#guard match lowerDeclChecked guardConjLNIR0 .x86_64 with
  | some m => LeanNative.Backend.LLVMAst.parseModule (LeanNative.Backend.LLVMAst.PP.ppModule m) == some m
  | none => false

-- Chains `zext`/`sext`/`trunc`/`sub`/`select` through `letOp` and returns the selected word.
def convSelectLNIR0 : LNIR0.Decl := {
  name := "lnir0_conv_select_vec"
  params := [{ id := 0, name := "a", ty := .scalar .i8 }]
  retTy := .scalar .i64
  body :=
    .letOp 1 (.scalar .i64) (.zext .i8 .i64) [0]
      (.letOp 2 (.scalar .i64) (.sext .i8 .i64) [0]
        (.letOp 3 (.scalar .i8) (.trunc .i64 .i8) [2]
          (.letOp 4 (.scalar .i64) (.zext .i8 .i64) [3]
            (.letOp 5 (.scalar .i64) (.sub .i64) [2, 4]
              (.letOp 6 (.scalar .i1) (.ult .i64) [1, 2]
                (.letOp 7 (.scalar .i64) (.select .i64) [6, 5, 1]
                  (.ret 7)))))))
}

#guard (lowerDeclChecked convSelectLNIR0 .x86_64).isSome
#guard match lowerDeclChecked convSelectLNIR0 .x86_64 with
  | some m => LeanNative.Backend.LLVMAst.parseModule (LeanNative.Backend.LLVMAst.PP.ppModule m) == some m
  | none => false

end LeanNative.Tests.GuardPrimVectors
