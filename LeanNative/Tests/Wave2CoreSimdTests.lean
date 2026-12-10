import LeanNative
import LeanNative.Proofs.SimdCandidates

/-!
# Wave 2 Core SIMD Regression Suite (`LeanNative.Tests.Wave2CoreSimdTests`)

Executable `#guard`s for the S1 LLVM-vector lowering of
`LeanNative.Backend.SimdLower`:

1. Positive witnesses run through the LLVM evaluator (`v4i32` add wrap,
   `v16i8` masked `shl` by `9`, `v2i64` extract/insert, `v4i32` shuffle
   `[0,4,1,5]`, `v4i32` add-reduction `= 10`).
2. Implementation mutants, each refuted by a concrete input on which it
   disagrees with the frozen scalar reference: cross-lane carry add, unmasked
   shift, out-of-bounds extract (wrapped index), out-of-bounds shuffle index
   (wrapped), dropped reduction lane.
3. A `vbin` module roundtrips through `PP.ppModule` / `parseModule` and
   evaluates to the same vector before and after.
-/

namespace LeanNative.Tests.Wave2CoreSimd

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.SimdLower
open LeanNative.Semantics.Wave2Specs

/-! ## 1. Positive witnesses (real LLVM-vector runs) -/

#guard lanewiseCand .add v4i32 [0xFFFFFFFF#64, 1#64, 2#64, 3#64] [1#64, 1#64, 1#64, 1#64] =
  some [0#64, 2#64, 3#64, 4#64]

#guard shiftCand .shl v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64) =
  some (List.replicate 16 0x82#64)

#guard extractCand v2i64 [5#64, 6#64] 1 = some 6#64
#guard insertCand v2i64 [5#64, 6#64] 0 7#64 = some [7#64, 6#64]
#guard extractCand v2i64 [5#64, 6#64] 2 = none
#guard insertCand v2i64 [5#64, 6#64] 2 7#64 = none

#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 4, 1, 5] =
  some [1#64, 5#64, 2#64, 6#64]
#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 8] = none

#guard reduceCand .add v4i32 [1#64, 2#64, 3#64, 4#64] = some 10#64
#guard reduceCand .add v16i8 (List.replicate 16 0x80#64) = some 0#64
#guard reduceCand .mul v4i32 [1#64, 2#64, 3#64, 4#64] = some 24#64

-- Agreement with the frozen references on the same inputs.
#guard lanewiseCand .sub v8i32 (List.range 8 |>.map (BitVec.ofNat 64)) (List.replicate 8 3#64) =
  simdLanewiseRef .sub v8i32 (List.range 8 |>.map (BitVec.ofNat 64)) (List.replicate 8 3#64)
#guard shiftCand .ashr v4i32 [0x80000000#64, 1#64, 2#64, 3#64] [33#64, 1#64, 1#64, 1#64] =
  simdShiftRef .ashr v4i32 [0x80000000#64, 1#64, 2#64, 3#64] [33#64, 1#64, 1#64, 1#64]
#guard reduceCand .bxor v2i64 [0xF0#64, 0x0F#64] = reduceRef .bxor v2i64 [0xF0#64, 0x0F#64]

/-! ## 2. Implementation mutants (each refuted) -/

/-- Mutant: `<2 x i64>` add as one 128-bit add (carry crosses lanes). -/
def carryAddMutant (xs ys : List (BitVec 64)) : Option (List (BitVec 64)) :=
  match xs, ys with
  | [x0, x1], [y0, y1] =>
    let s : BitVec 128 := (x1 ++ x0) + (y1 ++ y0)
    some [s.extractLsb' 0 64, s.extractLsb' 64 64]
  | _, _ => none

#guard carryAddMutant [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] = some [0#64, 1#64]
#guard lanewiseCand .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] = some [0#64, 0#64]
#guard carryAddMutant [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] ≠
  lanewiseCand .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64]

/-- Mutant: shift without the `bits-1` mask; LLVM makes the over-wide lane
`poison`, so the whole result is rejected. -/
def unmaskedShiftMutant (s : VecShape) (xs ys : List (BitVec 64)) : Option (List (BitVec 64)) := do
  let w ← elemWidth s.elem
  let st ← runSeq (binInitial w xs ys) [.vbin outReg .shl s.lanes w (.reg aReg) (.reg bReg)]
  readVec s.elem st

#guard unmaskedShiftMutant v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64) = none
#guard (shiftCand .shl v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64)).isSome

/-- Mutant: extract wraps an out-of-range index modulo the lane count. -/
def wrapExtractMutant (s : VecShape) (xs : List (BitVec 64)) (i : Nat) : Option (BitVec 64) :=
  extractCand s xs (i % s.lanes)

#guard wrapExtractMutant v2i64 [5#64, 6#64] 3 = some 6#64
#guard extractCand v2i64 [5#64, 6#64] 3 = none

/-- Mutant: shuffle wraps mask entries modulo `2 * lanes`. -/
def wrapShuffleMutant (s : VecShape) (xs ys : List (BitVec 64)) (mask : List Nat) :
    Option (List (BitVec 64)) :=
  shuffleCand s xs ys (mask.map (· % (2 * s.lanes)))

#guard wrapShuffleMutant v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 9] =
  some [1#64, 2#64]
#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 9] = none

/-- Mutant: reduction that folds only `lanes - 1` lanes (drops the last). -/
def dropLaneReduceMutant (op : ReduceOp) (s : VecShape) (xs : List (BitVec 64)) :
    Option (BitVec 64) := do
  let w ← elemWidth s.elem
  let st ← runSeq (unaryInitial w xs) (reduceInstrs (reduceOpToVBinOp op) w (s.lanes - 1))
  readScalarAt s.elem (accReg (s.lanes - 2)) st

#guard dropLaneReduceMutant .add v4i32 [1#64, 2#64, 3#64, 4#64] = some 6#64
#guard reduceCand .add v4i32 [1#64, 2#64, 3#64, 4#64] = reduceRef .add v4i32 [1#64, 2#64, 3#64, 4#64]
#guard dropLaneReduceMutant .add v4i32 [1#64, 2#64, 3#64, 4#64] ≠
  reduceRef .add v4i32 [1#64, 2#64, 3#64, 4#64]

/-! ## 3. `vbin` module roundtrip (PP → Parse → evaluator) -/

def v4i32Ty : LLVMType := .vec 4 (.int .i32)

/-- `define <4 x i32> @vadd(<4 x i32> %a, <4 x i32> %b)` with a real `vbin add`,
`vbin and` and `vbin shl` chain. -/
def vbinModule : LLVMModule :=
  { fns :=
    [ { name := "vadd"
        retTy := v4i32Ty
        params := [{ name := "a", ty := v4i32Ty }, { name := "b", ty := v4i32Ty }]
        blocks :=
          [ { label := "entry"
              body :=
                [ .vbin "s" .add 4 .i32 (.reg "a") (.reg "b")
                , .vbin "m" .and_ 4 .i32 (.reg "s") (.reg "b")
                , .vbin "r" .shl 4 .i32 (.reg "m") (.reg "b") ]
              term := .ret (some (v4i32Ty, .reg "r")) } ] } ] }

def vecArg (xs : List Nat) : LLVMVal :=
  LLVMVal.agg (xs.map fun x => .bits .i32 (BitVec.ofNat 32 x))

def runVadd (m : LLVMModule) : Option ExecOutcome :=
  m.fns.head?.map fun fn => execFn m fn [vecArg [1, 2, 3, 4], vecArg [1, 1, 1, 1]] 8

#guard parseModule (PP.ppModule vbinModule) = some vbinModule
#guard ((PP.ppModule vbinModule).splitOn "add <4 x i32>").length = 2
#guard runVadd vbinModule = some (.returned (some (vecArg [0, 2, 0, 2])))
#guard ((parseModule (PP.ppModule vbinModule)).bind runVadd) = runVadd vbinModule

end LeanNative.Tests.Wave2CoreSimd
