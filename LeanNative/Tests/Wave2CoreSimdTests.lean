import LeanNative
import LeanNative.Proofs.SimdLoweringProofs
import LeanNative.Tests.F2SimdKernelTests

/-!
# Wave 2 Core SIMD Regression Suite (`LeanNative.Tests.Wave2CoreSimdTests`)

Executable `#guard`s for the S1 LLVM-vector lowering of
`LeanNative.Backend.SimdLower`:

1. Positive witnesses run through the LLVM evaluator (`v4i32` add wrap,
   `v16i8` masked `shl` by `9`, `v2i64` extract/insert, `v4i32` shuffle
   `[0,4,1,5]`, `v4i32` add-reduction `= 10`).
2. Concrete replays of the implementation mutants whose kernel refutations
   live in `LeanNative.Proofs.SimdLoweringProofs` (cross-lane carry add,
   unmasked shift, wrapped extract index, wrapped shuffle index, dropped
   reduction lane), plus the `≥ 2^32` shuffle-mask refusal.
3. A `vbin` module roundtrips through `PP.ppModule` / `parseModule` and
   evaluates to the same vector before and after.
-/

namespace LeanNative.Tests.Wave2CoreSimd

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.SimdLower
open LeanNative.Semantics.Wave2Specs
open LeanNative.Proofs.SimdLowering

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

/-! ## 2. Implementation mutants

Kernel refutations (`¬ <contract> mutant`) live in
`LeanNative.Proofs.SimdLoweringProofs`; these `#guard`s replay the same
mutants against the lowered implementation on concrete inputs. -/

#guard carryAddMutant .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] = some [0#64, 1#64]
#guard lanewiseCand .add v2i64 [0xFFFFFFFFFFFFFFFF#64, 0#64] [1#64, 0#64] = some [0#64, 0#64]

#guard unmaskedShiftMutant .shl v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64) = none
#guard (shiftCand .shl v16i8 (List.replicate 16 0x41#64) (List.replicate 16 9#64)).isSome

#guard wrapExtractMutant v2i64 [5#64, 6#64] 3 = some 6#64
#guard extractCand v2i64 [5#64, 6#64] 3 = none

#guard wrapShuffleMutant v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 9] =
  some [1#64, 2#64]
#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] [0, 9] = none

#guard dropLaneReduceMutant .add v4i32 [1#64, 2#64, 3#64, 4#64] = some 6#64
#guard reduceCand .add v4i32 [1#64, 2#64, 3#64, 4#64] = reduceRef .add v4i32 [1#64, 2#64, 3#64, 4#64]
#guard dropLaneReduceMutant .add v4i32 [1#64, 2#64, 3#64, 4#64] ≠
  reduceRef .add v4i32 [1#64, 2#64, 3#64, 4#64]

/-- Shuffle mask entries `≥ 2^32` have no `i32` encoding (LLVM would truncate
`i32 4294967297` to `1`), so the lowering refuses them before emission. -/
def wideMask : List Nat := [0, 2 ^ 32 + 1]

#guard shuffleCand v4i32 [1#64, 2#64, 3#64, 4#64] [5#64, 6#64, 7#64, 8#64] wideMask = none
#guard shuffleInstr .i32 4 wideMask = none
#guard shuffleInstr .i32 4 [0, 4, 1, 5] =
  some [.shufflevector outReg 4 4 (.int .i32) (.reg aReg) (.reg bReg) [0, 4, 1, 5]]

/-- Every mask the lowering can emit prints entries `< 2^32` only. -/
def emittedShuffleText (mask : List Nat) : String :=
  match shuffleInstr .i32 4 mask with
  | some ins => String.intercalate "\n" (ins.map PP.ppInstr)
  | none => ""

#guard emittedShuffleText wideMask = ""
#guard ((emittedShuffleText [0, 4, 1, 5]).splitOn "<i32 0, i32 4, i32 1, i32 5>").length = 2
#guard ((emittedShuffleText wideMask).splitOn "4294967297").length = 1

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
