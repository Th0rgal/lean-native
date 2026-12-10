import LeanNative.Transform.CongruenceDag
import LeanNative.Proofs.Passes.CongruenceDagProofs

/-!
# Wave 3 Contextual Guard Discharge Regression Suite (`LeanNative.Tests.Wave3CtxFactTests`)

Compile-time checks of the `shiftLt` / `bitsLt` guard facts and their structural discharge:
1. Positive: guarded shift rewrites (`shift_mask_elim`, `freeze_shift`) and `band_lowmask` are
   accepted with every guard discharged from the DAG, and agree on concrete words.
2. Negative: the same rewrites are rejected when the fact is absent, false, or not dischargeable.
3. Mutants: for each new guard, the rewrite without it is semantically wrong on a concrete input,
   so dropping the guard would let an unsound rewrite through.
-/

namespace LeanNative.Tests.Wave3CtxFactTests

open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator
open LeanNative.Transform.CongruenceDag
open LeanNative.Proofs.Passes.CongruenceDagProofs

def env2 (x y : VeIRWord) : Nat → VeIRWord := fun i => if i = 0 then x else y

def w64 (n : Nat) : VeIRWord := .bits .i64 (BitVec.ofNat 64 n)

/-- At `i64`, `x` = 0, `y` = 1:
2: `63`, 3: `y & 63`, 4: `x << (y & 63)`, 5: `x << y`, 6: `x >>> (y & 63)`, 7: `x >>> y`,
8: `y & 31`, 9: `x << (y & 31)`, 10: `5`, 11: `x << 5`, 12: `freeze (x << 5)`, 13: `64`,
14: `x << 64`, 15: `freeze (x << 64)`, 16: `x << y`, 17: `freeze (x << y)`, 18: `x >>> 5`,
19: `freeze (x >>> 5)`, 20: `255`, 21: `(y & 63) & 255`, 22: `y & 255`, 23: `254`,
24: `(y & 63) & 254`, 25: `(y & 63) & 63`, 26: `x << ((y & 63) & 63)`, 27: `x << (y & 31)`,
28: `x | (y & 63)`, 29: `x | y`, 30: `x + 5`, 31: `freeze (x + 5)`, 32: `127`, 33: `y & 127`,
34: `x << (y & 127)`, 35: `y << y`, 36: `x << x`, 37: `256`, 38: `y | 5`. -/
def dag : Dag where
  width := .i64
  nodes := #[⟨.var 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.const 63, 0, 0⟩, ⟨.band, 1, 2⟩, ⟨.shl, 0, 3⟩,
    ⟨.shl, 0, 1⟩, ⟨.lshr, 0, 3⟩, ⟨.lshr, 0, 1⟩, ⟨.const 31, 0, 0⟩, ⟨.band, 1, 8⟩, ⟨.const 5, 0, 0⟩,
    ⟨.shl, 0, 10⟩, ⟨.freeze, 11, 0⟩, ⟨.const 64, 0, 0⟩, ⟨.shl, 0, 13⟩, ⟨.freeze, 14, 0⟩,
    ⟨.shl, 0, 1⟩, ⟨.freeze, 16, 0⟩, ⟨.lshr, 0, 10⟩, ⟨.freeze, 18, 0⟩, ⟨.const 255, 0, 0⟩,
    ⟨.band, 3, 20⟩, ⟨.band, 1, 20⟩, ⟨.const 254, 0, 0⟩, ⟨.band, 3, 23⟩, ⟨.band, 3, 2⟩,
    ⟨.shl, 0, 25⟩, ⟨.shl, 0, 9⟩, ⟨.bor, 0, 3⟩, ⟨.bor, 0, 1⟩, ⟨.add, 0, 10⟩, ⟨.freeze, 30, 0⟩,
    ⟨.const 127, 0, 0⟩, ⟨.band, 1, 32⟩, ⟨.shl, 0, 33⟩, ⟨.shl, 1, 1⟩, ⟨.shl, 0, 0⟩,
    ⟨.const 256, 0, 0⟩, ⟨.bor, 1, 10⟩]

def step (ctx : List CtxFact) (s : DagStep) : Option Fact := checkDagStep dag ctx #[] s

def ev (x y : VeIRWord) (n : Nat) : VeIRWord := evalDag (env2 x y) dag n

/-! ## Structural discharge -/

#guard dischargeCtx dag (.nonPoison 2) && dischargeCtx dag (.nonPoison 13)
#guard !dischargeCtx dag (.nonPoison 0) && !dischargeCtx dag (.nonPoison 3)
#guard dischargeCtx dag (.shiftLt 3) && dischargeCtx dag (.shiftLt 9) && dischargeCtx dag (.shiftLt 10)
-- False facts are never discharged: `64 ≮ 64`, `63 ≮ 63`, and a variable has no bound.
#guard !dischargeCtx dag (.shiftLt 13) && !dischargeCtx dag (.shiftLt 1)
#guard dischargeCtx dag (.bitsLt 3 64) && !dischargeCtx dag (.bitsLt 3 63)
#guard dischargeCtx dag (.bitsLt 22 256) && !dischargeCtx dag (.bitsLt 22 255)
#guard !dischargeCtx dag (.bitsLt 1 256)
-- Width matters: at `i8`, `7` is a valid shift amount and `8` is not.
#guard dischargeCtx ⟨.i8, #[⟨.const 7, 0, 0⟩]⟩ (.shiftLt 0)
#guard !dischargeCtx ⟨.i8, #[⟨.const 8, 0, 0⟩]⟩ (.shiftLt 0)
-- Out-of-range / non-topological nodes discharge nothing.
#guard !dischargeCtx dag (.nonPoison 99) && !dischargeCtx dag (.shiftLt 99)
#guard !dischargeCtx ⟨.i64, #[⟨.band, 1, 1⟩, ⟨.const 3, 0, 0⟩]⟩ (.bitsLt 0 8)

/-! ## Positive witnesses -/

-- `x << ((y & 63) & 63) ⟶ x << (y & 63)`: `shiftLt (y & 63)` is discharged from the mask.
#guard step [] (.shift_mask_elim 26 4) == some ⟨.eqExact, 26, 4⟩
#guard (dagRewriteGate dag [] .eqExact 4).withFallback 26 [.shift_mask_elim 26 4] 4 == 4
-- Assumed (not discharged) `shiftLt y` still works, as before for `nonPoison`.
#guard step [.shiftLt 1] (.shift_mask_elim 4 5) == some ⟨.eqExact, 4, 5⟩
#guard step [.shiftLt 1] (.shift_mask_elim 6 7) == some ⟨.eqExact, 6, 7⟩
#guard step [.nonPoison 0] (.freeze_shift 12) == some ⟨.eqExact, 12, 11⟩
#guard step [.nonPoison 0] (.freeze_shift 19) == some ⟨.eqExact, 19, 18⟩
#guard step [] (.band_lowmask 21 8) == some ⟨.eqExact, 21, 3⟩
#guard ev (w64 3) (w64 200) 26 == ev (w64 3) (w64 200) 4
#guard ev (w64 3) (w64 200) 21 == ev (w64 3) (w64 200) 3
#guard ev (w64 3) .poison 12 == ev (w64 3) .poison 11

example (env : Nat → VeIRWord) : evalDag env dag 26 = evalDag env dag 4 :=
  checkDagTrace_sound (steps := [.shift_mask_elim 26 4]) (p := .eqExact) (ctx := []) (by simp)
    (by decide)

example (env : Nat → VeIRWord) : evalDag env dag 21 = evalDag env dag 3 :=
  checkDagTrace_sound (steps := [.band_lowmask 21 8]) (p := .eqExact) (ctx := []) (by simp)
    (by decide)

/-! ## Negative witnesses and load-bearing mutants -/

-- `shift_mask_elim` / `shiftLt`: without the fact it is rejected, and wrong at `y = 64`
-- (`x << (64 & 63) = x`, but `x << 64` is poison).
#guard step [] (.shift_mask_elim 4 5) == none
#guard step [] (.shift_mask_elim 6 7) == none
#guard ev (w64 1) (w64 64) 4 != ev (w64 1) (w64 64) 5
#guard ev (w64 1) (w64 64) 6 != ev (w64 1) (w64 64) 7
-- The assumed fact is false at `y = 64`, so `dagRewriteGate_sound` does not apply there.
example : ¬ CtxFact.Holds (env2 (w64 1) (w64 64)) dag (.shiftLt 1) := by
  intro h; exact absurd (h .i64 64#64 (by decide)) (by decide)

-- `shift_mask_elim` / mask = width - 1: `y & 31` is a discharged shift amount but not the
-- identity on valid amounts; rejected, and wrong at `y = 32`.
#guard step [.shiftLt 1] (.shift_mask_elim 27 5) == none
#guard ev (w64 1) (w64 32) 27 != ev (w64 1) (w64 32) 5
-- `shift_mask_elim` / operator match: `shl` vs `lshr` rejected; `band` is not a shift.
#guard step [.shiftLt 1] (.shift_mask_elim 4 7) == none
#guard step [.shiftLt 1] (.shift_mask_elim 21 22) == none

-- `freeze_shift` / `shiftLt`: `freeze (x << 64)` is rejected (`nonPoison 64` is discharged,
-- `shiftLt 64` is false); it is `0`, while `x << 64` is poison.
#guard step [.nonPoison 0] (.freeze_shift 15) == none
#guard step [.nonPoison 0, .nonPoison 13] (.freeze_shift 15) == none
#guard ev (w64 1) (w64 0) 15 != ev (w64 1) (w64 0) 14
-- `freeze_shift` with a variable amount needs both `nonPoison y` and `shiftLt y`.
#guard step [.nonPoison 0, .nonPoison 1] (.freeze_shift 17) == none
#guard step [.nonPoison 0, .shiftLt 1] (.freeze_shift 17) == none
#guard step [.nonPoison 0, .nonPoison 1, .shiftLt 1] (.freeze_shift 17) == some ⟨.eqExact, 17, 16⟩
#guard ev (w64 1) (w64 64) 17 != ev (w64 1) (w64 64) 16
#guard ev (w64 1) .poison 17 != ev (w64 1) .poison 16
-- `freeze_shift` / `nonPoison x`: rejected without it; wrong at `x = poison`.
#guard step [] (.freeze_shift 12) == none
#guard ev .poison (w64 0) 12 != ev .poison (w64 0) 11
-- `freeze_shift` / operator: a `freeze` of a non-shift is rejected.
#guard step [.nonPoison 0, .nonPoison 1] (.freeze_shift 0) == none

-- `band_lowmask` / `bitsLt`: `y & 255 ⟶ y` is rejected for a variable `y`; wrong at `y = 256`.
#guard step [] (.band_lowmask 22 8) == none
#guard ev (w64 0) (w64 256) 22 != ev (w64 0) (w64 256) 1
-- `band_lowmask` / low-mask shape: `254 + 1` is not a power of two (and `j` must match).
#guard step [] (.band_lowmask 24 8) == none
#guard step [.bitsLt 3 256] (.band_lowmask 24 8) == none
#guard ev (w64 0) (w64 1) 24 != ev (w64 0) (w64 1) 3
#guard step [] (.band_lowmask 21 9) == none
#guard step [] (.band_lowmask 21 6) == none

/-! ## Adversarial exponent (B1): `j` is bounded before `2 ^ j` is computed -/

/-- i64: 0: `x`, 1: `255`, 2: `x & 255`. -/
def lowDag : Dag := ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 255, 0, 0⟩, ⟨.band, 0, 1⟩]⟩

-- Literal exponents: neither the guard nor the checker evaluates `2 ^ j` for these `j`.
#guard checkDagStep lowDag [] #[] (.band_lowmask 2 4294967296) == none
#guard checkDagStep lowDag [] #[] (.band_lowmask 2 18446744073709551616) == none
#guard checkDagStep lowDag [.bitsLt 0 256] #[] (.band_lowmask 2 4294967296) == none
#guard checkDagStep lowDag [.bitsLt 0 256] #[] (.band_lowmask 2 8) == some ⟨.eqExact, 2, 0⟩
-- The bound is inclusive at `64`: the all-ones mask at `i64` is `2^64 - 1`.
def fullDag : Dag := ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 0xFFFFFFFFFFFFFFFF, 0, 0⟩, ⟨.band, 0, 1⟩]⟩
#guard checkDagStep fullDag [.bitsLt 0 18446744073709551616] #[] (.band_lowmask 2 64) ==
  some ⟨.eqExact, 2, 0⟩
#guard checkDagStep fullDag [.bitsLt 0 36893488147419103232] #[] (.band_lowmask 2 65) == none

/-! ## Rejections for the right reason -/

-- `shift_mask_elim` / operator: `x | (y & 63)` vs `x | y` has the band-masked shape, matching
-- `x`, `y`, mask `63` and an assumed `shiftLt y`; only the non-shift operator rejects it.
#guard step [.shiftLt 1] (.shift_mask_elim 28 29) == none
#guard step [.shiftLt 1] (.shift_mask_elim 4 5) == some ⟨.eqExact, 4, 5⟩
#guard ev (w64 1) (w64 64) 28 != ev (w64 1) (w64 64) 29
-- `freeze_shift` / operator: `freeze (x + 5)` has every guard (`nonPoison x`, discharged
-- `nonPoison 5`, `shiftLt 5`); only the non-shift operator rejects it.
#guard step [.nonPoison 0] (.freeze_shift 31) == none
#guard step [.nonPoison 0] (.freeze_shift 12) == some ⟨.eqExact, 12, 11⟩

/-! ## Mutant-killing guards -/

-- Mask `127 > width - 1` at `i64` is rejected even with `shiftLt y`.
#guard step [.shiftLt 1] (.shift_mask_elim 34 5) == none
-- `shift_mask_elim` / `x' = x`: `x << (y & 63)` vs `y << y`; wrong at `x = 1`, `y = 2`.
#guard step [.shiftLt 1] (.shift_mask_elim 4 35) == none
#guard ev (w64 1) (w64 2) 4 != ev (w64 1) (w64 2) 35
-- `shift_mask_elim` / `y' = y`: `x << (y & 63)` vs `x << x`; wrong at `x = 1`, `y = 2`.
#guard step [.shiftLt 1] (.shift_mask_elim 4 36) == none
#guard ev (w64 1) (w64 2) 4 != ev (w64 1) (w64 2) 36
-- `bitsLt` boundary: `bitsLt y 256` accepts `y & 255 ⟶ y`, `bitsLt y 257` does not
-- (`y = 256` satisfies it and breaks the rewrite).
#guard step [.bitsLt 1 256] (.band_lowmask 22 8) == some ⟨.eqExact, 22, 1⟩
#guard step [.bitsLt 1 257] (.band_lowmask 22 8) == none
#guard ev (w64 0) (w64 256) 22 != ev (w64 0) (w64 256) 1
#guard !dischargeCtx dag (.bitsLt 37 256) && dischargeCtx dag (.bitsLt 37 257)
-- Clamp: at `i8`, `0x1FF` is `0xFF` and `0x107` is `7`.
#guard dischargeCtx ⟨.i8, #[⟨.const 0x1FF, 0, 0⟩]⟩ (.bitsLt 0 256)
#guard !dischargeCtx ⟨.i8, #[⟨.const 0x1FF, 0, 0⟩]⟩ (.bitsLt 0 255)
#guard dischargeCtx ⟨.i8, #[⟨.const 0x107, 0, 0⟩]⟩ (.shiftLt 0)
#guard checkDagStep ⟨.i8, #[⟨.var 0, 0, 0⟩, ⟨.const 0x1FF, 0, 0⟩, ⟨.band, 0, 1⟩]⟩ [] #[]
  (.band_lowmask 2 9) == none
#guard checkDagStep ⟨.i8, #[⟨.var 0, 0, 0⟩, ⟨.const 0x1FF, 0, 0⟩, ⟨.band, 0, 1⟩]⟩
  [.bitsLt 0 256] #[] (.band_lowmask 2 8) == some ⟨.eqExact, 2, 0⟩
-- Only `band` with a constant gives `bitsUpper`: `y | 5` and `x + 5` have no bound.
#guard bitsUpper dag 38 == none && bitsUpper dag 30 == none
#guard !dischargeCtx dag (.bitsLt 38 256) && !dischargeCtx dag (.shiftLt 30)
#guard ev (w64 0) (w64 1000) 38 == w64 1005

end LeanNative.Tests.Wave3CtxFactTests
