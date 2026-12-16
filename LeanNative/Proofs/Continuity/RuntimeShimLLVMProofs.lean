import LeanNative.Backend.LLVMAst
import LeanNative.Proofs.LLVMAst.SemanticsProofs
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs
import LeanNative.Proofs.Continuity.EmitContinuity

/-!
# Pure-kernel proofs for the compiled `<lean/lean.h>` runtime shims (`RuntimeShimLLVMProofs`)

`coreRuntimeShimsLL` is the Clang `-O2 -DNDEBUG` x86-64 LLVM IR of the pure core runtime shims of
`runtime/lean_native_rt.c` (box/unbox `UInt32` and scalars, unmasked object test, exclusivity
test, and constructor field get/set), normalized to the `LLVMAst` printer/parser grammar
(`dso_local`, `noundef`, `nocapture`, `tbaa`, `or disjoint`, `local_unnamed_addr` and attribute
groups dropped). `unmaskedExclusiveMutantFn` / `unmaskedExclusiveMutantMod` drop the tag-bit test,
providing the negative control: on an odd tagged scalar the unmasked test reads memory instead of
returning `0#8`.

The proofs evaluate `parseModule` and `execFn`/`execBlock` directly in the Lean kernel.
-/

set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace LeanNative.Proofs.Continuity

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-- Module text for the unmasked exclusivity mutant. -/
def unmaskedExclusiveMutantLL : String :=
"target datalayout = \"\"\ntarget triple = \"x86_64-pc-linux-gnu\"
define zeroext i8 @lean_native_rt_is_exclusive_obj(ptr %0) {
entry:
  %2 = load i32, ptr %0, align 4
  %3 = icmp eq i32 %2, 1
  %4 = zext i1 %3 to i8
  ret i8 %4
}
"

/-- Module holding only the unmasked exclusivity mutant. -/
def unmaskedExclusiveMutantMod : LLVMModule :=
  { dataLayout := "", triple := "x86_64-pc-linux-gnu", globals := [], externs := [],
    fns := [
      { name := "lean_native_rt_is_exclusive_obj", retTy := .int .i8,
        params := [{ name := "0", ty := .ptr 0, attrs := [] }], cc := .ccc,
        retExtAttr := some .zeroext,
        blocks := [
          { label := "entry", phis := [],
            body := [.load "2" false (.int .i32) (.reg "0") 4 0,
              .icmp "3" .eq (.int .i32) (.reg "2") (.constInt .i32 1#32),
              .zext "4" .i1 (.reg "3") .i8],
            term := .ret (some (.int .i8, .reg "4")) }
        ] }
    ] }

/-- Negative control: `is_exclusive_obj` with the tag-bit test removed. -/
def unmaskedExclusiveMutantFn : LLVMFn := unmaskedExclusiveMutantMod.fns.head!

/-- Normalized Clang `-O2 -DNDEBUG` LLVM IR for the core `<lean/lean.h>` runtime shims,
printed in the `LLVMAst` grammar. -/
def coreRuntimeShimsMod : LLVMModule :=
  { dataLayout := "", triple := "x86_64-pc-linux-gnu", globals := [], externs := [],
    fns := [
      { name := "lean_native_rt_box", retTy := .ptr 0,
        params := [{ name := "0", ty := .int .i64, attrs := [] }], cc := .ccc, retExtAttr := none,
        blocks := [
          { label := "entry", phis := [],
            body := [.shl "2" .none .i64 (.reg "0") (.constInt .i64 1#64),
              .or_ "3" .i64 (.reg "2") (.constInt .i64 1#64),
              .inttoptr "4" .i64 (.reg "3") 0],
            term := .ret (some (.ptr 0, .reg "4")) }
        ] },
      { name := "lean_native_rt_unbox", retTy := .int .i64,
        params := [{ name := "0", ty := .ptr 0, attrs := [] }], cc := .ccc, retExtAttr := none,
        blocks := [
          { label := "entry", phis := [],
            body := [.ptrtoint "2" 0 (.reg "0") .i64,
              .lshr "3" false .i64 (.reg "2") (.constInt .i64 1#64)],
            term := .ret (some (.int .i64, .reg "3")) }
        ] },
      { name := "lean_native_rt_is_scalar", retTy := .int .i8,
        params := [{ name := "0", ty := .ptr 0, attrs := [] }], cc := .ccc, retExtAttr := some .zeroext,
        blocks := [
          { label := "entry", phis := [],
            body := [.ptrtoint "2" 0 (.reg "0") .i64,
              .trunc "3" .i64 (.reg "2") .i8,
              .and_ "4" .i8 (.reg "3") (.constInt .i8 1#8)],
            term := .ret (some (.int .i8, .reg "4")) }
        ] },
      { name := "lean_native_rt_box_uint32", retTy := .ptr 0,
        params := [{ name := "0", ty := .int .i32, attrs := [] }], cc := .ccc, retExtAttr := none,
        blocks := [
          { label := "entry", phis := [],
            body := [.zext "2" .i32 (.reg "0") .i64,
              .shl "3" .nswNuw .i64 (.reg "2") (.constInt .i64 1#64),
              .or_ "4" .i64 (.reg "3") (.constInt .i64 1#64),
              .inttoptr "5" .i64 (.reg "4") 0],
            term := .ret (some (.ptr 0, .reg "5")) }
        ] },
      { name := "lean_native_rt_unbox_uint32", retTy := .int .i32,
        params := [{ name := "0", ty := .ptr 0, attrs := [] }], cc := .ccc, retExtAttr := none,
        blocks := [
          { label := "entry", phis := [],
            body := [.ptrtoint "2" 0 (.reg "0") .i64,
              .lshr "3" false .i64 (.reg "2") (.constInt .i64 1#64),
              .trunc "4" .i64 (.reg "3") .i32],
            term := .ret (some (.int .i32, .reg "4")) }
        ] },
      { name := "lean_native_rt_is_exclusive_obj", retTy := .int .i8,
        params := [{ name := "0", ty := .ptr 0, attrs := [] }], cc := .ccc, retExtAttr := some .zeroext,
        blocks := [
          { label := "entry", phis := [],
            body := [.ptrtoint "2" 0 (.reg "0") .i64,
              .and_ "3" .i64 (.reg "2") (.constInt .i64 1#64),
              .icmp "4" .eq (.int .i64) (.reg "3") (.constInt .i64 0#64)],
            term := .condBr (.reg "4") "5" "9" },
          { label := "5", phis := [],
            body := [.load "6" false (.int .i32) (.reg "0") 4 0,
              .icmp "7" .eq (.int .i32) (.reg "6") (.constInt .i32 1#32),
              .zext "8" .i1 (.reg "7") .i8],
            term := .br "9" },
          { label := "9",
            phis := [
              { dst := "10", ty := .int .i8,
                incomings := [(.constInt .i8 0#8, "entry"), (.reg "8", "5")] }
            ],
            body := [],
            term := .ret (some (.int .i8, .reg "10")) }
        ] },
      { name := "lean_native_rt_ctor_get_uint64", retTy := .int .i64,
        params := [{ name := "0", ty := .ptr 0, attrs := [.readonly] },
          { name := "1", ty := .int .i32, attrs := [] }], cc := .ccc, retExtAttr := none,
        blocks := [
          { label := "entry", phis := [],
            body := [.getelementptr "2" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
                [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
              .zext "3" .i32 (.reg "1") .i64,
              .getelementptr "4" true (.int .i8) (.reg "2") [(.i64, .reg "3")] 0,
              .load "5" false (.int .i64) (.reg "4") 8 0],
            term := .ret (some (.int .i64, .reg "5")) }
        ] },
      { name := "lean_native_rt_ctor_set_uint64", retTy := .void,
        params := [{ name := "0", ty := .ptr 0, attrs := [.writeonly] },
          { name := "1", ty := .int .i32, attrs := [] },
          { name := "2", ty := .int .i64, attrs := [] }], cc := .ccc, retExtAttr := none,
        blocks := [
          { label := "entry", phis := [],
            body := [.getelementptr "3" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
                [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
              .zext "4" .i32 (.reg "1") .i64,
              .getelementptr "5" true (.int .i8) (.reg "3") [(.i64, .reg "4")] 0,
              .store false (.int .i64) (.reg "2") (.reg "5") 8 0],
            term := .ret none }
        ] }
    ] }

def coreRuntimeShimsLL : String := PP.ppModule coreRuntimeShimsMod

private theorem shims_mod_parse : parseModule coreRuntimeShimsLL = some coreRuntimeShimsMod := by
  unfold coreRuntimeShimsLL
  exact ppModule_roundtrip coreRuntimeShimsMod
    (wellFormed_of_check (by decide +kernel))

theorem coreRuntimeShimsLL_parses :
    ∃ m : LLVMModule, parseModule coreRuntimeShimsLL = some m := by
  exact ⟨_, shims_mod_parse⟩


section Helpers
open LeanNative.Backend.TargetIR (IntWidth ByteMem)

abbrev RunCall := ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal →
  ExecOutcome ⊕ ExecState

private theorem toNat_shiftLeft_bv (a : BitVec 64) :
    (a <<< 1).toNat = a.toNat <<< 1 % 2 ^ 64 :=
  BitVec.toNat_shiftLeft (x := a) (n := 1)

private theorem toNat_zext32 (w : BitVec 32) : (w.zeroExtend 64).toNat = w.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [this, Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 32 * 2 ^ 32)]

private theorem or_one_and_one (a : BitVec 64) : (a ||| 1#64) &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_or]
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl]
  rw [Nat.and_or_distrib_right, Nat.and_one_is_mod, Nat.and_one_is_mod]
  have ha2 : a.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : a.toNat % 2 = 0 ∨ a.toNat % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

private theorem or_one_nat (a : Nat) : a ||| 1 = if a % 2 = 1 then a else a + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    split <;> simp_all <;> omega
  | succ j =>
    have hdiv : ((if a % 2 = 1 then a else a + 1) / 2) = a / 2 := by
      split <;> (rename_i h; omega)
    have ht : (if a % 2 = 1 then a else a + 1).testBit j.succ = a.testBit j.succ := by
      rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
    rw [ht]
    have h1 : (1 : Nat).testBit j.succ = false := by
      rw [Nat.testBit_succ]; simp
    rw [h1, Bool.or_false]

private theorem zeroExtend_shift_or_odd_32 (w : BitVec 32) :
    ((w.zeroExtend 64 <<< 1) ||| 1#64) >>> (1#64 : BitVec 64) = w.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change ((w.zeroExtend 64 <<< 1) ||| 1#64).toNat >>> 1 = (w.zeroExtend 64).toNat
  rw [BitVec.toNat_or]
  have hsh : ((w.zeroExtend 64 <<< 1) : BitVec 64).toNat = w.toNat <<< 1 % 2 ^ 64 := by
    have h := toNat_shiftLeft_bv (w.zeroExtend 64)
    rw [toNat_zext32] at h
    exact h
  rw [hsh, toNat_zext32]
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl]
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have hm : (w.toNat <<< 1) % 2 ^ 64 = w.toNat * 2 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : w.toNat * 2 ^ 1 < 2 ^ 64)]
  rw [hm]
  have hor : w.toNat * 2 ||| 1 = w.toNat * 2 + 1 := by
    rw [or_one_nat]
    simp
  rw [hor]
  omega

private theorem trunc_and_low_bit (p : BitVec 64) :
    (p.truncate 8) &&& 1#8 = (if (p &&& 1#64) == 1#64 then 1#8 else 0#8) := by
  have hpb : ((p &&& 1#64) == 1#64) = (p.toNat % 2 == 1) := by
    have h1 : (p &&& 1#64).toNat = p.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have h2 : (1#64 : BitVec 64).toNat = 1 := rfl
    show ((p &&& 1#64).toNat == (1#64 : BitVec 64).toNat) = (p.toNat % 2 == 1)
    rw [h1, h2]
  rw [hpb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  change p.toNat % 2 ^ 8 &&& (1#8 : BitVec 8).toNat =
    (if (p.toNat % 2 == 1) = true then (1#8 : BitVec 8) else 0#8).toNat
  rw [show (1#8 : BitVec 8).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hbit : p.toNat % 2 ^ 8 % 2 = p.toNat % 2 := by
    rw [show (2:Nat)^8 = 2 * 2 ^ 7 by decide]
    rw [Nat.mod_mul_right_mod]
  rw [hbit]
  have hlt : p.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : p.toNat % 2 = 1
  · have hb : (p.toNat % 2 == 1) = true := by exact beq_iff_eq.mpr h
    rw [hb]; simp [h]
  · have hb : (p.toNat % 2 == 1) = false := by exact beq_false_of_ne (by omega)
    rw [hb]; simp; omega

private theorem shl_zext32_one_roundtrip (w : BitVec 32) :
    ((w.zeroExtend 64 <<< 1#64) >>> 1#64) = w.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [show (((w.zeroExtend 64) <<< (1#64 : BitVec 64)) >>> (1#64 : BitVec 64)).toNat
      = ((w.zeroExtend 64) <<< (1#64 : BitVec 64)).toNat >>> 1 from by
      rw [show (((w.zeroExtend 64) <<< (1#64 : BitVec 64)) >>> (1#64 : BitVec 64))
          = (((w.zeroExtend 64) <<< (1#64 : BitVec 64)) >>> (1 : Nat)) from rfl]
      exact BitVec.toNat_ushiftRight ((w.zeroExtend 64) <<< (1#64 : BitVec 64)) 1]
  rw [show (((w.zeroExtend 64) <<< (1#64 : BitVec 64))).toNat
      = (w.zeroExtend 64).toNat <<< 1 % 2 ^ 64 from
      (show (((w.zeroExtend 64) <<< (1 : Nat))).toNat = (w.zeroExtend 64).toNat <<< 1 % 2 ^ 64 from
        BitVec.toNat_shiftLeft)]
  have hw : w.toNat < 2 ^ 32 := w.isLt
  rw [show (w.zeroExtend 64).toNat = w.toNat from by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [this, Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 32 * 2 ^ 32)]]
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : w.toNat * 2 ^ 1 < 2 ^ 64)]
  omega

private theorem bvSigned_i64_zext32 (w : BitVec 32) :
    bvSigned .i64 (w.zeroExtend 64) = Int.ofNat w.toNat := by
  have hzn : (w.zeroExtend 64).toNat = w.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have hw : w.toNat < 2 ^ 32 := w.isLt
    have : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [this, Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 32 * 2 ^ 32)]
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have hNat : w.toNat < 2 ^ 63 := by
    have h1 : (2 : Nat) ^ 63 = 2 ^ 32 * 2 ^ 31 := by decide
    omega
  have hI : (Int.ofNat w.toNat : Int) < (2 : Int) ^ 63 := by
    have h1 : (Int.ofNat w.toNat : Int) = (w.toNat : Int) := rfl
    rw [h1, show ((2 : Int) ^ 63) = ((2 ^ 63 : Nat) : Int) from by decide]
    exact_mod_cast hNat
  show (let u : Int := Int.ofNat (w.zeroExtend 64).toNat
        let half : Int := (2 : Int) ^ (IntWidth.i64.bits - 1)
        if u < half then u else u - (2 : Int) ^ IntWidth.i64.bits) = Int.ofNat w.toNat
  dsimp only
  rw [hzn]
  have hr : IntWidth.i64.bits = 64 := rfl
  rw [hr, show (64 - 1) = 63 from rfl]
  rw [if_pos hI]

private theorem shlOverflowNSW_zext32_one (w : BitVec 32) :
    shlOverflowNSW .i64 (w.zeroExtend 64) 1#64 = false := by
  have hb := bvSigned_i64_zext32 w
  have hw : w.toNat < 2 ^ 32 := w.isLt
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  show decide (bvSigned .i64 (w.zeroExtend 64) * (2 : Int) ^ (1#64).toNat < -(2 : Int) ^ (IntWidth.i64.bits - 1) ∨
      (2 : Int) ^ (IntWidth.i64.bits - 1) - 1 < bvSigned .i64 (w.zeroExtend 64) * (2 : Int) ^ (1#64).toNat) = false
  have hpow : (2 : Int) ^ (1#64).toNat = 2 := by rw [h1]; decide
  rw [hpow, hb]
  have hr : IntWidth.i64.bits = 64 := rfl
  rw [hr, show (64 - 1) = 63 from rfl]
  rw [show ((2 : Int) ^ 63) = 9223372036854775808 from by decide]
  have hp : (0 : Int) ≤ (w.toNat : Int) := Int.natCast_nonneg _
  have hprod : Int.ofNat w.toNat * 2 = ((w.toNat * 2 : Nat) : Int) := by
    have h2 : (Int.ofNat w.toNat : Int) = (w.toNat : Int) := rfl
    rw [h2]
    exact Eq.symm (Int.natCast_mul w.toNat 2)
  have hbnd : w.toNat * 2 < 2 ^ 63 := by
    have h1 : (2 : Nat) ^ 63 = 2 ^ 32 * 2 ^ 31 := by decide
    omega
  have hlt : ((w.toNat * 2 : Nat) : Int) < 9223372036854775808 := by
    have h3 : ((2 ^ 63 : Nat) : Int) = 9223372036854775808 := by decide
    rw [← h3]
    exact_mod_cast hbnd
  rw [show decide (Int.ofNat w.toNat * 2 < -(9223372036854775808 : Int) ∨
      9223372036854775808 - 1 < Int.ofNat w.toNat * 2) = false from by
    rw [show (Int.ofNat w.toNat * 2) = ((w.toNat * 2 : Nat) : Int) from hprod]
    have hlo : ¬ (((w.toNat * 2 : Nat) : Int) < -(9223372036854775808 : Int)) := by omega
    have hhi : ¬ (9223372036854775808 - 1 < ((w.toNat * 2 : Nat) : Int)) := by omega
    rw [decide_eq_false (by omega : ¬ _)]
  ]

private theorem shlOverflowNUW_zext32_one (w : BitVec 32) :
    shlOverflowNUW .i64 (w.zeroExtend 64) 1#64 = false := by
  unfold shlOverflowNUW
  have hrt := shl_zext32_one_roundtrip w
  change (let shifted := w.zeroExtend 64 <<< (1#64 : BitVec 64); shifted >>> (1#64 : BitVec 64) != w.zeroExtend 64) = false
  dsimp only
  rw [hrt]
  simp



private theorem step_zext (w : BitVec 32) (st : ExecState) (h0 : lookupReg st "0" = some (.bits .i32 w)) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st (.zext "2" .i32 (.reg "0") .i64) =
    .inr (bindReg st "2" (.bits .i64 (w.zeroExtend 64))) := by
  have hle : IntWidth.i32.bits ≤ IntWidth.i64.bits := by decide
  simp [stepInstrBy, evalOperand, h0, hle]
  change bindReg st "2" (LLVMVal.bits IntWidth.i64 (BitVec.setWidth 64 w)) = _
  rfl

private theorem step_shl_zext32 (w : BitVec 32) (st : ExecState)
    (h2 : lookupReg st "2" = some (.bits .i64 (w.zeroExtend 64))) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st
      (.shl "3" .nswNuw .i64 (.reg "2") (.constInt .i64 1#64)) =
    .inr (bindReg st "3" (.bits .i64 (w.zeroExtend 64 <<< 1#64))) := by
  have hlt : ¬ (IntWidth.i64.bits ≤ (1#64 : BitVec 64).toNat) := by decide
  have hn := shlOverflowNUW_zext32_one w
  have hs := shlOverflowNSW_zext32_one w
  simp [stepInstrBy, shiftResult, evalOperand, h2, hlt, hn, hs, flagsOverflow]
  intro hle'
  exact absurd hle' hlt

private theorem step_or_one (x : BitVec 64) (st : ExecState)
    (h : lookupReg st "3" = some (.bits .i64 x)) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st
      (.or_ "4" .i64 (.reg "3") (.constInt .i64 1#64)) =
    .inr (bindReg st "4" (.bits .i64 (x ||| 1#64))) := by
  simp [stepInstrBy, binResult, evalOperand, h, flagsOverflow]
  rfl

private theorem step_inttoptr (x : BitVec 64) (st : ExecState)
    (h : lookupReg st "4" = some (.bits .i64 x)) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st
      (.inttoptr "5" .i64 (.reg "4") 0) =
    .inr (bindReg st "5" (.ptr x)) := by
  simp [stepInstrBy, evalOperand, h]
  rfl


private theorem evalPhis_nil (st : ExecState) (prev : Option BlockLabel) : evalPhis st prev [] = [] := rfl
private theorem commitPhis_nil (st : ExecState) : commitPhis st [] = st := rfl

private theorem execBlockBy_ret_gen (R : RunCall) (fn : LLVMFn) (fuel : Nat)
    (st : ExecState) (label : BlockLabel) (body : List LLVMInstr) (ty : LLVMType) (op : Operand)
    (rv : LLVMVal) (st' : ExecState)
    (hinstr : execInstrsBy R st body = .inr st')
    (hret : evalTypedOperand st' ty op = rv) :
    execBlockBy R fn (fuel + 1) st { label := label, phis := [], body := body, term := .ret (some (ty, op)) }
      = .returned (some rv) st'.mem := by
  rw [execBlockBy]
  simp only [evalPhis_nil, commitPhis_nil]
  rw [hinstr]
  dsimp only
  rw [hret]

private theorem execInstrsBy_cons {R : RunCall} {st st' : ExecState} {i : LLVMInstr} {is : List LLVMInstr}
    (hi : stepInstrBy R st i = .inr st') :
    execInstrsBy R st (i :: is) = execInstrsBy R st' is := by
  simp [execInstrsBy, hi]

private theorem initGlobals_core : initGlobals coreRuntimeShimsMod = some ({}, []) := by decide

private def fnBox32 : LLVMFn :=
  { name := "lean_native_rt_box_uint32", retTy := .ptr 0,
    params := [{ name := "0", ty := .int .i32, attrs := [] }], cc := .ccc, retExtAttr := none,
    blocks := [
      { label := "entry", phis := [],
        body := [.zext "2" .i32 (.reg "0") .i64,
          .shl "3" .nswNuw .i64 (.reg "2") (.constInt .i64 1#64),
          .or_ "4" .i64 (.reg "3") (.constInt .i64 1#64),
          .inttoptr "5" .i64 (.reg "4") 0],
        term := .ret (some (.ptr 0, .reg "5")) }] }

private def fnUnbox32 : LLVMFn :=
  { name := "lean_native_rt_unbox_uint32", retTy := .int .i32,
    params := [{ name := "0", ty := .ptr 0, attrs := [] }], cc := .ccc, retExtAttr := none,
    blocks := [
      { label := "entry", phis := [],
        body := [.ptrtoint "2" 0 (.reg "0") .i64,
          .lshr "3" false .i64 (.reg "2") (.constInt .i64 1#64),
          .trunc "4" .i64 (.reg "3") .i32],
        term := .ret (some (.int .i32, .reg "4")) }] }

private def fnIsScalar : LLVMFn :=
  { name := "lean_native_rt_is_scalar", retTy := .int .i8,
    params := [{ name := "0", ty := .ptr 0, attrs := [] }], cc := .ccc, retExtAttr := some .zeroext,
    blocks := [
      { label := "entry", phis := [],
        body := [.ptrtoint "2" 0 (.reg "0") .i64,
          .trunc "3" .i64 (.reg "2") .i8,
          .and_ "4" .i8 (.reg "3") (.constInt .i8 1#8)],
        term := .ret (some (.int .i8, .reg "4")) }] }

private def fnExcl : LLVMFn :=
  { name := "lean_native_rt_is_exclusive_obj", retTy := .int .i8,
    params := [{ name := "0", ty := .ptr 0, attrs := [] }], cc := .ccc, retExtAttr := some .zeroext,
    blocks := [
      { label := "entry", phis := [],
        body := [.ptrtoint "2" 0 (.reg "0") .i64,
          .and_ "3" .i64 (.reg "2") (.constInt .i64 1#64),
          .icmp "4" .eq (.int .i64) (.reg "3") (.constInt .i64 0#64)],
        term := .condBr (.reg "4") "5" "9" },
      { label := "5", phis := [],
        body := [.load "6" false (.int .i32) (.reg "0") 4 0,
          .icmp "7" .eq (.int .i32) (.reg "6") (.constInt .i32 1#32),
          .zext "8" .i1 (.reg "7") .i8],
        term := .br "9" },
      { label := "9",
        phis := [
          { dst := "10", ty := .int .i8,
            incomings := [(.constInt .i8 0#8, "entry"), (.reg "8", "5")] }
        ],
        body := [],
        term := .ret (some (.int .i8, .reg "10")) }
    ] }

private def fnCtorGet : LLVMFn :=
  { name := "lean_native_rt_ctor_get_uint64", retTy := .int .i64,
    params := [{ name := "0", ty := .ptr 0, attrs := [.readonly] },
      { name := "1", ty := .int .i32, attrs := [] }], cc := .ccc, retExtAttr := none,
    blocks := [
      { label := "entry", phis := [],
        body := [.getelementptr "2" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
            [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
          .zext "3" .i32 (.reg "1") .i64,
          .getelementptr "4" true (.int .i8) (.reg "2") [(.i64, .reg "3")] 0,
          .load "5" false (.int .i64) (.reg "4") 8 0],
        term := .ret (some (.int .i64, .reg "5")) }] }

private def fnCtorSet : LLVMFn :=
  { name := "lean_native_rt_ctor_set_uint64", retTy := .void,
    params := [{ name := "0", ty := .ptr 0, attrs := [.writeonly] },
      { name := "1", ty := .int .i32, attrs := [] },
      { name := "2", ty := .int .i64, attrs := [] }], cc := .ccc, retExtAttr := none,
    blocks := [
      { label := "entry", phis := [],
        body := [.getelementptr "3" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
            [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
          .zext "4" .i32 (.reg "1") .i64,
          .getelementptr "5" true (.int .i8) (.reg "3") [(.i64, .reg "4")] 0,
          .store false (.int .i64) (.reg "2") (.reg "5") 8 0],
        term := .ret none }] }

private theorem find_fnBox32 :
    coreRuntimeShimsMod.fns.find? (fun f => f.name == "lean_native_rt_box_uint32") = some fnBox32 := by
  decide

private theorem find_fnUnbox32 :
    coreRuntimeShimsMod.fns.find? (fun f => f.name == "lean_native_rt_unbox_uint32") = some fnUnbox32 := by
  decide

private theorem find_fnIsScalar :
    coreRuntimeShimsMod.fns.find? (fun f => f.name == "lean_native_rt_is_scalar") = some fnIsScalar := by
  decide

private theorem find_fnExcl :
    coreRuntimeShimsMod.fns.find? (fun f => f.name == "lean_native_rt_is_exclusive_obj") = some fnExcl := by
  decide

private theorem find_fnCtorGet :
    coreRuntimeShimsMod.fns.find? (fun f => f.name == "lean_native_rt_ctor_get_uint64") = some fnCtorGet := by
  decide

private theorem find_fnCtorSet :
    coreRuntimeShimsMod.fns.find? (fun f => f.name == "lean_native_rt_ctor_set_uint64") = some fnCtorSet := by
  decide

private theorem box32_exec (w : BitVec IntWidth.i32.bits) :
    execFn coreRuntimeShimsMod fnBox32 [.bits .i32 w] 4 =
      .returned (some (.ptr ((w.zeroExtend 64 <<< 1) ||| 1#64))) := by
  unfold execFn
  rw [initGlobals_core]
  rw [show fnBox32.blocks = [fnBox32.blocks.head!] from rfl]
  dsimp only
  have hb : bindArgs { mem := {}, globals := [] } fnBox32.params [.bits .i32 w] =
      some (bindReg { mem := {}, globals := [] } "0" (.bits .i32 w)) := rfl
  rw [hb]
  change execBlock coreRuntimeShimsMod fnBox32 4 (bindReg { mem := {}, globals := [] } "0" (.bits .i32 w))
      { label := "entry", phis := [],
        body := [.zext "2" .i32 (.reg "0") .i64,
          .shl "3" .nswNuw .i64 (.reg "2") (.constInt .i64 1#64),
          .or_ "4" .i64 (.reg "3") (.constInt .i64 1#64),
          .inttoptr "5" .i64 (.reg "4") 0],
        term := .ret (some (.ptr 0, .reg "5")) } =
      .returned (some (.ptr ((w.zeroExtend 64 <<< 1) ||| 1#64)))
  change calleeResToOutcome
    (execBlockBy (fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle) fnBox32 4
      (bindReg { mem := {}, globals := [] } "0" (.bits .i32 w))
      { label := "entry", phis := [],
        body := [LLVMInstr.zext "2" .i32 (.reg "0") .i64,
          LLVMInstr.shl "3" .nswNuw .i64 (.reg "2") (.constInt .i64 1#64),
          LLVMInstr.or_ "4" .i64 (.reg "3") (.constInt .i64 1#64),
          LLVMInstr.inttoptr "5" .i64 (.reg "4") 0],
        term := .ret (some (.ptr 0, .reg "5")) }) =
    ExecOutcome.returned (some (.ptr ((w.zeroExtend 64 <<< 1) ||| 1#64)))
  have hinstr : execInstrsBy (fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle)
        (bindReg { mem := {}, globals := [] } "0" (.bits .i32 w))
        [LLVMInstr.zext "2" .i32 (.reg "0") .i64,
         LLVMInstr.shl "3" .nswNuw .i64 (.reg "2") (.constInt .i64 1#64),
         LLVMInstr.or_ "4" .i64 (.reg "3") (.constInt .i64 1#64),
         LLVMInstr.inttoptr "5" .i64 (.reg "4") 0] =
      .inr (bindReg (bindReg (bindReg (bindReg (bindReg { mem := {}, globals := [] } "0" (.bits .i32 w))
          "2" (.bits .i64 (w.zeroExtend 64))) "3" (.bits .i64 (w.zeroExtend 64 <<< 1#64)))
          "4" (.bits .i64 ((w.zeroExtend 64 <<< 1#64) ||| 1#64))) "5" (.ptr ((w.zeroExtend 64 <<< 1#64) ||| 1#64))) := by
    change execInstrsBy (runCallWith coreRuntimeShimsMod 4)
        (bindReg { mem := {}, globals := [] } "0" (.bits .i32 w))
        (LLVMInstr.zext "2" .i32 (.reg "0") .i64 ::
         LLVMInstr.shl "3" .nswNuw .i64 (.reg "2") (.constInt .i64 1#64) ::
         LLVMInstr.or_ "4" .i64 (.reg "3") (.constInt .i64 1#64) ::
         LLVMInstr.inttoptr "5" .i64 (.reg "4") 0 :: []) = _
    refine (execInstrsBy_cons (step_zext w _ rfl)).trans ?_
    refine (execInstrsBy_cons (step_shl_zext32 w _ rfl)).trans ?_
    refine (execInstrsBy_cons (step_or_one _ _ rfl)).trans ?_
    refine (execInstrsBy_cons (step_inttoptr _ _ rfl)).trans ?_
    rfl
  rw [execBlockBy_ret_gen (R := fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle)
      (fn := fnBox32) (fuel := 3)
      (st := bindReg { mem := {}, globals := [] } "0" (.bits .i32 w))
      (label := "entry")
      (body := [LLVMInstr.zext "2" .i32 (.reg "0") .i64,
        LLVMInstr.shl "3" .nswNuw .i64 (.reg "2") (.constInt .i64 1#64),
        LLVMInstr.or_ "4" .i64 (.reg "3") (.constInt .i64 1#64),
        LLVMInstr.inttoptr "5" .i64 (.reg "4") 0])
      (ty := .ptr 0) (op := .reg "5")
      (rv := .ptr ((w.zeroExtend 64 <<< 1) ||| 1#64))
      (st' := bindReg (bindReg (bindReg (bindReg (bindReg { mem := {}, globals := [] } "0" (.bits .i32 w))
          "2" (.bits .i64 (w.zeroExtend 64))) "3" (.bits .i64 (w.zeroExtend 64 <<< 1#64)))
          "4" (.bits .i64 ((w.zeroExtend 64 <<< 1#64) ||| 1#64))) "5" (.ptr ((w.zeroExtend 64 <<< 1#64) ||| 1#64)))
      hinstr (by simp [evalTypedOperand, evalOperand, lookupReg, bindReg])]
  rfl

private theorem step_ptrtoint {R : RunCall} (p : BitVec 64) (st : ExecState) (dst : RegName) (as_ : Nat)
    (h : lookupReg st "0" = some (.ptr p)) :
    stepInstrBy R st (.ptrtoint dst as_ (.reg "0") .i64) =
    .inr (bindReg st dst (.bits .i64 p)) := by
  simp [stepInstrBy, evalOperand, h]
  have htr : p.truncate 64 = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hp : p.toNat < 2 ^ 64 := p.isLt
    rw [Nat.mod_eq_of_lt hp]
  change bindReg st dst (LLVMVal.bits IntWidth.i64 (BitVec.truncate 64 p)) = _
  rw [htr]

private theorem step_lshr_one (x : BitVec 64) (st : ExecState) (src : RegName) (dst : RegName)
    (h : lookupReg st src = some (.bits .i64 x)) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st (.lshr dst false .i64 (.reg src) (.constInt .i64 1#64)) =
    .inr (bindReg st dst (.bits .i64 (x >>> 1#64))) := by
  have hlt : ¬ (IntWidth.i64.bits ≤ (1#64 : BitVec 64).toNat) := by decide
  simp [stepInstrBy, shiftResult, evalOperand, h, hlt, flagsOverflow]
  intro hle'
  exact absurd hle' hlt

private theorem step_trunc32 (x : BitVec 64) (st : ExecState) (src : RegName) (dst : RegName)
    (h : lookupReg st src = some (.bits .i64 x)) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st (.trunc dst .i64 (.reg src) .i32) =
    .inr (bindReg st dst (.bits .i32 (x.truncate 32))) := by
  have hle : IntWidth.i32.bits ≤ IntWidth.i64.bits := by decide
  simp [stepInstrBy, evalOperand, h, hle]
  change bindReg st dst (LLVMVal.bits IntWidth.i32 (BitVec.setWidth 32 x)) = _
  rfl
private theorem step_trunc8 (x : BitVec 64) (st : ExecState) (src : RegName) (dst : RegName)
    (h : lookupReg st src = some (.bits .i64 x)) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st (.trunc dst .i64 (.reg src) .i8) =
    .inr (bindReg st dst (.bits .i8 (x.truncate 8))) := by
  have hle : IntWidth.i8.bits ≤ IntWidth.i64.bits := by decide
  simp [stepInstrBy, evalOperand, h, hle]
  change bindReg st dst (LLVMVal.bits IntWidth.i8 (BitVec.setWidth 8 x)) = _
  rfl

private theorem step_and_const8 (x : BitVec 8) (st : ExecState) (src : RegName) (dst : RegName)
    (h : lookupReg st src = some (.bits .i8 x)) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st (.and_ dst .i8 (.reg src) (.constInt .i8 1#8)) =
    .inr (bindReg st dst (.bits .i8 (x &&& 1#8))) := by
  simp [stepInstrBy, binResult, evalOperand, h, flagsOverflow]
  rfl

private theorem unbox32_exec (w : BitVec IntWidth.i32.bits) :
    execFn coreRuntimeShimsMod fnUnbox32 [.ptr ((w.zeroExtend 64 <<< 1) ||| 1#64)] 4 =
      .returned (some (.bits .i32 w)) := by
  unfold execFn
  rw [initGlobals_core]
  rw [show fnUnbox32.blocks = [fnUnbox32.blocks.head!] from rfl]
  dsimp only
  let tagged : BitVec 64 := (w.zeroExtend 64 <<< 1) ||| 1#64
  have hb : bindArgs { mem := {}, globals := [] } fnUnbox32.params [.ptr tagged] =
      some (bindReg { mem := {}, globals := [] } "0" (.ptr tagged)) := rfl
  rw [hb]
  change execBlock coreRuntimeShimsMod fnUnbox32 4
      (bindReg { mem := {}, globals := [] } "0" (.ptr tagged))
      { label := "entry", phis := [],
        body := [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
          LLVMInstr.lshr "3" false .i64 (.reg "2") (.constInt .i64 1#64),
          LLVMInstr.trunc "4" .i64 (.reg "3") .i32],
        term := .ret (some (.int .i32, .reg "4")) } =
      .returned (some (.bits .i32 w))
  let s0 : ExecState := bindReg { mem := {}, globals := [] } "0" (.ptr tagged)
  let s1 : ExecState := bindReg s0 "2" (.bits .i64 tagged)
  let s2 : ExecState := bindReg s1 "3" (.bits .i64 (tagged >>> 1#64))
  let s3 : ExecState := bindReg s2 "4" (.bits .i32 ((tagged >>> 1#64).truncate 32))
  have hinstr : execInstrsBy (fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle)
        s0
        [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
         LLVMInstr.lshr "3" false .i64 (.reg "2") (.constInt .i64 1#64),
         LLVMInstr.trunc "4" .i64 (.reg "3") .i32] = .inr s3 := by
    change execInstrsBy (runCallWith coreRuntimeShimsMod 4) s0
          (LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64 ::
           LLVMInstr.lshr "3" false .i64 (.reg "2") (.constInt .i64 1#64) ::
           LLVMInstr.trunc "4" .i64 (.reg "3") .i32 :: []) = _
    refine (execInstrsBy_cons (step_ptrtoint tagged _ "2" 0 rfl)).trans ?_
    refine (execInstrsBy_cons (step_lshr_one tagged _ "2" "3" rfl)).trans ?_
    refine (execInstrsBy_cons (step_trunc32 _ _ "3" "4" rfl)).trans ?_
    rfl
  change calleeResToOutcome
    (execBlockBy (fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle) fnUnbox32 4
      (bindReg { mem := {}, globals := [] } "0" (.ptr tagged))
      { label := "entry", phis := [],
        body := [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
          LLVMInstr.lshr "3" false .i64 (.reg "2") (.constInt .i64 1#64),
          LLVMInstr.trunc "4" .i64 (.reg "3") .i32],
        term := .ret (some (.int .i32, .reg "4")) }) =
    ExecOutcome.returned (some (.bits .i32 w))
  have hretc : evalTypedOperand s3 (.int .i32) (.reg "4") = .bits .i32 w := by
    have hz : (tagged >>> 1#64).truncate 32 = w := by
      have h33 : tagged >>> 1#64 = w.zeroExtend 64 := zeroExtend_shift_or_odd_32 w
      rw [h33]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      change (w.zeroExtend 64).toNat % 2 ^ 32 = w.toNat
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      change w.toNat % 2 ^ 64 % 2 ^ 32 = w.toNat
      rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
      exact Nat.mod_eq_of_lt w.isLt
    dsimp only [s3, s2, s1, s0]
    rw [hz]
    simp [evalTypedOperand, evalOperand, lookupReg, bindReg]
  rw [execBlockBy_ret_gen (R := fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle)
      (fn := fnUnbox32) (fuel := 3)
      (st := s0)
      (label := "entry")
      (body := [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
        LLVMInstr.lshr "3" false .i64 (.reg "2") (.constInt .i64 1#64),
        LLVMInstr.trunc "4" .i64 (.reg "3") .i32])
      (ty := .int .i32) (op := .reg "4")
      (rv := .bits .i32 w)
      (st' := s3)
      hinstr hretc]
  rfl
private theorem isScalar_exec (w : BitVec IntWidth.i32.bits) :
    execFn coreRuntimeShimsMod fnIsScalar [.ptr ((w.zeroExtend 64 <<< 1) ||| 1#64)] 4 =
      .returned (some (.bits .i8 1#8)) := by
  unfold execFn
  rw [initGlobals_core]
  rw [show fnIsScalar.blocks = [fnIsScalar.blocks.head!] from rfl]
  dsimp only
  let tagged : BitVec 64 := (w.zeroExtend 64 <<< 1) ||| 1#64
  have hb : bindArgs { mem := {}, globals := [] } fnIsScalar.params [.ptr tagged] =
      some (bindReg { mem := {}, globals := [] } "0" (.ptr tagged)) := rfl
  rw [hb]
  change execBlock coreRuntimeShimsMod fnIsScalar 4
      (bindReg { mem := {}, globals := [] } "0" (.ptr tagged))
      { label := "entry", phis := [],
        body := [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
          LLVMInstr.trunc "3" .i64 (.reg "2") .i8,
          LLVMInstr.and_ "4" .i8 (.reg "3") (.constInt .i8 1#8)],
        term := .ret (some (.int .i8, .reg "4")) } =
      .returned (some (.bits .i8 1#8))
  let s0 : ExecState := bindReg { mem := {}, globals := [] } "0" (.ptr tagged)
  let s1 : ExecState := bindReg s0 "2" (.bits .i64 tagged)
  let s2 : ExecState := bindReg s1 "3" (.bits .i8 (tagged.truncate 8))
  let s3 : ExecState := bindReg s2 "4" (.bits .i8 ((tagged.truncate 8) &&& 1#8))
  have hinstr : execInstrsBy (fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle)
        s0
        [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
         LLVMInstr.trunc "3" .i64 (.reg "2") .i8,
         LLVMInstr.and_ "4" .i8 (.reg "3") (.constInt .i8 1#8)] = .inr s3 := by
    change execInstrsBy (runCallWith coreRuntimeShimsMod 4) s0
          (LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64 ::
           LLVMInstr.trunc "3" .i64 (.reg "2") .i8 ::
           LLVMInstr.and_ "4" .i8 (.reg "3") (.constInt .i8 1#8) :: []) = _
    refine (execInstrsBy_cons (step_ptrtoint tagged _ "2" 0 rfl)).trans ?_
    refine (execInstrsBy_cons (step_trunc8 tagged _ "2" "3" rfl)).trans ?_
    refine (execInstrsBy_cons (step_and_const8 _ _ "3" "4" rfl)).trans ?_
    rfl
  change calleeResToOutcome
    (execBlockBy (fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle) fnIsScalar 4
      s0
      { label := "entry", phis := [],
        body := [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
          LLVMInstr.trunc "3" .i64 (.reg "2") .i8,
          LLVMInstr.and_ "4" .i8 (.reg "3") (.constInt .i8 1#8)],
        term := .ret (some (.int .i8, .reg "4")) }) =
    ExecOutcome.returned (some (.bits .i8 1#8))
  have hretc : evalTypedOperand s3 (.int .i8) (.reg "4") = .bits .i8 1#8 := by
    have hodd : ((tagged.truncate 8) &&& 1#8) = 1#8 := by
      have := trunc_and_low_bit tagged
      have h1 : (tagged &&& 1#64) == 1#64 := by
        have : tagged = (w.zeroExtend 64 <<< 1) ||| 1#64 := rfl
        rw [this]
        exact beq_iff_eq.mpr (or_one_and_one (w.zeroExtend 64 <<< 1))
      rw [h1] at this
      simpa using this
    dsimp only [s3, s2, s1, s0]
    rw [hodd]
    simp [evalTypedOperand, evalOperand, lookupReg, bindReg]
  rw [execBlockBy_ret_gen (R := fun s d c r g a => runCallWith coreRuntimeShimsMod 4 s d c r g a extOracle)
      (fn := fnIsScalar) (fuel := 3)
      (st := s0)
      (label := "entry")
      (body := [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
        LLVMInstr.trunc "3" .i64 (.reg "2") .i8,
        LLVMInstr.and_ "4" .i8 (.reg "3") (.constInt .i8 1#8)])
      (ty := .int .i8) (op := .reg "4")
      (rv := .bits .i8 1#8)
      (st' := s3)
      hinstr hretc]
  rfl
private theorem step_and_const64 {R : RunCall} (x : BitVec 64) (st : ExecState) (src : RegName) (dst : RegName)
    (h : lookupReg st src = some (.bits .i64 x)) :
    stepInstrBy R st (.and_ dst .i64 (.reg src) (.constInt .i64 1#64)) =
    .inr (bindReg st dst (.bits .i64 (x &&& 1#64))) := by
  simp [stepInstrBy, binResult, evalOperand, h, flagsOverflow]
  rfl

private theorem step_icmp_eq_zero_false {R : RunCall} (x : BitVec 64) (st : ExecState) (a dst : RegName)
    (h : lookupReg st a = some (.bits .i64 x))
    (hx : @BEq.beq (BitVec IntWidth.i64.bits) _ x (0#64 : BitVec IntWidth.i64.bits) = false) :
    stepInstrBy R st (.icmp dst .eq (.int .i64) (.reg a) (.constInt .i64 0#64)) =
    .inr (bindReg st dst (.bits .i1 0#1)) := by
  simp [stepInstrBy, evalOperand, h]
  simp only [icmpEval]
  simp only [hx, Bool.false_eq_true, ite_false]

private theorem beq_and1_false (p : BitVec 64) (hp : p &&& 1#64 = 1#64) :
    @BEq.beq (BitVec IntWidth.i64.bits) _ (p &&& 1#64) (0#64 : BitVec IntWidth.i64.bits) = false := by
  rw [show (p &&& 1#64) = 1#64 from hp]
  decide

private def exclPhiBlock : LLVMBlock := fnExcl.blocks.get ⟨2, by decide⟩
private theorem findBlock_excl9 : findBlock fnExcl "9" = some exclPhiBlock := by decide
private theorem excl_instrs (p : BitVec 64) (mem : ByteMem) (globals : List (GlobalSym × BitVec 64)) (hp : p &&& 1#64 = 1#64) :
    execInstrsBy (runCallWith coreRuntimeShimsMod 8)
      (bindReg { mem := mem, globals := globals } "0" (.ptr p))
      [LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64,
       LLVMInstr.and_ "3" .i64 (.reg "2") (.constInt .i64 1#64),
       LLVMInstr.icmp "4" .eq (.int .i64) (.reg "3") (.constInt .i64 0#64)] =
      .inr (bindReg (bindReg (bindReg (bindReg { mem := mem, globals := globals } "0" (.ptr p))
        "2" (.bits .i64 p)) "3" (.bits .i64 (p &&& 1#64))) "4" (.bits .i1 0#1)) := by
  let s0 : ExecState := bindReg { mem := mem, globals := globals } "0" (.ptr p)
  let s1 : ExecState := bindReg s0 "2" (.bits .i64 p)
  let s2 : ExecState := bindReg s1 "3" (.bits .i64 (p &&& 1#64))
  let s3 : ExecState := bindReg s2 "4" (.bits .i1 0#1)
  change execInstrsBy (runCallWith coreRuntimeShimsMod 8) s0
        (LLVMInstr.ptrtoint "2" 0 (.reg "0") .i64 ::
         LLVMInstr.and_ "3" .i64 (.reg "2") (.constInt .i64 1#64) ::
         LLVMInstr.icmp "4" .eq (.int .i64) (.reg "3") (.constInt .i64 0#64) :: []) = .inr s3
  refine (execInstrsBy_cons (step_ptrtoint p _ "2" 0 rfl)).trans ?_
  refine (execInstrsBy_cons (step_and_const64 _ _ "2" "3" rfl)).trans ?_
  refine (execInstrsBy_cons (step_icmp_eq_zero_false _ _ "3" "4" rfl (beq_and1_false p hp))).trans ?_
  rfl
private theorem excl_exec_block (p : BitVec 64) (mem : ByteMem) (globals : List (GlobalSym × BitVec 64))
    (hp : p &&& 1#64 = 1#64) :
    execBlockBy (runCallWith coreRuntimeShimsMod 8) fnExcl 8
      (bindReg { mem := mem, globals := globals } "0" (.ptr p)) fnExcl.blocks.head! =
      .returned (some (.bits .i8 0#8)) mem := by
  have hentry : fnExcl.blocks.head! =
      { label := "entry", phis := [],
        body := [.ptrtoint "2" 0 (.reg "0") .i64, .and_ "3" .i64 (.reg "2") (.constInt .i64 1#64),
          .icmp "4" .eq (.int .i64) (.reg "3") (.constInt .i64 0#64)],
        term := .condBr (.reg "4") "5" "9" } := rfl
  rw [hentry]
  change execBlockBy (runCallWith coreRuntimeShimsMod 8) fnExcl (7 + 1)
      (bindReg { mem := mem, globals := globals } "0" (.ptr p))
      { label := "entry", phis := [],
        body := [.ptrtoint "2" 0 (.reg "0") .i64, .and_ "3" .i64 (.reg "2") (.constInt .i64 1#64),
          .icmp "4" .eq (.int .i64) (.reg "3") (.constInt .i64 0#64)],
        term := .condBr (.reg "4") "5" "9" } = _
  rw [execBlockBy]
  dsimp only
  rw [evalPhis_nil, commitPhis_nil]
  rw [excl_instrs p mem globals hp]
  dsimp only
  rw [evalOperand]
  have hl : List.lookup "4" (bindReg (bindReg (bindReg (bindReg { mem := mem, globals := globals }
      "0" (.ptr p)) "2" (.bits .i64 p)) "3" (.bits .i64 (p &&& 1#64))) "4" (.bits .i1 0#1)).regs =
      some (.bits .i1 0#1) := by
    show List.lookup "4" (("4", _) :: _) = _
    rw [List.lookup_cons]
    simp only [beq_self_eq_true, ite_true]
  rw [show (lookupReg (bindReg (bindReg (bindReg (bindReg { mem := mem, globals := globals }
      "0" (.ptr p)) "2" (.bits .i64 p)) "3" (.bits .i64 (p &&& 1#64))) "4" (.bits .i1 0#1)) "4") =
      some (.bits .i1 0#1) from hl]
  let s3 : ExecState := bindReg (bindReg (bindReg (bindReg { mem := mem, globals := globals } "0" (.ptr p))
      "2" (.bits .i64 p)) "3" (.bits .i64 (p &&& 1#64))) "4" (.bits .i1 0#1)
  change (match findBlock fnExcl (if ((0#1 : BitVec IntWidth.i1.bits) == 1#1) = true then "5" else "9") with
    | none => CalleeRes.ub "branch to missing block"
    | some next => execBlockBy (runCallWith coreRuntimeShimsMod 8) fnExcl 7 { s3 with prevBlock := some "entry" } next) = _
  let R := runCallWith coreRuntimeShimsMod 8
  have hbf' : (((0#1 : BitVec IntWidth.i1.bits) == 1#1) = true) = False := by decide
  have hm : (match findBlock fnExcl (if (((0#1 : BitVec IntWidth.i1.bits) == 1#1) = true) then "5" else "9") with
      | none => CalleeRes.ub "branch to missing block"
      | some next => execBlockBy R fnExcl 7 { s3 with prevBlock := some "entry" } next) =
      (match findBlock fnExcl "9" with
      | none => CalleeRes.ub "branch to missing block"
      | some next => execBlockBy R fnExcl 7 { s3 with prevBlock := some "entry" } next) := by
    have h1 : (if (((0#1 : BitVec IntWidth.i1.bits) == 1#1) = true) then "5" else "9") = "9" := by
      simp only [hbf', Bool.false_eq_true, ite_false]
    rw [h1]
  rw [hm]
  rw [show findBlock fnExcl "9" = some exclPhiBlock from findBlock_excl9]
  have hphiDef : exclPhiBlock = fnExcl.blocks.get ⟨2, by decide⟩ := rfl
  rw [hphiDef]
  change execBlockBy R fnExcl (6 + 1) { s3 with prevBlock := some "entry" }
      (fnExcl.blocks.get ⟨2, by decide⟩) = _
  have hblk : fnExcl.blocks.get ⟨2, by decide⟩ =
      { label := "9", phis := [{ dst := "10", ty := .int .i8, incomings :=
          [(.constInt .i8 0#8, "entry"), (.reg "8", "5")] }], body := [],
        term := .ret (some (.int .i8, .reg "10")) } := rfl
  rw [hblk]
  rw [execBlockBy]
  dsimp only
  have heval : evalPhis { s3 with prevBlock := some "entry" } (some "entry")
      [{ dst := "10", ty := .int .i8, incomings := [(.constInt .i8 0#8, "entry"), (.reg "8", "5")] }] =
      [("10", LLVMVal.bits .i8 0#8)] := by
    show List.map _ ([{ dst := "10", ty := .int .i8, incomings := [(.constInt .i8 0#8, "entry"), (.reg "8", "5")] }] : List PhiNode) = _
    simp only [List.map_cons, List.map_nil, resolvePhi]
    have hf : List.find? (fun pair : Operand × BlockLabel => pair.snd == ("entry" : BlockLabel))
        [(Operand.constInt .i8 0#8, "entry"), (Operand.reg "8", "5")] = some (Operand.constInt .i8 0#8, "entry") := by
      simp [List.find?]
    rw [hf]
    rfl
  rw [heval]
  have hphi : commitPhis { s3 with prevBlock := some "entry" } [("10", LLVMVal.bits .i8 0#8)] =
      bindReg { s3 with prevBlock := some "entry" } "10" (.bits .i8 0#8) := rfl
  rw [hphi]
  have hnil : execInstrsBy R (bindReg { s3 with prevBlock := some "entry" } "10" (.bits .i8 0#8)) [] =
      .inr (bindReg { s3 with prevBlock := some "entry" } "10" (.bits .i8 0#8)) := rfl
  rw [hnil]
  have hret : evalTypedOperand (bindReg { s3 with prevBlock := some "entry" } "10"
      (.bits .i8 0#8)) (.int .i8) (.reg "10") = LLVMVal.bits .i8 0#8 := by
    unfold evalTypedOperand evalOperand lookupReg
    show (List.lookup "10" (("10", _) :: _)).getD _ = _
    rw [List.lookup_cons]
    simp only [beq_self_eq_true, ite_true]
    rfl
  show CalleeRes.returned (some (evalTypedOperand _ _ _)) _ = _
  rw [hret]
  rfl

private theorem gep_base_test (st : ExecState) (dst : RegName) (p : BitVec 64)
    (hinb : st.mem.inboundsInAlloc p.toNat (Int.ofNat p.toNat + 8) = true) :
    gepResult st dst true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) p
      [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] =
      .inr (bindReg st dst (.ptr (BitVec.ofNat 64 (Int.ofNat p.toNat + 8).toNat))) := by
  unfold gepResult
  have hnone : ([(IntWidth.i64, Operand.constInt IntWidth.i64 0#64),
      (IntWidth.i32, Operand.constInt IntWidth.i32 1#32)] : List (IntWidth × Operand)).any
      (fun pair => isPoison (evalOperand st pair.snd)) = false := by
    simp [evalOperand, isPoison]
  rw [show ([(IntWidth.i64, Operand.constInt IntWidth.i64 0#64),
      (IntWidth.i32, Operand.constInt IntWidth.i32 1#32)] : List (IntWidth × Operand)).any
      (fun pair => isPoison (evalOperand st pair.snd)) = false from hnone]
  refine Eq.trans ?_ (by rfl)
  have hmap : ([(IntWidth.i64, Operand.constInt IntWidth.i64 0#64),
      (IntWidth.i32, Operand.constInt IntWidth.i32 1#32)] : List (IntWidth × Operand)).mapM
      (fun x => match evalOperand st x.snd with
        | .poison => none
        | .bits w' v => if h : w' = x.fst then some (gepIndexSigned x.fst (h ▸ v), x.fst) else none
        | _ => none) = some [(0, .i64), (1, .i32)] := by
    simp only [evalOperand, List.mapM_cons, List.mapM_nil]
    have h0 : gepIndexSigned IntWidth.i64 (0#64 : BitVec IntWidth.i64.bits) = 0 := by decide
    have h1 : gepIndexSigned IntWidth.i32 (1#32 : BitVec IntWidth.i32.bits) = 1 := by decide
    simp only [h0, h1]
    rfl
  have hgoal : (if false = true then Sum.inr (bindReg st dst LLVMVal.poison)
      else match List.mapM (fun x => match evalOperand st x.snd with
        | .poison => none
        | .bits w' v => if h : w' = x.fst then some (gepIndexSigned x.fst (h ▸ v), x.fst) else none
        | _ => none) [(IntWidth.i64, Operand.constInt IntWidth.i64 0#64), (IntWidth.i32, Operand.constInt IntWidth.i32 1#32)] with
      | none => Sum.inl (ExecOutcome.ub "getelementptr index type mismatch")
      | some ixs =>
        match gepOffset (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) ixs with
        | none => Sum.inl (ExecOutcome.ub "getelementptr ill-typed index")
        | some off =>
          if (true && !st.mem.inboundsInAlloc p.toNat (Int.ofNat p.toNat + off)) = true then Sum.inr (bindReg st dst LLVMVal.poison)
          else if Int.ofNat p.toNat + off < 0 then Sum.inl (ExecOutcome.ub "getelementptr negative address")
          else Sum.inr (bindReg st dst (LLVMVal.ptr (BitVec.ofNat 64 (Int.ofNat p.toNat + off).toNat)))) =
      Sum.inr (bindReg st dst (.ptr (BitVec.ofNat 64 (Int.ofNat p.toNat + 8).toNat))) := by
    rw [hmap]
    dsimp only
    have hoff : gepOffset (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) [(0, .i64), (1, .i32)] = some 8 := by rfl
    rw [hoff]
    dsimp only
    have hnb : (true && !st.mem.inboundsInAlloc p.toNat (Int.ofNat p.toNat + 8)) = false := by
      show (!st.mem.inboundsInAlloc p.toNat (Int.ofNat p.toNat + 8)) = false
      rw [hinb]; rfl
    rw [hnb]
    rw [if_neg (by decide), if_neg (by decide)]
    have : ¬ (Int.ofNat p.toNat + 8 < 0) := by
      rw [Int.ofNat_eq_coe]
      omega
    rw [if_neg this]
  exact hgoal
private theorem allocAligned_inbounds (m : ByteMem) (sz align : Nat) (writable : Bool)
    (ptr : BitVec 64) (m' : ByteMem)
    (h_alloc : m.allocAligned sz align writable = some (ptr, m')) :
    m'.allocs = { base := ptr.toNat, size := Nat.max sz 1, align := ByteMem.effectiveAlign align, writable := writable } :: m.allocs ∧
    ptr.toNat + Nat.max sz 1 < 2 ^ 64 ∧
    ptr.toNat = ByteMem.alignUp (Nat.max m.nextAlloc 4096) (ByteMem.effectiveAlign align) := by
  unfold ByteMem.allocAligned at h_alloc
  dsimp only at h_alloc
  split at h_alloc
  case isTrue hfit =>
    injection h_alloc with hpair
    injection hpair with hptr hm'
    subst hptr hm'
    have hlt : ByteMem.alignUp (Nat.max m.nextAlloc 4096) (ByteMem.effectiveAlign align) < 2 ^ 64 := by omega
    have htn : (BitVec.ofNat 64 (ByteMem.alignUp (Nat.max m.nextAlloc 4096)
        (ByteMem.effectiveAlign align))).toNat =
        ByteMem.alignUp (Nat.max m.nextAlloc 4096) (ByteMem.effectiveAlign align) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    refine ⟨?_, by omega, htn⟩
    simp only [ByteMem.writeBytesAt, ByteMem.writeAt]
    rw [htn]
  case isFalse => contradiction

private theorem inbounds_of_alloc (m : ByteMem) (sz align : Nat) (writable : Bool)
    (ptr : BitVec 64) (m' : ByteMem)
    (h_alloc : m.allocAligned sz align writable = some (ptr, m'))
    (off : Nat) (hle : off < Nat.max sz 1) :
    m'.inboundsInAlloc ptr.toNat (Int.ofNat ptr.toNat + Int.ofNat off) = true := by
  obtain ⟨hallocs, hlt, _⟩ := allocAligned_inbounds m sz align writable ptr m' h_alloc
  unfold ByteMem.inboundsInAlloc
  have hpos : ¬ (Int.ofNat ptr.toNat + Int.ofNat off < 0) := by
    rw [Int.ofNat_eq_coe, Int.ofNat_eq_coe]; omega
  rw [if_neg hpos]
  dsimp only
  rw [hallocs]
  simp only [List.find?_cons]
  have h1 : (decide (ptr.toNat ≤ ptr.toNat) && decide (ptr.toNat ≤ ptr.toNat + Nat.max sz 1)) = true := by
    simp
  rw [h1]
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hto : (Int.ofNat ptr.toNat + Int.ofNat off).toNat = ptr.toNat + off := by
    rw [Int.ofNat_eq_coe, Int.ofNat_eq_coe]; omega
  rw [hto]
  omega
private theorem step_zext_i32_i64 (x : BitVec IntWidth.i32.bits) (st : ExecState) (src : RegName) (dst : RegName)
    (h : lookupReg st src = some (.bits .i32 x)) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st (.zext dst .i32 (.reg src) .i64) =
    .inr (bindReg st dst (.bits .i64 (x.zeroExtend 64))) := by
  have hle : IntWidth.i32.bits ≤ IntWidth.i64.bits := by decide
  simp [stepInstrBy, evalOperand, h, hle]
  rfl

private theorem step_gep_base (st : ExecState) (dst : RegName) (p : BitVec 64)
    (hbase : lookupReg st "0" = some (.ptr p))
    (hinb : st.mem.inboundsInAlloc p.toNat (Int.ofNat p.toNat + 8) = true) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st
      (.getelementptr dst true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
        [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0) =
    .inr (bindReg st dst (.ptr (BitVec.ofNat 64 (Int.ofNat p.toNat + 8).toNat))) := by
  simp only [stepInstrBy, evalOperand, hbase]
  exact gep_base_test st dst p hinb
private theorem serialize_i64 (val : BitVec 64) :
    serializeTypedVal (.int .i64) (.bits .i64 val) =
      ByteMem.initBytes (ByteMem.bvToLEBytes 8 val) := by
  have hbs : IntWidth.i64.byteSize = 8 := rfl
  show serializeTypedValAux (LLVMType.sizeOfType (.int .i64) + 1) (.int .i64) (.bits .i64 val) = _
  rfl

private theorem loadVal_storeTypedVal_i64 (m : ByteMem) (addr : BitVec 64) (val : BitVec 64) :
    loadVal (storeTypedVal m addr (.int .i64) (.bits .i64 val)) addr (.int .i64) =
      .bits .i64 val := by
  have hbs : (LLVMType.int IntWidth.i64).byteSize = 8 := rfl
  unfold loadVal storeTypedVal
  rw [serialize_i64, hbs]
  have hlen : (ByteMem.initBytes (ByteMem.bvToLEBytes 8 val)).length = 8 := by
    simp [ByteMem.initBytes_length, ByteMem.bvToLEBytes, ByteMem.natToLEBytes_length]
  have hrw := ByteMem.readBytesAt_writeBytesAt_same m addr.toNat
    (ByteMem.initBytes (ByteMem.bvToLEBytes 8 val))
  rw [hlen] at hrw
  rw [hrw]
  have htake : (ByteMem.initBytes (ByteMem.bvToLEBytes 8 val)).take 8 =
      ByteMem.initBytes (ByteMem.bvToLEBytes 8 val) :=
    List.take_of_length_le (by omega)
  have hbs2 : IntWidth.i64.byteSize = 8 := rfl
  have hconv : ByteMem.bvFromLEBytes IntWidth.i64.bits (ByteMem.bvToLEBytes 8 val) = val :=
    ByteMem.bvFromLEBytes_bvToLEBytes 8 val (by decide)
  rw [deserializeVal, deserializeValAux, hbs2, htake, ByteMem.bytesToBv?_initBytes, hconv]

private theorem alloc_base_ge (m : ByteMem) (sz align : Nat) (w : Bool)
    (ptr : BitVec 64) (m' : ByteMem)
    (h : m.allocAligned sz align w = some (ptr, m')) : 4096 ≤ ptr.toNat := by
  obtain ⟨_, hlt, hbase⟩ := allocAligned_inbounds m sz align w ptr m' h
  rw [hbase]
  exact Nat.le_trans (Nat.le_max_right _ _) (ByteMem.alignUp_ge _ _)

private theorem accessCheck_ctor (base : BitVec 64) (mem1 : ByteMem)
    (halloc : ({} : ByteMem).allocAligned 16 8 true = some (base, mem1))
    (needWrite : Bool) :
    accessCheck mem1 (BitVec.ofNat 64 (base.toNat + 8)) 8 8 needWrite = none := by
  obtain ⟨hallocs, hlt, _⟩ := allocAligned_inbounds {} 16 8 true base mem1 halloc
  have hge := alloc_base_ge {} 16 8 true base mem1 halloc
  have haddr : (BitVec.ofNat 64 (base.toNat + 8)).toNat = base.toNat + 8 := by
    have h16 : Nat.max 16 1 = 16 := rfl
    rw [h16] at hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base.toNat + 8 < 2 ^ 64)]
  have hne : BitVec.ofNat 64 (base.toNat + 8) ≠ 0#64 := by
    intro hz
    have : (BitVec.ofNat 64 (base.toNat + 8)).toNat = 0 := by rw [hz]; rfl
    rw [haddr] at this; omega
  have halign : isAligned (BitVec.ofNat 64 (base.toNat + 8)) 8 = true := by
    have hal := ByteMem.allocAligned_isAligned {} 16 8 true base mem1 (by decide) halloc
    unfold isAligned at hal ⊢
    rw [haddr]
    have hmod : base.toNat % 8 = 0 := by
      have := (Bool.and_eq_true_iff.mp hal).2
      exact beq_iff_eq.mp this
    simp only [isPow2, decide_true, Bool.true_and]
    apply beq_iff_eq.mpr
    omega
  have haccIn : mem1.accessInAlloc (BitVec.ofNat 64 (base.toNat + 8)).toNat 8 needWrite = true := by
    rw [haddr]
    show mem1.accessInAlloc (base.toNat + 8) 8 needWrite = true
    unfold ByteMem.accessInAlloc ByteMem.findAlloc
    rw [hallocs]
    dsimp only [List.find?]
    have hmax : Nat.max 16 1 = 16 := rfl
    have hfind : (decide (base.toNat ≤ base.toNat + 8) &&
        decide (base.toNat + 8 < base.toNat + Nat.max 16 1)) = true := by
      rw [hmax]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
    rw [hfind]
    dsimp only
    have h3 : (decide (base.toNat ≤ base.toNat + 8) &&
        decide (base.toNat + 8 + 8 ≤ base.toNat + 16) && (!needWrite || true)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, by cases needWrite <;> rfl⟩
    rw [hmax]
    exact h3
  have hbeq : ((BitVec.ofNat 64 (base.toNat + 8)) == 0#64) = false :=
    beq_false_of_ne hne
  have hpow : (!isPow2 8) = false := by decide
  have halign' : (!isAligned (BitVec.ofNat 64 (base.toNat + 8)) 8) = false := by
    rw [halign]; rfl
  have hacc' : (!mem1.accessInAlloc (BitVec.ofNat 64 (base.toNat + 8)).toNat 8 needWrite) = false := by
    rw [haccIn]; rfl
  unfold accessCheck
  rw [if_neg (by rw [hbeq]; simp)]
  rw [if_neg (by rw [hpow]; simp)]
  rw [if_neg (by rw [halign']; simp)]
  rw [if_neg (by rw [hacc']; simp)]

private theorem inbounds_ctor_second (base : BitVec 64) (mem1 : ByteMem)
    (halloc : ({} : ByteMem).allocAligned 16 8 true = some (base, mem1)) :
    mem1.inboundsInAlloc (base.toNat + 8) (Int.ofNat (base.toNat + 8)) = true := by
  obtain ⟨hallocs, _, _⟩ := allocAligned_inbounds {} 16 8 true base mem1 halloc
  unfold ByteMem.inboundsInAlloc
  have hpos : ¬ (Int.ofNat (base.toNat + 8) < 0) := by
    rw [Int.ofNat_eq_coe]; omega
  rw [if_neg hpos]
  dsimp only
  rw [hallocs]
  dsimp only [List.find?]
  have hmax : Nat.max 16 1 = 16 := rfl
  have h1 : (decide (base.toNat ≤ base.toNat + 8) &&
      decide (base.toNat + 8 ≤ base.toNat + Nat.max 16 1)) = true := by
    rw [hmax]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  rw [h1]
  dsimp only
  have hto : (Int.ofNat (base.toNat + 8)).toNat = base.toNat + 8 := by
    rw [Int.ofNat_eq_coe]
    exact Int.toNat_natCast _
  rw [hto]
  rw [hmax]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by omega⟩

private theorem step_gep_i8_zero (st : ExecState) (dst src idx : RegName) (b : BitVec 64)
    (hsrc : lookupReg st src = some (.ptr b))
    (hidx : lookupReg st idx = some (.bits .i64 0#64))
    (hinb : st.mem.inboundsInAlloc b.toNat (Int.ofNat b.toNat + Int.ofNat (0#64 : BitVec 64).toNat) = true) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st
      (.getelementptr dst true (.int .i8) (.reg src) [(.i64, .reg idx)] 0) =
    .inr (bindReg st dst (.ptr (BitVec.ofNat 64 (b.toNat + (0#64 : BitVec 64).toNat)))) := by
  have hev : evalOperand st (.reg idx) = .bits .i64 0#64 := by
    show (List.lookup idx st.regs).getD LLVMVal.poison = _
    have hlk : lookupReg st idx = some (.bits .i64 0#64) := hidx
    unfold lookupReg at hlk
    rw [hlk]
    rfl
  -- Direct gepResult computation with the register index evaluating to 0.
  have hgep : gepResult st dst true (.int .i8) b [(.i64, .reg idx)] =
      .inr (bindReg st dst (.ptr (BitVec.ofNat 64 (b.toNat + (0#64 : BitVec 64).toNat)))) := by
    unfold gepResult
    have hnone : ([(IntWidth.i64, Operand.reg idx)] : List (IntWidth × Operand)).any
        (fun pair => isPoison (evalOperand st pair.snd)) = false := by
      simp [hev, isPoison]
    rw [show (([(IntWidth.i64, Operand.reg idx)] : List (IntWidth × Operand)).any
        (fun pair => isPoison (evalOperand st pair.snd))) = false from hnone]
    refine Eq.trans ?_ (by rfl)
    have hgi : gepIndexSigned IntWidth.i64 (0#64 : BitVec IntWidth.i64.bits) =
        Int.ofNat (0#64 : BitVec 64).toNat := by decide
    have hmap : List.mapM (fun x : IntWidth × Operand => match evalOperand st x.snd with
          | .poison => none
          | .bits w' v => if h : w' = x.fst then some (gepIndexSigned x.fst (h ▸ v), x.fst) else none
          | _ => none) [(IntWidth.i64, Operand.reg idx)] =
        some [(Int.ofNat (0#64 : BitVec 64).toNat, .i64)] := by
      rw [List.mapM_cons, hev]
      simp only [↓reduceDIte, reduceCtorEq, bind, pure, hgi, List.mapM_nil]
      rfl
    have hgoal : (if false = true then Sum.inr (bindReg st dst LLVMVal.poison)
        else match List.mapM (fun x => match evalOperand st x.snd with
          | .poison => none
          | .bits w' v => if h : w' = x.fst then some (gepIndexSigned x.fst (h ▸ v), x.fst) else none
          | _ => none) [(IntWidth.i64, Operand.reg idx)] with
        | none => Sum.inl (ExecOutcome.ub "getelementptr index type mismatch")
        | some ixs =>
          match gepOffset (.int .i8) ixs with
          | none => Sum.inl (ExecOutcome.ub "getelementptr ill-typed index")
          | some off =>
            if (true && !st.mem.inboundsInAlloc b.toNat (Int.ofNat b.toNat + off)) = true then
              Sum.inr (bindReg st dst LLVMVal.poison)
            else if Int.ofNat b.toNat + off < 0 then Sum.inl (ExecOutcome.ub "getelementptr negative address")
            else Sum.inr (bindReg st dst (LLVMVal.ptr (BitVec.ofNat 64 (Int.ofNat b.toNat + off).toNat)))) =
        Sum.inr (bindReg st dst (.ptr (BitVec.ofNat 64 (b.toNat + (0#64 : BitVec 64).toNat)))) := by
      rw [hmap]
      dsimp only
      have hoff : gepOffset (.int .i8) [(Int.ofNat (0#64 : BitVec 64).toNat, .i64)] =
          some (Int.ofNat (0#64 : BitVec 64).toNat) := by
        unfold gepOffset
        dsimp only
        simp
      rw [hoff]
      dsimp only
      have hnb : (true && !st.mem.inboundsInAlloc b.toNat
          (Int.ofNat b.toNat + Int.ofNat (0#64 : BitVec 64).toNat)) = false := by
        show (!st.mem.inboundsInAlloc b.toNat _) = false
        rw [hinb]; rfl
      rw [hnb]
      have hpos : ¬ (Int.ofNat b.toNat + Int.ofNat (0#64 : BitVec 64).toNat < 0) := by
        have hz : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [hz]
        simp
      rw [if_neg (by decide), if_neg hpos]
      have hto : (Int.ofNat b.toNat + Int.ofNat (0#64 : BitVec 64).toNat).toNat =
          b.toNat + (0#64 : BitVec 64).toNat := by
        have hz : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [hz]
        simp
      rw [hto]
      rfl
    exact hgoal
  have hevSrc : evalOperand st (.reg src) = .ptr b := by
    show (List.lookup src st.regs).getD _ = _
    unfold lookupReg at hsrc; rw [hsrc]; rfl
  show stepInstrBy (runCallWith coreRuntimeShimsMod 4) st _ = _
  simp only [stepInstrBy, hevSrc]
  exact hgep

private theorem step_store_i64 (st : ExecState) (val addr : BitVec 64)
    (hval : lookupReg st "2" = some (.bits .i64 val))
    (hptr : lookupReg st "5" = some (.ptr addr))
    (hacc : accessCheck st.mem addr 8 8 true = none) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st
      (.store false (.int .i64) (.reg "2") (.reg "5") 8 0) =
    .inr { st with mem := storeTypedVal st.mem addr (.int .i64) (.bits .i64 val) } := by
  have heff : effectiveAlign (.int .i64) 8 = 8 := rfl
  have hbs : (LLVMType.int IntWidth.i64).byteSize = 8 := rfl
  have hacc' : accessCheck st.mem addr (LLVMType.int IntWidth.i64).byteSize 8 true = none := by
    rw [hbs]; exact hacc
  have hev5 : evalOperand st (.reg "5") = .ptr addr := by
    show (List.lookup "5" st.regs).getD _ = _
    unfold lookupReg at hptr; rw [hptr]; rfl
  have hev2 : evalTypedOperand st (.int .i64) (.reg "2") = .bits .i64 val := by
    have h1 : evalOperand st (.reg "2") = .bits .i64 val := by
      show (List.lookup "2" st.regs).getD _ = _
      unfold lookupReg at hval; rw [hval]; rfl
    simp [evalTypedOperand, h1]
  have heff2 : (if (8 == 0) = true then (LLVMType.int IntWidth.i64).abiAlign else 8) = 8 := by decide
  simp only [stepInstrBy, hev5, hev2, heff, hbs, heff2, hacc]

private theorem step_load_i64 (st : ExecState) (val addr : BitVec 64)
    (hptr : lookupReg st "4" = some (.ptr addr))
    (hacc : accessCheck st.mem addr 8 8 false = none)
    (hload : loadVal st.mem addr (.int .i64) = .bits .i64 val) :
    stepInstrBy (runCallWith coreRuntimeShimsMod 4) st
      (.load "5" false (.int .i64) (.reg "4") 8 0) =
    .inr (bindReg st "5" (.bits .i64 val)) := by
  have heff : effectiveAlign (.int .i64) 8 = 8 := rfl
  have hbs : (LLVMType.int IntWidth.i64).byteSize = 8 := rfl
  have hacc' : accessCheck st.mem addr (LLVMType.int IntWidth.i64).byteSize 8 false = none := by
    rw [hbs]; exact hacc
  have hev4 : evalOperand st (.reg "4") = .ptr addr := by
    show (List.lookup "4" st.regs).getD _ = _
    unfold lookupReg at hptr; rw [hptr]; rfl
  have heff2 : (if (8 == 0) = true then (LLVMType.int IntWidth.i64).abiAlign else 8) = 8 := by decide
  simp only [stepInstrBy, hev4, heff, hbs, heff2, hacc, hload]

private theorem ctorSet_exec (val : BitVec 64) (base : BitVec 64) (mem1 : ByteMem)
    (halloc : ({} : ByteMem).allocAligned 16 8 true = some (base, mem1)) :
    ∃ mem2,
      execBlockBy (runCallWith coreRuntimeShimsMod 4) fnCtorSet 4
        (bindReg (bindReg (bindReg { mem := mem1, globals := [] } "0" (.ptr base))
          "1" (.bits .i32 0#32)) "2" (.bits .i64 val)) fnCtorSet.blocks.head! =
        .returned none mem2 ∧
      loadVal mem2 (BitVec.ofNat 64 (base.toNat + 8)) (.int .i64) = .bits .i64 val ∧
      mem2.allocs = mem1.allocs := by
  let addr : BitVec 64 := BitVec.ofNat 64 (base.toNat + 8)
  let mem2 : ByteMem := storeTypedVal mem1 addr (.int .i64) (.bits .i64 val)
  have hge := alloc_base_ge {} 16 8 true base mem1 halloc
  obtain ⟨_, hlt, _⟩ := allocAligned_inbounds {} 16 8 true base mem1 halloc
  have haddrNat : addr.toNat = base.toNat + 8 := by
    have h16 : Nat.max 16 1 = 16 := rfl
    rw [h16] at hlt
    show (BitVec.ofNat 64 (base.toNat + 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base.toNat + 8 < 2 ^ 64)]
  have hinb1 : mem1.inboundsInAlloc base.toNat (Int.ofNat base.toNat + 8) = true :=
    inbounds_of_alloc {} 16 8 true base mem1 halloc 8 (by decide)
  have hinb2 : mem1.inboundsInAlloc (base.toNat + 8) (Int.ofNat (base.toNat + 8) + Int.ofNat (0#64 : BitVec 64).toNat) = true := by
    have h := inbounds_ctor_second base mem1 halloc
    simpa using h
  have hacc1 : accessCheck mem1 addr 8 8 true = none := accessCheck_ctor base mem1 halloc true
  refine ⟨mem2, ?_, loadVal_storeTypedVal_i64 mem1 addr val, ?_⟩
  · have hentry : fnCtorSet.blocks.head! =
        { label := "entry", phis := [],
          body := [.getelementptr "3" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
              [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
            .zext "4" .i32 (.reg "1") .i64,
            .getelementptr "5" true (.int .i8) (.reg "3") [(.i64, .reg "4")] 0,
            .store false (.int .i64) (.reg "2") (.reg "5") 8 0],
          term := .ret none } := rfl
    rw [hentry]
    change execBlockBy (runCallWith coreRuntimeShimsMod 4) fnCtorSet (3 + 1)
        (bindReg (bindReg (bindReg { mem := mem1, globals := [] } "0" (.ptr base))
          "1" (.bits .i32 0#32)) "2" (.bits .i64 val))
        { label := "entry", phis := [],
          body := [.getelementptr "3" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
              [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
            .zext "4" .i32 (.reg "1") .i64,
            .getelementptr "5" true (.int .i8) (.reg "3") [(.i64, .reg "4")] 0,
            .store false (.int .i64) (.reg "2") (.reg "5") 8 0],
          term := .ret none } = _
    rw [execBlockBy]
    dsimp only
    rw [evalPhis_nil, commitPhis_nil]
    let s0 : ExecState := bindReg (bindReg (bindReg { mem := mem1, globals := [] } "0" (.ptr base))
      "1" (.bits .i32 0#32)) "2" (.bits .i64 val)
    let s1 : ExecState := bindReg s0 "3" (.ptr addr)
    let s2 : ExecState := bindReg s1 "4" (.bits .i64 ((0#32 : BitVec 32).zeroExtend 64))
    let s3 : ExecState := bindReg s2 "5" (.ptr addr)
    have hgep1 : stepInstrBy (runCallWith coreRuntimeShimsMod 4) s0
        (.getelementptr "3" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
          [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0) = .inr s1 := by
      have h := step_gep_base s0 "3" base rfl hinb1
      have haddrEq : BitVec.ofNat 64 (Int.ofNat base.toNat + 8).toNat = addr := by
        have hto : (Int.ofNat base.toNat + 8).toNat = base.toNat + 8 := by
          rw [Int.ofNat_eq_coe]; omega
        rw [hto]
      rw [haddrEq] at h
      exact h
    have hzext : stepInstrBy (runCallWith coreRuntimeShimsMod 4) s1
        (.zext "4" .i32 (.reg "1") .i64) = .inr s2 :=
      step_zext_i32_i64 (0#32 : BitVec 32) s1 "1" "4" rfl
    have hgep2 : stepInstrBy (runCallWith coreRuntimeShimsMod 4) s2
        (.getelementptr "5" true (.int .i8) (.reg "3") [(.i64, .reg "4")] 0) = .inr s3 := by
      have h0 : ((0#32 : BitVec 32).zeroExtend 64) = (0#64 : BitVec 64) := by decide
      have hinb2' : s2.mem.inboundsInAlloc addr.toNat
          (Int.ofNat addr.toNat + Int.ofNat (0#64 : BitVec 64).toNat) = true := by
        have hmem : s2.mem = mem1 := rfl
        rw [hmem, haddrNat]
        exact hinb2
      have hlookup4 : lookupReg s2 "4" = some (.bits .i64 0#64) := by
        have hh : lookupReg s2 "4" = some (.bits .i64 ((0#32 : BitVec 32).zeroExtend 64)) := rfl
        rw [h0] at hh
        exact hh
      have h := step_gep_i8_zero s2 "5" "3" "4" addr rfl hlookup4 hinb2'
      have hres2 : BitVec.ofNat 64 (addr.toNat + (0#64 : BitVec 64).toNat) = addr := by
        simp
      rw [hres2] at h
      exact h
    have hstore : stepInstrBy (runCallWith coreRuntimeShimsMod 4) s3
        (.store false (.int .i64) (.reg "2") (.reg "5") 8 0) =
        .inr { s3 with mem := mem2 } :=
      step_store_i64 s3 val addr rfl rfl hacc1
    have hinstr : execInstrsBy (runCallWith coreRuntimeShimsMod 4) s0
        [.getelementptr "3" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
            [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
          .zext "4" .i32 (.reg "1") .i64,
          .getelementptr "5" true (.int .i8) (.reg "3") [(.i64, .reg "4")] 0,
          .store false (.int .i64) (.reg "2") (.reg "5") 8 0] =
        .inr { s3 with mem := mem2 } := by
      refine (execInstrsBy_cons hgep1).trans ?_
      refine (execInstrsBy_cons hzext).trans ?_
      refine (execInstrsBy_cons hgep2).trans ?_
      refine (execInstrsBy_cons hstore).trans ?_
      rfl
    rw [hinstr]
  · show mem2.allocs = mem1.allocs
    unfold mem2 storeTypedVal
    exact writeBytesAt_allocs mem1 _ _

private theorem ctorGet_exec (val : BitVec 64) (base : BitVec 64) (mem1 mem2 : ByteMem)
    (halloc : ({} : ByteMem).allocAligned 16 8 true = some (base, mem1))
    (hallocs2 : mem2.allocs = mem1.allocs)
    (hload : loadVal mem2 (BitVec.ofNat 64 (base.toNat + 8)) (.int .i64) = .bits .i64 val) :
    execBlockBy (runCallWith coreRuntimeShimsMod 4) fnCtorGet 4
      (bindReg (bindReg { mem := mem2, globals := [] } "0" (.ptr base))
        "1" (.bits .i32 0#32)) fnCtorGet.blocks.head! =
      .returned (some (.bits .i64 val)) mem2 := by
  let addr : BitVec 64 := BitVec.ofNat 64 (base.toNat + 8)
  obtain ⟨_, hlt, _⟩ := allocAligned_inbounds {} 16 8 true base mem1 halloc
  have haddrNat : addr.toNat = base.toNat + 8 := by
    have h16 : Nat.max 16 1 = 16 := rfl
    rw [h16] at hlt
    show (BitVec.ofNat 64 (base.toNat + 8)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base.toNat + 8 < 2 ^ 64)]
  have hinb1 : mem2.inboundsInAlloc base.toNat (Int.ofNat base.toNat + 8) = true := by
    have h := inbounds_of_alloc {} 16 8 true base mem1 halloc 8 (by decide)
    unfold ByteMem.inboundsInAlloc at h ⊢
    rw [hallocs2]
    exact h
  have hinb2 : mem2.inboundsInAlloc (base.toNat + 8) (Int.ofNat (base.toNat + 8) + Int.ofNat (0#64 : BitVec 64).toNat) = true := by
    have h := inbounds_ctor_second base mem1 halloc
    have h2 : mem2.inboundsInAlloc (base.toNat + 8) (Int.ofNat (base.toNat + 8)) = true := by
      unfold ByteMem.inboundsInAlloc at h ⊢
      rw [hallocs2]
      exact h
    simpa using h2
  have hacc : accessCheck mem2 addr 8 8 false = none := by
    have h := accessCheck_ctor base mem1 halloc false
    unfold accessCheck at h ⊢
    have hallocEq : mem2.accessInAlloc addr.toNat 8 false = mem1.accessInAlloc addr.toNat 8 false := by
      unfold ByteMem.accessInAlloc ByteMem.findAlloc
      rw [hallocs2]
    rw [hallocEq]
    exact h
  have hentry : fnCtorGet.blocks.head! =
      { label := "entry", phis := [],
        body := [.getelementptr "2" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
            [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
          .zext "3" .i32 (.reg "1") .i64,
          .getelementptr "4" true (.int .i8) (.reg "2") [(.i64, .reg "3")] 0,
          .load "5" false (.int .i64) (.reg "4") 8 0],
        term := .ret (some (.int .i64, .reg "5")) } := rfl
  rw [hentry]
  let s0 : ExecState := bindReg (bindReg { mem := mem2, globals := [] } "0" (.ptr base)) "1" (.bits .i32 0#32)
  let s1 : ExecState := bindReg s0 "2" (.ptr addr)
  let s2 : ExecState := bindReg s1 "3" (.bits .i64 ((0#32 : BitVec 32).zeroExtend 64))
  let s3 : ExecState := bindReg s2 "4" (.ptr addr)
  let s4 : ExecState := bindReg s3 "5" (.bits .i64 val)
  have hgep1 : stepInstrBy (runCallWith coreRuntimeShimsMod 4) s0
      (.getelementptr "2" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
        [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0) = .inr s1 := by
    have h := step_gep_base s0 "2" base rfl hinb1
    have haddrEq : BitVec.ofNat 64 (Int.ofNat base.toNat + 8).toNat = addr := by
      have hto : (Int.ofNat base.toNat + 8).toNat = base.toNat + 8 := by
        rw [Int.ofNat_eq_coe]; omega
      rw [hto]
    rw [haddrEq] at h
    exact h
  have hzext : stepInstrBy (runCallWith coreRuntimeShimsMod 4) s1
      (.zext "3" .i32 (.reg "1") .i64) = .inr s2 :=
    step_zext_i32_i64 (0#32 : BitVec 32) s1 "1" "3" rfl
  have hgep2 : stepInstrBy (runCallWith coreRuntimeShimsMod 4) s2
      (.getelementptr "4" true (.int .i8) (.reg "2") [(.i64, .reg "3")] 0) = .inr s3 := by
    have h0 : ((0#32 : BitVec 32).zeroExtend 64) = (0#64 : BitVec 64) := by decide
    have hinb2' : s2.mem.inboundsInAlloc addr.toNat
        (Int.ofNat addr.toNat + Int.ofNat (0#64 : BitVec 64).toNat) = true := by
      have hmem : s2.mem = mem2 := rfl
      rw [hmem, haddrNat]
      exact hinb2
    have hlookup3 : lookupReg s2 "3" = some (.bits .i64 0#64) := by
      have hh : lookupReg s2 "3" = some (.bits .i64 ((0#32 : BitVec 32).zeroExtend 64)) := rfl
      rw [h0] at hh
      exact hh
    have h := step_gep_i8_zero s2 "4" "2" "3" addr rfl hlookup3 hinb2'
    have hres2 : BitVec.ofNat 64 (addr.toNat + (0#64 : BitVec 64).toNat) = addr := by simp
    rw [hres2] at h
    exact h
  have hloadStep : stepInstrBy (runCallWith coreRuntimeShimsMod 4) s3
      (.load "5" false (.int .i64) (.reg "4") 8 0) = .inr s4 :=
    step_load_i64 s3 val addr rfl hacc hload
  have hinstr : execInstrsBy (runCallWith coreRuntimeShimsMod 4) s0
      [.getelementptr "2" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
          [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
        .zext "3" .i32 (.reg "1") .i64,
        .getelementptr "4" true (.int .i8) (.reg "2") [(.i64, .reg "3")] 0,
        .load "5" false (.int .i64) (.reg "4") 8 0] = .inr s4 := by
    refine (execInstrsBy_cons hgep1).trans ?_
    refine (execInstrsBy_cons hzext).trans ?_
    refine (execInstrsBy_cons hgep2).trans ?_
    refine (execInstrsBy_cons hloadStep).trans ?_
    rfl
  exact execBlockBy_ret_gen (R := runCallWith coreRuntimeShimsMod 4) (fn := fnCtorGet) (fuel := 3)
    (st := s0) (label := "entry")
    (body := [.getelementptr "2" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)]) (.reg "0")
        [(.i64, .constInt .i64 0#64), (.i32, .constInt .i32 1#32)] 0,
      .zext "3" .i32 (.reg "1") .i64,
      .getelementptr "4" true (.int .i8) (.reg "2") [(.i64, .reg "3")] 0,
      .load "5" false (.int .i64) (.reg "4") 8 0])
    (ty := .int .i64) (op := .reg "5") (rv := .bits .i64 val) (st' := s4)
    hinstr (by
      show (List.lookup "5" s4.regs).getD LLVMVal.poison = .bits .i64 val
      rfl)

end Helpers

theorem rt_llvm_box_unbox_uint32_roundtrip :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnBox fnUnbox fnIsScalar,
        m.fns.find? (·.name == "lean_native_rt_box_uint32") = some fnBox ∧
        m.fns.find? (·.name == "lean_native_rt_unbox_uint32") = some fnUnbox ∧
        m.fns.find? (·.name == "lean_native_rt_is_scalar") = some fnIsScalar ∧
        ∀ (w : BitVec 32),
          let tagged := (w.zeroExtend 64 <<< 1) ||| 1#64
          execFn m fnBox [.bits .i32 w] 4 = .returned (some (.ptr tagged)) ∧
          execFn m fnUnbox [.ptr tagged] 4 = .returned (some (.bits .i32 w)) ∧
          execFn m fnIsScalar [.ptr tagged] 4 = .returned (some (.bits .i8 1#8)) := by
  intro m hm
  rw [shims_mod_parse] at hm
  injection hm with hm'
  subst hm'
  exact ⟨fnBox32, fnUnbox32, fnIsScalar, find_fnBox32, find_fnUnbox32, find_fnIsScalar,
    fun w => ⟨box32_exec w, unbox32_exec w, isScalar_exec w⟩⟩

theorem rt_llvm_is_exclusive_obj_tagged_scalar_safe :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnExcl,
        m.fns.find? (·.name == "lean_native_rt_is_exclusive_obj") = some fnExcl ∧
        ∀ (p : BitVec 64) (mem : ByteMem) (globals : List (GlobalSym × BitVec 64)),
          p &&& 1#64 = 1#64 →
          ∃ entry σ mem',
            fnExcl.blocks.head? = some entry ∧
            bindArgs { mem := mem, globals := globals } fnExcl.params [.ptr p] = some σ ∧
            execBlockBy (runCallWith m 8) fnExcl 8 σ entry =
              .returned (some (.bits .i8 0#8)) mem' ∧
            mem' = mem := by
  intro m hm
  rw [shims_mod_parse] at hm
  injection hm with hm'
  subst hm'
  refine ⟨fnExcl, find_fnExcl, fun p mem globals hp => ?_⟩
  refine ⟨fnExcl.blocks.head!, bindReg { mem := mem, globals := globals } "0" (.ptr p), mem,
    rfl, rfl, excl_exec_block p mem globals hp, rfl⟩

theorem rt_llvm_ctor_set_get_uint64_roundtrip :
    ∀ (m : LLVMModule), parseModule coreRuntimeShimsLL = some m →
      ∃ fnSet fnGet entrySet entryGet base mem1,
        m.fns.find? (·.name == "lean_native_rt_ctor_set_uint64") = some fnSet ∧
        m.fns.find? (·.name == "lean_native_rt_ctor_get_uint64") = some fnGet ∧
        fnSet.blocks.head? = some entrySet ∧
        fnGet.blocks.head? = some entryGet ∧
        ({} : ByteMem).allocAligned 16 8 true = some (base, mem1) ∧
        ∀ (val : BitVec 64),
          ∃ σSet σGet mem2,
            bindArgs { mem := mem1, globals := [] } fnSet.params
              [.ptr base, .bits .i32 0#32, .bits .i64 val] = some σSet ∧
            execBlockBy (runCallWith m 4) fnSet 4 σSet entrySet = .returned none mem2 ∧
            bindArgs { mem := mem2, globals := [] } fnGet.params
              [.ptr base, .bits .i32 0#32] = some σGet ∧
            execBlockBy (runCallWith m 4) fnGet 4 σGet entryGet =
              .returned (some (.bits .i64 val)) mem2 := by
  intro m hm
  rw [shims_mod_parse] at hm
  injection hm with hm'
  subst hm'
  have hne : ({} : ByteMem).allocAligned 16 8 true ≠ none := by decide
  obtain ⟨⟨base, mem1⟩, halloc'⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨fnCtorSet, fnCtorGet, fnCtorSet.blocks.head!, fnCtorGet.blocks.head!, base, mem1,
    find_fnCtorSet, find_fnCtorGet, rfl, rfl, halloc', fun val => ?_⟩
  obtain ⟨mem2, hset, hload, hallocs2⟩ := ctorSet_exec val base mem1 halloc'
  refine ⟨bindReg (bindReg (bindReg { mem := mem1, globals := [] } "0" (.ptr base))
      "1" (.bits .i32 0#32)) "2" (.bits .i64 val),
    bindReg (bindReg { mem := mem2, globals := [] } "0" (.ptr base)) "1" (.bits .i32 0#32),
    mem2, rfl, ?_, rfl, ?_⟩
  · -- entrySet is head!; head? = some head! by rfl, and blocks.head! execution
    have h1 : fnCtorSet.blocks.head! = fnCtorSet.blocks.head! := rfl
    exact hset
  · exact ctorGet_exec val base mem1 mem2 halloc' hallocs2 hload

theorem rt_llvm_is_exclusive_unmasked_mutant_refuted :
    ¬ (∀ (p : BitVec 64),
        p &&& 1#64 = 1#64 →
        execFn unmaskedExclusiveMutantMod unmaskedExclusiveMutantFn [.ptr p] 8 =
          .returned (some (.bits .i8 0#8))) := by
  intro h
  have h1 := h 1#64 (by decide)
  have hub : execFn unmaskedExclusiveMutantMod unmaskedExclusiveMutantFn [.ptr 1#64] 8 =
      .ub "misaligned load" := by decide +kernel
  rw [hub] at h1
  cases h1

end LeanNative.Proofs.Continuity
