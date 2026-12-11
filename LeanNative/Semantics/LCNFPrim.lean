import LeanNative.Semantics.HeapAndPrim

/-!
# Scalar primitives of the impure LCNF semantics (`LeanNative.Semantics.LCNFPrim`)

`lcnfScalarFap f args` is the value of the impure LCNF application `fap f args` when `f` is one of
Lean's fixed-width scalar intrinsics (`UInt64.add`, `UInt32.decLt`, `UInt8.toUInt64`, ...).

Each case is defined from Lean's own core operations on `UInt8`/`UInt16`/`UInt32`/`UInt64`
(`+`, `/`, `%`, `<<<`, `decide (a < b)`, `toUInt64`, ...), never from `evalPrimOp`, so the LCNF
semantics does not restate `LCNFIngest`. Agreement with the ingest image is a separate theorem
(`LeanNative.Proofs.Ingest.PrimAgree`).

Runtime representation (Lean 4.36 `lean.h`, 64-bit target):
- A `uintN` value is a `uintN_t`, stored here in the low `N` bits of a 64-bit `Val.word`.
- `Bool` and `Decidable` results are `uint8_t` `0`/`1` (`lean_uint64_dec_lt` returns `uint8_t`),
  so a comparison yields `.word .i8 0/1` (`Bool.toUInt8`).
- `USize` is `size_t`. lean-native targets 64-bit platforms only (`ScalarTy.usize.bits = 64`), where
  `USize` arithmetic is `UInt64` arithmetic; the `USize.*` intrinsics are therefore read through
  `UInt64` (this is part of the trusted fidelity of the LCNF model to Lean's runtime, see the
  Track C Spec Brief §5).
-/

namespace LeanNative.Semantics.LCNFImpure

open LeanNative.IR
open LeanNative.Semantics

/-! ## Reading and writing runtime scalars -/

def rdU8 : Val → Option UInt8
  | .word .i8 b => some (UInt8.ofBitVec (b.setWidth 8))
  | _ => none

def rdU16 : Val → Option UInt16
  | .word .i16 b => some (UInt16.ofBitVec (b.setWidth 16))
  | _ => none

def rdU32 : Val → Option UInt32
  | .word .i32 b => some (UInt32.ofBitVec (b.setWidth 32))
  | _ => none

def rdU64 : Val → Option UInt64
  | .word .i64 b => some (UInt64.ofBitVec b)
  | _ => none

/-- `size_t` on the 64-bit target. -/
def rdUSize : Val → Option UInt64
  | .word .usize b => some (UInt64.ofBitVec b)
  | _ => none

def wrU8 (x : UInt8) : Val := .word .i8 (x.toBitVec.setWidth 64)
def wrU16 (x : UInt16) : Val := .word .i16 (x.toBitVec.setWidth 64)
def wrU32 (x : UInt32) : Val := .word .i32 (x.toBitVec.setWidth 64)
def wrU64 (x : UInt64) : Val := .word .i64 x.toBitVec
def wrUSize (x : UInt64) : Val := .word .usize x.toBitVec

/-- `Bool`/`Decidable` as `uint8_t` `0`/`1`. -/
def wrBool (b : Bool) : Val := wrU8 b.toUInt8

/-- Apply a binary runtime function to exactly two arguments of the expected scalar type. -/
def lcBin {α β : Type} (rd : Val → Option α) (wr : β → Val) (g : α → α → β) : List Val → Option Val
  | [a, b] =>
    match rd a, rd b with
    | some x, some y => some (wr (g x y))
    | _, _ => none
  | _ => none

/-- Apply a unary runtime function to exactly one argument of the expected scalar type. -/
def lcUn {α β : Type} (rd : Val → Option α) (wr : β → Val) (g : α → β) : List Val → Option Val
  | [a] =>
    match rd a with
    | some x => some (wr (g x))
    | none => none
  | _ => none

/-! ## The intrinsic table -/

/-- Value of `fap f args` for Lean's fixed-width scalar intrinsics; `none` for any other `f` or for
    ill-typed arguments. Division by zero gives `0` and `x % 0 = x` (Lean's `UIntN.div`/`mod`);
    shift amounts are taken modulo the width (Lean's `UIntN.shiftLeft`/`shiftRight`). -/
def lcnfScalarFap (f : Lean.Name) (args : List Val) : Option Val :=
  -- UInt64
  if f == ``UInt64.add then lcBin rdU64 wrU64 (· + ·) args
  else if f == ``UInt64.sub then lcBin rdU64 wrU64 (· - ·) args
  else if f == ``UInt64.mul then lcBin rdU64 wrU64 (· * ·) args
  else if f == ``UInt64.div then lcBin rdU64 wrU64 (· / ·) args
  else if f == ``UInt64.mod then lcBin rdU64 wrU64 (· % ·) args
  else if f == ``UInt64.land then lcBin rdU64 wrU64 (· &&& ·) args
  else if f == ``UInt64.lor then lcBin rdU64 wrU64 (· ||| ·) args
  else if f == ``UInt64.xor then lcBin rdU64 wrU64 (· ^^^ ·) args
  else if f == ``UInt64.shiftLeft then lcBin rdU64 wrU64 (· <<< ·) args
  else if f == ``UInt64.shiftRight then lcBin rdU64 wrU64 (· >>> ·) args
  else if f == ``UInt64.complement then lcUn rdU64 wrU64 (~~~ ·) args
  else if f == ``UInt64.decEq then lcBin rdU64 wrBool (fun a b => decide (a = b)) args
  else if f == ``UInt64.decLt then lcBin rdU64 wrBool (fun a b => decide (a < b)) args
  else if f == ``UInt64.decLe then lcBin rdU64 wrBool (fun a b => decide (a ≤ b)) args
  -- UInt32
  else if f == ``UInt32.add then lcBin rdU32 wrU32 (· + ·) args
  else if f == ``UInt32.sub then lcBin rdU32 wrU32 (· - ·) args
  else if f == ``UInt32.mul then lcBin rdU32 wrU32 (· * ·) args
  else if f == ``UInt32.div then lcBin rdU32 wrU32 (· / ·) args
  else if f == ``UInt32.mod then lcBin rdU32 wrU32 (· % ·) args
  else if f == ``UInt32.land then lcBin rdU32 wrU32 (· &&& ·) args
  else if f == ``UInt32.lor then lcBin rdU32 wrU32 (· ||| ·) args
  else if f == ``UInt32.xor then lcBin rdU32 wrU32 (· ^^^ ·) args
  else if f == ``UInt32.shiftLeft then lcBin rdU32 wrU32 (· <<< ·) args
  else if f == ``UInt32.shiftRight then lcBin rdU32 wrU32 (· >>> ·) args
  else if f == ``UInt32.decEq then lcBin rdU32 wrBool (fun a b => decide (a = b)) args
  else if f == ``UInt32.decLt then lcBin rdU32 wrBool (fun a b => decide (a < b)) args
  else if f == ``UInt32.decLe then lcBin rdU32 wrBool (fun a b => decide (a ≤ b)) args
  -- UInt16
  else if f == ``UInt16.add then lcBin rdU16 wrU16 (· + ·) args
  else if f == ``UInt16.sub then lcBin rdU16 wrU16 (· - ·) args
  else if f == ``UInt16.mul then lcBin rdU16 wrU16 (· * ·) args
  else if f == ``UInt16.land then lcBin rdU16 wrU16 (· &&& ·) args
  else if f == ``UInt16.lor then lcBin rdU16 wrU16 (· ||| ·) args
  else if f == ``UInt16.xor then lcBin rdU16 wrU16 (· ^^^ ·) args
  else if f == ``UInt16.decEq then lcBin rdU16 wrBool (fun a b => decide (a = b)) args
  else if f == ``UInt16.decLt then lcBin rdU16 wrBool (fun a b => decide (a < b)) args
  else if f == ``UInt16.decLe then lcBin rdU16 wrBool (fun a b => decide (a ≤ b)) args
  -- UInt8
  else if f == ``UInt8.add then lcBin rdU8 wrU8 (· + ·) args
  else if f == ``UInt8.sub then lcBin rdU8 wrU8 (· - ·) args
  else if f == ``UInt8.mul then lcBin rdU8 wrU8 (· * ·) args
  else if f == ``UInt8.land then lcBin rdU8 wrU8 (· &&& ·) args
  else if f == ``UInt8.lor then lcBin rdU8 wrU8 (· ||| ·) args
  else if f == ``UInt8.xor then lcBin rdU8 wrU8 (· ^^^ ·) args
  else if f == ``UInt8.decEq then lcBin rdU8 wrBool (fun a b => decide (a = b)) args
  else if f == ``UInt8.decLt then lcBin rdU8 wrBool (fun a b => decide (a < b)) args
  else if f == ``UInt8.decLe then lcBin rdU8 wrBool (fun a b => decide (a ≤ b)) args
  -- USize (64-bit target)
  else if f == ``USize.add then lcBin rdUSize wrUSize (· + ·) args
  else if f == ``USize.sub then lcBin rdUSize wrUSize (· - ·) args
  else if f == ``USize.mul then lcBin rdUSize wrUSize (· * ·) args
  else if f == ``USize.div then lcBin rdUSize wrUSize (· / ·) args
  else if f == ``USize.mod then lcBin rdUSize wrUSize (· % ·) args
  else if f == ``USize.land then lcBin rdUSize wrUSize (· &&& ·) args
  else if f == ``USize.lor then lcBin rdUSize wrUSize (· ||| ·) args
  else if f == ``USize.xor then lcBin rdUSize wrUSize (· ^^^ ·) args
  else if f == ``USize.shiftLeft then lcBin rdUSize wrUSize (· <<< ·) args
  else if f == ``USize.shiftRight then lcBin rdUSize wrUSize (· >>> ·) args
  else if f == ``USize.decEq then lcBin rdUSize wrBool (fun a b => decide (a = b)) args
  else if f == ``USize.decLt then lcBin rdUSize wrBool (fun a b => decide (a < b)) args
  else if f == ``USize.decLe then lcBin rdUSize wrBool (fun a b => decide (a ≤ b)) args
  -- Conversions
  else if f == ``UInt8.toUInt64 then lcUn rdU8 wrU64 UInt8.toUInt64 args
  else if f == ``UInt16.toUInt64 then lcUn rdU16 wrU64 UInt16.toUInt64 args
  else if f == ``UInt32.toUInt64 then lcUn rdU32 wrU64 UInt32.toUInt64 args
  else if f == ``USize.toUInt64 then lcUn rdUSize wrU64 id args
  else if f == ``UInt64.toUSize then lcUn rdU64 wrUSize id args
  else if f == ``UInt64.toUInt32 then lcUn rdU64 wrU32 UInt64.toUInt32 args
  else if f == ``UInt64.toUInt16 then lcUn rdU64 wrU16 UInt64.toUInt16 args
  else if f == ``UInt64.toUInt8 then lcUn rdU64 wrU8 UInt64.toUInt8 args
  else if f == ``UInt32.toUInt8 then lcUn rdU32 wrU8 UInt32.toUInt8 args
  else none

/-! ## Positive witness and refuted mutant -/

/-- `UInt64.sub 5 7` wraps to `2^64 - 2`, from Lean's own `UInt64` subtraction. -/
theorem lcnfScalarFap_u64_sub_wraps :
    lcnfScalarFap ``UInt64.sub [.word .i64 5#64, .word .i64 7#64] = some (.word .i64 (-2#64)) := by
  decide

/-- Mutant: reading `UInt64.sub` as addition would give `12`, which the table refutes. -/
theorem lcnfScalarFap_u64_sub_not_add :
    lcnfScalarFap ``UInt64.sub [.word .i64 5#64, .word .i64 7#64] ≠ some (.word .i64 12#64) := by
  decide

/-- `UInt32.decLt 3 4` is the `uint8_t` `1`. -/
theorem lcnfScalarFap_u32_decLt :
    lcnfScalarFap ``UInt32.decLt [.word .i32 3#64, .word .i32 4#64] = some (.word .i8 1#64) := by
  decide

/-- `UInt8.add 200 100` wraps modulo `2^8`. -/
theorem lcnfScalarFap_u8_add_wraps :
    lcnfScalarFap ``UInt8.add [.word .i8 200#64, .word .i8 100#64] = some (.word .i8 44#64) := by
  decide

/-- Division by zero is `0`, and `x % 0 = x`. -/
theorem lcnfScalarFap_u64_div_zero :
    lcnfScalarFap ``UInt64.div [.word .i64 9#64, .word .i64 0#64] = some (.word .i64 0#64) ∧
    lcnfScalarFap ``UInt64.mod [.word .i64 9#64, .word .i64 0#64] = some (.word .i64 9#64) := by
  decide

/-- Shift amounts are taken modulo the width: `1 <<< 65 = 2` on `UInt64`. -/
theorem lcnfScalarFap_u64_shl_mod :
    lcnfScalarFap ``UInt64.shiftLeft [.word .i64 1#64, .word .i64 65#64] = some (.word .i64 2#64) := by
  decide

/-- Ill-typed arguments are stuck. -/
theorem lcnfScalarFap_illtyped :
    lcnfScalarFap ``UInt64.add [.word .i32 1#64, .word .i64 1#64] = none := by
  decide

end LeanNative.Semantics.LCNFImpure
