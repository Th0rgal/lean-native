import LeanNative.Semantics.RV32ArenaSource
import LeanNative.Semantics.RV32ArenaSplice
import LeanNative.Semantics.RV32WriteSource

set_option autoImplicit false

namespace LeanNative.RV32PairSource

open RV32Memory RV32CopyRange RV32Buffers RV32WriteLoop RV32ArenaViews

abbrev Kernel (extent : Nat) := (arena : ByteArray) → (dst src count : USize) →
  arena.size = extent → dst.toNat + count.toNat ≤ arena.size →
  src.toNat + count.toNat ≤ arena.size → ByteArray

def updateByte (isXor : Bool) (arena : ByteArray) (dst src index : USize)
    (hd : (dst + index).toNat < arena.size) (hs : (src + index).toNat < arena.size) : ByteArray :=
  arena.uset (dst + index) (combine isXor (arena.uget (src + index) hs)
    (arena.uget (dst + index) hd)) hd

theorem update_size {isXor arena dst src index hd hs} :
    (updateByte isXor arena dst src index hd hs).size = arena.size := by
  cases arena
  exact Array.size_uset hd

variable {extent : Nat} {fn : Kernel extent} {isXor : Bool}

def Recurrence (fn : Kernel extent) (isXor : Bool) : Prop :=
  (∀ arena dst src size hd hs, fn arena dst src 0 size hd hs = arena) ∧
  ∀ arena dst src count size hd hs, count ≠ 0 →
    ∀ insideD insideS nextSize nextD nextS,
    fn arena dst src count size hd hs = fn
      (updateByte isXor arena dst src (count - 1) insideD insideS) dst src (count - 1) nextSize nextD nextS

private theorem step {arena : ByteArray} {data : Bytes} {base : UInt32}
    (initial : Represents data base arena) (dst src index : USize)
    (hd : dst.toNat + index.toNat < arena.size) (hs : src.toNat + index.toNat < arena.size)
    (insideD insideS) :
    Represents (storeByte isXor data (addr base dst.toNat) (addr base src.toNat) index.toNat)
      base (updateByte isXor arena dst src index insideD insideS) := by
  have fits := initial.fits
  have width : 2^32 ≤ 2^System.Platform.numBits := USize.le_size
  have dstEq : (dst + index).toNat = dst.toNat + index.toNat := by
    rw [USize.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have srcEq : (src + index).toNat = src.toNat + index.toNat := by
    rw [USize.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have load (pos : USize) (inside : pos.toNat < arena.size) :
      data (addr base pos.toNat) = arena.uget pos inside := by
    have byte := initial.byte pos.toNat inside
    rw [Array.getElem?_eq_getElem (show pos.toNat < arena.data.size from inside)] at byte
    exact (Option.some.inj byte).symm
  rw [storeByte, addr_offset, addr_offset, ← dstEq, ← srcEq, load _ insideD, load _ insideS]
  exact (RV32ArenaGuard.put_set initial _ _ insideD).1

theorem Recurrence.represents (spec : Recurrence fn isXor) {data : Bytes} {base : UInt32}
    {arena : ByteArray} (initial : Represents data base arena) (dst src count : USize) (size hd hs) :
    Represents (stores isXor (addr base dst.toNat) (addr base src.toNat) count.toNat data)
      base (fn arena dst src count size hd hs) := by
  generalize lengthEq : count.toNat = length
  induction length generalizing count data arena with
  | zero =>
    have zero : count = 0 := USize.toNat_inj.mp lengthEq
    subst count
    rw [spec.1]; exact initial
  | succ length ih =>
    have positive : 1 ≤ count := USize.le_iff_toNat_le.mpr (by rw [USize.toNat_one]; omega)
    have nz : count ≠ 0 := by intro eq; rw [eq, USize.toNat_zero] at lengthEq; omega
    have prev : (count - 1).toNat = length := by
      rw [USize.toNat_sub_of_le _ _ positive, USize.toNat_one]; omega
    have insideD : (dst + (count - 1)).toNat < arena.size := by
      rw [USize.toNat_add]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
    have insideS : (src + (count - 1)).toNat < arena.size := by
      rw [USize.toNat_add]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
    have next := step (isXor := isXor) initial dst src (count - 1) (by omega) (by omega) insideD insideS
    rw [prev] at next
    rw [stores, spec.2 _ _ _ _ _ _ _ nz insideD insideS (update_size.trans size)
      (by rw [update_size]; omega) (by rw [update_size]; omega)]
    exact ih next _ _ _ _ prev

end LeanNative.RV32PairSource
