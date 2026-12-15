set_option autoImplicit false

namespace Arena

private theorem previous {count : USize} (more : count ≠ 0) :
    (count - 1).toNat < count.toNat := by
  have nz : count.toNat ≠ 0 := fun eq => more (USize.toNat_inj.mp eq)
  have pos : 1 ≤ count := USize.le_iff_toNat_le.mpr (by rw [USize.toNat_one]; omega)
  rw [USize.toNat_sub_of_le _ _ pos, USize.toNat_one]
  omega

private theorem inside {arena : ByteArray} {offset count : USize}
    (size : arena.size = 65536) (bound : offset.toNat + count.toNat ≤ arena.size)
    (more : count ≠ 0) : (offset + (count - 1)).toNat < arena.size := by
  have smaller := previous more
  have width : 2^32 ≤ 2^System.Platform.numBits := USize.le_size
  rw [USize.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sameSize (arena : ByteArray) (index : USize) (value : UInt8) (valid) :
    (arena.uset index value valid).size = arena.size := by
  cases arena
  exact Array.size_uset valid

def copy (arena : ByteArray) (dst src count : USize) (size : arena.size = 65536)
    (hd : dst.toNat + count.toNat ≤ arena.size) (hs : src.toNat + count.toNat ≤ arena.size) : ByteArray :=
  if more : count = 0 then arena else
    let index := count - 1
    let value := arena.uget (src + index) (inside size hs more)
    let next := arena.uset (dst + index) value (inside size hd more)
    have same : next.size = arena.size := sameSize ..
    have smaller := previous more
    copy next dst src index (same.trans size) (by unfold index; omega) (by unfold index; omega)
termination_by count.toNat
decreasing_by exact previous more

def xorBytes (arena : ByteArray) (dst src count : USize) (size : arena.size = 65536)
    (hd : dst.toNat + count.toNat ≤ arena.size) (hs : src.toNat + count.toNat ≤ arena.size) : ByteArray :=
  if more : count = 0 then arena else
    let index := count - 1
    let value := arena.uget (src + index) (inside size hs more) ^^^
      arena.uget (dst + index) (inside size hd more)
    let next := arena.uset (dst + index) value (inside size hd more)
    have same : next.size = arena.size := sameSize ..
    have smaller := previous more
    xorBytes next dst src index (same.trans size) (by unfold index; omega) (by unfold index; omega)
termination_by count.toNat
decreasing_by exact previous more

end Arena
