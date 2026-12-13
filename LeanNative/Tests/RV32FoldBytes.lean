namespace LeanNative.RV32FoldBytes

private theorem previous {count : UInt32} (nonzero : count ≠ 0) :
    (count - 1).toNat < count.toNat := by
  have nz : count.toNat ≠ 0 := fun eq => nonzero (UInt32.toNat_inj.mp eq)
  have positive : 1 ≤ count := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ count.toNat; omega)
  rw [UInt32.toNat_sub_of_le _ _ positive]
  change count.toNat - 1 < count.toNat
  omega

def sumBytes (acc count : UInt32) (src : @& ByteArray) (fits : count.toNat ≤ src.size) : UInt32 :=
  if more : count = 0 then acc else
    let index := count - 1
    have inside : index.toNat < src.size := Nat.lt_of_lt_of_le (previous more) fits
    sumBytes (acc + (src.get index.toNat inside).toUInt32) index src (Nat.le_of_lt inside)
termination_by count.toNat
decreasing_by exact previous more

def xorBytes (acc count : UInt32) (src : @& ByteArray) (fits : count.toNat ≤ src.size) : UInt32 :=
  if more : count = 0 then acc else
    let index := count - 1
    have inside : index.toNat < src.size := Nat.lt_of_lt_of_le (previous more) fits
    xorBytes (acc ^^^ (src.get index.toNat inside).toUInt32) index src (Nat.le_of_lt inside)
termination_by count.toNat
decreasing_by exact previous more

def mulBytes (acc count : UInt32) (src : @& ByteArray) (fits : count.toNat ≤ src.size) : UInt32 :=
  if more : count = 0 then acc else
    let index := count - 1
    have inside : index.toNat < src.size := Nat.lt_of_lt_of_le (previous more) fits
    mulBytes (acc * (src.get index.toNat inside).toUInt32) index src (Nat.le_of_lt inside)
termination_by count.toNat
decreasing_by exact previous more

def commutedSum (acc count : UInt32) (src : @& ByteArray) (fits : count.toNat ≤ src.size) : UInt32 :=
  if more : count = 0 then acc else
    let index := count - 1
    have inside : index.toNat < src.size := Nat.lt_of_lt_of_le (previous more) fits
    commutedSum ((src.get index.toNat inside).toUInt32 + acc) index src (Nat.le_of_lt inside)
termination_by count.toNat
decreasing_by exact previous more

end LeanNative.RV32FoldBytes
