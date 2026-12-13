namespace LeanNative.RV32WriteLoop

private theorem previous {count : UInt32} (nonzero : count ≠ 0) :
    (count - 1).toNat < count.toNat := by
  have nz : count.toNat ≠ 0 := fun eq => nonzero (UInt32.toNat_inj.mp eq)
  have positive : 1 ≤ count := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ count.toNat; omega)
  rw [UInt32.toNat_sub_of_le _ _ positive]
  change count.toNat - 1 < count.toNat
  omega

def copyBytes (dst : ByteArray) (count : UInt32) (src : @& ByteArray)
    (hd : count.toNat ≤ dst.size) (hs : count.toNat ≤ src.size) : ByteArray :=
  if more : count = 0 then dst else
    let index := count - 1
    have d : index.toNat < dst.size := Nat.lt_of_lt_of_le (previous more) hd
    have s : index.toNat < src.size := Nat.lt_of_lt_of_le (previous more) hs
    let next := dst.set index.toNat (src.get index.toNat s) d
    copyBytes next index src (by
      simp only [next, ByteArray.size, ByteArray.data_set, Array.size_set]
      exact Nat.le_of_lt d) (Nat.le_of_lt s)
termination_by count.toNat
decreasing_by exact previous more

def xorBytes (dst : ByteArray) (count : UInt32) (src : @& ByteArray)
    (hd : count.toNat ≤ dst.size) (hs : count.toNat ≤ src.size) : ByteArray :=
  if more : count = 0 then dst else
    let index := count - 1
    have d : index.toNat < dst.size := Nat.lt_of_lt_of_le (previous more) hd
    have s : index.toNat < src.size := Nat.lt_of_lt_of_le (previous more) hs
    let next := dst.set index.toNat (src.get index.toNat s ^^^ dst.get index.toNat d) d
    xorBytes next index src (by
      simp only [next, ByteArray.size, ByteArray.data_set, Array.size_set]
      exact Nat.le_of_lt d) (Nat.le_of_lt s)
termination_by count.toNat
decreasing_by exact previous more

def xorBytesComm (dst : ByteArray) (count : UInt32) (src : @& ByteArray)
    (hd : count.toNat ≤ dst.size) (hs : count.toNat ≤ src.size) : ByteArray :=
  if more : count = 0 then dst else
    let index := count - 1
    have d : index.toNat < dst.size := Nat.lt_of_lt_of_le (previous more) hd
    have s : index.toNat < src.size := Nat.lt_of_lt_of_le (previous more) hs
    let source := src.get index.toNat s
    let next := dst.set index.toNat (dst.get index.toNat d ^^^ source) d
    xorBytesComm next index src (by
      simp only [next, ByteArray.size, ByteArray.data_set, Array.size_set]
      exact Nat.le_of_lt d) (Nat.le_of_lt s)
termination_by count.toNat
decreasing_by exact previous more

end LeanNative.RV32WriteLoop
