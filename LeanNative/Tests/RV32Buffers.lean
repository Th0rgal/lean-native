namespace LeanNative.RV32Buffers

def copyOne (dst src : ByteArray) (hd : 0 < dst.size) (hs : 0 < src.size) : ByteArray :=
  dst.set 0 (src.get 0 hs) hd

def copyTwo (dst src : ByteArray) (hd : 1 < dst.size) (hs : 1 < src.size) : ByteArray :=
  let next := dst.set 0 (src.get 0 (by omega)) (by omega)
  next.set 1 (src.get 1 hs) (by
    change 1 < next.data.size
    unfold next
    rw [ByteArray.data_set, Array.size_set]
    exact hd)

def copyFour (dst src : ByteArray) (hd : 3 < dst.size) (hs : 3 < src.size) : ByteArray :=
  let first := dst.set 0 (src.get 0 (by omega)) (by omega)
  let second := first.set 1 (src.get 1 (by omega)) (by
    change 1 < first.data.size
    simp only [first, ByteArray.data_set, Array.size_set]
    exact Nat.lt_trans (by decide : 1 < 3) hd)
  let third := second.set 2 (src.get 2 (by omega)) (by
    change 2 < second.data.size
    simp only [second, first, ByteArray.data_set, Array.size_set]
    exact Nat.lt_trans (by decide : 2 < 3) hd)
  third.set 3 (src.get 3 hs) (by
    change 3 < third.data.size
    simp only [third, second, first, ByteArray.data_set, Array.size_set]
    exact hd)

end LeanNative.RV32Buffers
