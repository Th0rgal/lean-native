namespace LeanNative.RV32Xor

def xorOne (dst src : ByteArray) (hd : 0 < dst.size) (hs : 0 < src.size) : ByteArray :=
  dst.set 0 (dst.get 0 hd ^^^ src.get 0 hs) hd

def xorTwo (dst src : ByteArray) (hd : 1 < dst.size) (hs : 1 < src.size) : ByteArray :=
  let dst1 := dst.set 0 (dst.get 0 (by omega) ^^^ src.get 0 (by omega)) (by omega)
  have h1 : 1 < dst1.size := by
    simp only [dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 1) hd
  dst1.set 1 (dst1.get 1 h1 ^^^ src.get 1 hs) h1

def xorFour (dst src : ByteArray) (hd : 3 < dst.size) (hs : 3 < src.size) : ByteArray :=
  let dst1 := dst.set 0 (dst.get 0 (by omega) ^^^ src.get 0 (by omega)) (by omega)
  have h1 : 1 < dst1.size := by
    simp only [dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 3) hd
  let dst2 := dst1.set 1 (dst1.get 1 h1 ^^^ src.get 1 (by omega)) h1
  have h2 : 2 < dst2.size := by
    simp only [dst2, dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 2 ≤ 3) hd
  let dst3 := dst2.set 2 (dst2.get 2 h2 ^^^ src.get 2 (by omega)) h2
  have h3 : 3 < dst3.size := by
    simp only [dst3, dst2, dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 3 ≤ 3) hd
  dst3.set 3 (dst3.get 3 h3 ^^^ src.get 3 hs) h3

def xorEight (dst src : ByteArray) (hd : 7 < dst.size) (hs : 7 < src.size) : ByteArray :=
  let dst1 := dst.set 0 (dst.get 0 (by omega) ^^^ src.get 0 (by omega)) (by omega)
  have h1 : 1 < dst1.size := by
    simp only [dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 7) hd
  let dst2 := dst1.set 1 (dst1.get 1 h1 ^^^ src.get 1 (by omega)) h1
  have h2 : 2 < dst2.size := by
    simp only [dst2, dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 2 ≤ 7) hd
  let dst3 := dst2.set 2 (dst2.get 2 h2 ^^^ src.get 2 (by omega)) h2
  have h3 : 3 < dst3.size := by
    simp only [dst3, dst2, dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 3 ≤ 7) hd
  let dst4 := dst3.set 3 (dst3.get 3 h3 ^^^ src.get 3 (by omega)) h3
  have h4 : 4 < dst4.size := by
    simp only [dst4, dst3, dst2, dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 4 ≤ 7) hd
  let dst5 := dst4.set 4 (dst4.get 4 h4 ^^^ src.get 4 (by omega)) h4
  have h5 : 5 < dst5.size := by
    simp only [dst5, dst4, dst3, dst2, dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 5 ≤ 7) hd
  let dst6 := dst5.set 5 (dst5.get 5 h5 ^^^ src.get 5 (by omega)) h5
  have h6 : 6 < dst6.size := by
    simp only [dst6, dst5, dst4, dst3, dst2, dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 6 ≤ 7) hd
  let dst7 := dst6.set 6 (dst6.get 6 h6 ^^^ src.get 6 (by omega)) h6
  have h7 : 7 < dst7.size := by
    simp only [dst7, dst6, dst5, dst4, dst3, dst2, dst1, ByteArray.size, ByteArray.data_set, Array.size_set]
    exact Nat.lt_of_le_of_lt (by decide : 7 ≤ 7) hd
  dst7.set 7 (dst7.get 7 h7 ^^^ src.get 7 hs) h7

end LeanNative.RV32Xor
