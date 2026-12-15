namespace LeanNative.RV32Checksum

def checksumOne (src : ByteArray) (hs : 0 < src.size) : UInt32 :=
  (src.get 0 hs).toUInt32

def checksumTwo (src : ByteArray) (hs : 1 < src.size) : UInt32 :=
  (src.get 0 (by omega)).toUInt32 ^^^
  (src.get 1 hs).toUInt32

def checksumFour (src : ByteArray) (hs : 3 < src.size) : UInt32 :=
  (src.get 0 (by omega)).toUInt32 ^^^
  (src.get 1 (by omega)).toUInt32 ^^^
  (src.get 2 (by omega)).toUInt32 ^^^
  (src.get 3 hs).toUInt32

def checksumEight (src : ByteArray) (hs : 7 < src.size) : UInt32 :=
  (src.get 0 (by omega)).toUInt32 ^^^
  (src.get 1 (by omega)).toUInt32 ^^^
  (src.get 2 (by omega)).toUInt32 ^^^
  (src.get 3 (by omega)).toUInt32 ^^^
  (src.get 4 (by omega)).toUInt32 ^^^
  (src.get 5 (by omega)).toUInt32 ^^^
  (src.get 6 (by omega)).toUInt32 ^^^
  (src.get 7 hs).toUInt32

def balanced (src : ByteArray) (hs : 3 < src.size) : UInt32 :=
  ((src.get 0 (by omega)).toUInt32 ^^^ (src.get 1 (by omega)).toUInt32) ^^^
  ((src.get 2 (by omega)).toUInt32 ^^^ (src.get 3 hs).toUInt32)

def reversed (src : ByteArray) (hs : 7 < src.size) : UInt32 :=
  (src.get 7 hs).toUInt32 ^^^ (src.get 6 (by omega)).toUInt32 ^^^
  (src.get 5 (by omega)).toUInt32 ^^^ (src.get 4 (by omega)).toUInt32 ^^^
  (src.get 3 (by omega)).toUInt32 ^^^ (src.get 2 (by omega)).toUInt32 ^^^
  (src.get 1 (by omega)).toUInt32 ^^^ (src.get 0 (by omega)).toUInt32

def shuffled (src : ByteArray) (hs : 7 < src.size) : UInt32 :=
  (((src.get 5 (by omega)).toUInt32 ^^^ (src.get 2 (by omega)).toUInt32) ^^^
   ((src.get 7 hs).toUInt32 ^^^ (src.get 0 (by omega)).toUInt32)) ^^^
  (((src.get 3 (by omega)).toUInt32 ^^^ (src.get 6 (by omega)).toUInt32) ^^^
   ((src.get 1 (by omega)).toUInt32 ^^^ (src.get 4 (by omega)).toUInt32))

end LeanNative.RV32Checksum
