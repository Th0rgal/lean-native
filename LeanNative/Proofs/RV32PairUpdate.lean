import LeanNative.Semantics.RV32PairUpdate

namespace LeanNative.RV32PairUpdate

def relocatedBytes : List UInt8 :=
  [0x93, 0x04, 0x18, 0x00,
   0xd5, 0xdc,
   0x63, 0xf7, 0xc6, 0x00,
   0xe3, 0x1b, 0xc7, 0xfa,
   0x63, 0x87, 0xf4, 0x00,
   0x7d, 0xb7,
   0xe3, 0x96, 0xe4, 0xfa,
   0xe3, 0x94, 0xd7, 0xfa]

theorem accepts_relocated : check 0x2040 relocatedBytes 0x2000 = true := by decide +kernel

theorem rejects_wrong_target : check 0x2040 relocatedBytes 0x2002 = false := by decide +kernel

theorem rejects_truncated : check 0x2040 (relocatedBytes.take 27) 0x2000 = false := by
  decide +kernel

theorem rejects_wrong_increment : check 0x2040 (relocatedBytes.set 2 0x28) 0x2000 = false := by
  decide +kernel

theorem rejects_inverted_zero_test : check 0x2040 (relocatedBytes.set 5 0xfc) 0x2000 = false := by
  decide +kernel

theorem rejects_signed_compare : check 0x2040 (relocatedBytes.set 7 0xd7) 0x2000 = false := by
  decide +kernel

theorem rejects_wrong_split : check 0x2040 (relocatedBytes.set 7 0xf9) 0x2000 = false := by
  decide +kernel

theorem rejects_diverted_bne : check 0x2040 (relocatedBytes.set 11 0x1a) 0x2000 = false := by
  decide +kernel

theorem rejects_wrong_join : check 0x2040 (relocatedBytes.set 15 0x85) 0x2000 = false := by
  decide +kernel

theorem rejects_diverted_jump : check 0x2040 (relocatedBytes.set 18 0x75) 0x2000 = false := by
  decide +kernel

theorem rejects_wrong_register : check 0x2040 (relocatedBytes.set 22 0xf4) 0x2000 = false := by
  decide +kernel

theorem rejects_inverted_final_test : check 0x2040 (relocatedBytes.set 25 0x84) 0x2000 = false := by
  decide +kernel

end LeanNative.RV32PairUpdate
