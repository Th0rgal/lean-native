set_option autoImplicit false

namespace LeanNative.CryptoWords

def choose (control yes no : UInt32) : UInt32 :=
  (control &&& yes) ^^^ ((control ^^^ 0xffffffff) &&& no)

def majority (first second third : UInt32) : UInt32 :=
  (first &&& second) ^^^ (first &&& third) ^^^ (second &&& third)

def chi (current next last : UInt32) : UInt32 :=
  current ^^^ ((next ^^^ 0xffffffff) &&& last)

def bigSigma1 (word : UInt32) : UInt32 :=
  ((word >>> 6) ||| (word <<< 26)) ^^^ ((word >>> 11) ||| (word <<< 21)) ^^^
    ((word >>> 25) ||| (word <<< 7))

def roundSum (last sigma choice constant schedule : UInt32) : UInt32 :=
  last + sigma + choice + constant + schedule

def parity (first second third fourth fifth : UInt32) : UInt32 :=
  first ^^^ second ^^^ third ^^^ fourth ^^^ fifth

def sumEight (first second third fourth fifth sixth seventh eighth : UInt32) : UInt32 :=
  first + second + third + fourth + fifth + sixth + seventh + eighth

def smallSigma0 (word : UInt32) : UInt32 :=
  ((word >>> 7) ||| (word <<< 25)) ^^^ ((word >>> 18) ||| (word <<< 14)) ^^^ (word >>> 3)

def keccakTheta32 (left right : UInt32) : UInt32 :=
  left ^^^ ((right <<< 1) ||| (right >>> 31))

end LeanNative.CryptoWords
