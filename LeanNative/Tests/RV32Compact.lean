namespace LeanNative.RV32Compact

def tag (_left _right : UInt32) : UInt32 := 17

def page (_left _right : UInt32) : UInt32 := 12288

def nibble (left _right : UInt32) : UInt32 := left &&& 15

def alignDown (left _right : UInt32) : UInt32 := left &&& 0xfffffff0

def second (_left right : UInt32) : UInt32 := right

def shift (left right : UInt32) : UInt32 := left <<< right

def subtract (left _right : UInt32) : UInt32 := left - 5

def twice (left _right : UInt32) : UInt32 := left * 2

end LeanNative.RV32Compact
