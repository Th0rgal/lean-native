namespace LeanNative.RV32Kernels

def mix (x y : UInt32) : UInt32 := ((x ^^^ y) <<< 7) + x

def mix2 (x y : UInt32) : UInt32 := ((x + y) >>> 3) ^^^ y

def product (x y : UInt32) : UInt32 := x * y

end LeanNative.RV32Kernels
