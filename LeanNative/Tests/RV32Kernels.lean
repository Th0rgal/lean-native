namespace LeanNative.RV32Kernels

def mix (x y : UInt32) : UInt32 := ((x ^^^ y) <<< 7) + x

def mix2 (x y : UInt32) : UInt32 := ((x + y) >>> 3) ^^^ y

def product (x y : UInt32) : UInt32 := x * y

def minimum (x y : UInt32) : UInt32 := min x y

def maximum (x y : UInt32) : UInt32 := max x y

def difference (x y : UInt32) : UInt32 := if x < y then y - x else x - y

def cappedSum (x y : UInt32) : UInt32 := min (x + 7) y

def mixedMax (x y : UInt32) : UInt32 := max (x + y) (x ^^^ y)

def rotate (x y : UInt32) : UInt32 := (x <<< y) ||| (x >>> (32 - y))

def reorder (x y : UInt32) : UInt32 := (x + 17) + y

def maskedRotate (x y : UInt32) : UInt32 := (x <<< (y &&& 31)) ||| (x >>> (32 - (y &&& 31)))

end LeanNative.RV32Kernels
