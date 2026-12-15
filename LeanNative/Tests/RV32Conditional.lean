namespace LeanNative.RV32Conditional

def condReorder (x y : UInt32) : UInt32 :=
  if x < y then (x + 17) + y else x ^^^ y

def condRotate (x y : UInt32) : UInt32 :=
  if x < y then (x <<< y) ||| (x >>> (32 - y)) else x - y

def equalGuard (x y : UInt32) : UInt32 :=
  if x = y then (x + 17) + y else x ^^^ y

def nonzeroGuard (x y : UInt32) : UInt32 :=
  if y ≠ 0 then (x + 17) + y else x ^^^ 7

end LeanNative.RV32Conditional
