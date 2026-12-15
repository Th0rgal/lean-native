import LeanNative.Tests.RV32Kernels

namespace LeanNative.RV32Calls

def tagged (left right : UInt32) : UInt32 := RV32Kernels.mix left right + 17

def adjusted (left right : UInt32) : UInt32 := RV32Kernels.mix2 left right - 3

end LeanNative.RV32Calls
