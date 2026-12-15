import LeanNative.Tests.RV32Calls

namespace LeanNative.RV32Nested

def bumped (left right : UInt32) : UInt32 := RV32Calls.tagged left right + 9

def lowered (left right : UInt32) : UInt32 := RV32Calls.adjusted left right - 11

end LeanNative.RV32Nested
