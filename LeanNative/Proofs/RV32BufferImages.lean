import LeanNative.Proofs.RV32Buffers

namespace LeanNative.RV32Buffers

def imageUsesRVC : Bool := false

def copyOneBytes : List UInt8 := [0x83, 0xc5, 0x05, 0x00, 0x23, 0x00, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]
def copyOnePC : UInt32 := 0x00020000

def copyTwoBytes : List UInt8 := [0x03, 0xc6, 0x05, 0x00, 0x23, 0x00, 0xc5, 0x00, 0x83, 0xc5, 0x15, 0x00, 0xa3, 0x00, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]
def copyTwoPC : UInt32 := 0x00020068

def copyFourBytes : List UInt8 := [0x03, 0xc6, 0x05, 0x00, 0x23, 0x00, 0xc5, 0x00, 0x03, 0xc6, 0x15, 0x00, 0xa3, 0x00, 0xc5, 0x00, 0x03, 0xc6, 0x25, 0x00, 0x23, 0x01, 0xc5, 0x00, 0x83, 0xc5, 0x35, 0x00, 0xa3, 0x01, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]
def copyFourPC : UInt32 := 0x00020044

def copyOne___redArgBytes : List UInt8 := [0x83, 0xc5, 0x05, 0x00, 0x23, 0x00, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]
def copyOne___redArgPC : UInt32 := 0x0002007c

def copyTwo___redArgBytes : List UInt8 := [0x03, 0xc6, 0x05, 0x00, 0x23, 0x00, 0xc5, 0x00, 0x83, 0xc5, 0x15, 0x00, 0xa3, 0x00, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]
def copyTwo___redArgPC : UInt32 := 0x0002000c

def copyFour___redArgBytes : List UInt8 := [0x03, 0xc6, 0x05, 0x00, 0x23, 0x00, 0xc5, 0x00, 0x03, 0xc6, 0x15, 0x00, 0xa3, 0x00, 0xc5, 0x00, 0x03, 0xc6, 0x25, 0x00, 0x23, 0x01, 0xc5, 0x00, 0x83, 0xc5, 0x35, 0x00, 0xa3, 0x01, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]
def copyFour___redArgPC : UInt32 := 0x00020020

end LeanNative.RV32Buffers

namespace LeanNative.RV32Buffers

example : imageUsesRVC = false := by decide +kernel

theorem copyOne_placed : Placed copyOnePC copyOneBytes 0 _root_.LeanNative.RV32Buffers.copyOne := by
  rv32_buffer _root_.LeanNative.RV32Buffers.copyOne

theorem copyOne_correct : Implements copyOnePC copyOneBytes 0 _root_.LeanNative.RV32Buffers.copyOne := copyOne_placed.implements

theorem copyTwo_placed : Placed copyTwoPC copyTwoBytes 1 _root_.LeanNative.RV32Buffers.copyTwo := by
  rv32_buffer _root_.LeanNative.RV32Buffers.copyTwo

theorem copyTwo_correct : Implements copyTwoPC copyTwoBytes 1 _root_.LeanNative.RV32Buffers.copyTwo := copyTwo_placed.implements

theorem copyFour_placed : Placed copyFourPC copyFourBytes 3 _root_.LeanNative.RV32Buffers.copyFour := by
  rv32_buffer _root_.LeanNative.RV32Buffers.copyFour

theorem copyFour_correct : Implements copyFourPC copyFourBytes 3 _root_.LeanNative.RV32Buffers.copyFour := copyFour_placed.implements

theorem copyOne___redArg_placed : Placed copyOne___redArgPC copyOne___redArgBytes 0 _root_.LeanNative.RV32Buffers.copyOne := by
  rv32_buffer _root_.LeanNative.RV32Buffers.copyOne

theorem copyTwo___redArg_placed : Placed copyTwo___redArgPC copyTwo___redArgBytes 1 _root_.LeanNative.RV32Buffers.copyTwo := by
  rv32_buffer _root_.LeanNative.RV32Buffers.copyTwo

theorem copyFour___redArg_placed : Placed copyFour___redArgPC copyFour___redArgBytes 3 _root_.LeanNative.RV32Buffers.copyFour := by
  rv32_buffer _root_.LeanNative.RV32Buffers.copyFour

end LeanNative.RV32Buffers
