import LeanNative.Semantics.RV32Nested
import LeanNative.Proofs.RV32ScalarTactic
import LeanNative.Tests.RV32Nested

namespace LeanNative.RV32NestedImages

open RV32Scalar

namespace RV32Nested
def imageUsesRVC : Bool := false

def bumpedBytes : List UInt8 := [0x13, 0x01, 0x01, 0xff, 0x23, 0x26, 0x11, 0x00, 0xef, 0x00, 0x00, 0x03, 0x13, 0x05, 0x95, 0x00, 0x83, 0x20, 0xc1, 0x00, 0x13, 0x01, 0x01, 0x01, 0x67, 0x80, 0x00, 0x00]
def bumpedPC : UInt32 := 0x0002001c

def loweredBytes : List UInt8 := [0x13, 0x01, 0x01, 0xff, 0x23, 0x26, 0x11, 0x00, 0xef, 0x00, 0x00, 0x03, 0x13, 0x05, 0x55, 0xff, 0x83, 0x20, 0xc1, 0x00, 0x13, 0x01, 0x01, 0x01, 0x67, 0x80, 0x00, 0x00]
def loweredPC : UInt32 := 0x00020000

example : imageUsesRVC = false := by decide +kernel
end RV32Nested

namespace RV32Calls
def imageUsesRVC : Bool := false

def taggedBytes : List UInt8 := [0x13, 0x01, 0x01, 0xff, 0x23, 0x26, 0x11, 0x00, 0xef, 0x00, 0x40, 0x02, 0x13, 0x05, 0x15, 0x01, 0x83, 0x20, 0xc1, 0x00, 0x13, 0x01, 0x01, 0x01, 0x67, 0x80, 0x00, 0x00]
def taggedPC : UInt32 := 0x00020054

def adjustedBytes : List UInt8 := [0x13, 0x01, 0x01, 0xff, 0x23, 0x26, 0x11, 0x00, 0xef, 0x00, 0x00, 0x03, 0x13, 0x05, 0xd5, 0xff, 0x83, 0x20, 0xc1, 0x00, 0x13, 0x01, 0x01, 0x01, 0x67, 0x80, 0x00, 0x00]
def adjustedPC : UInt32 := 0x00020038

example : imageUsesRVC = false := by decide +kernel
end RV32Calls

namespace RV32Kernels
def imageUsesRVC : Bool := false

def mixBytes : List UInt8 := [0xb3, 0xc5, 0xa5, 0x00, 0x93, 0x95, 0x75, 0x00, 0x33, 0x85, 0xa5, 0x00, 0x67, 0x80, 0x00, 0x00]
def mixPC : UInt32 := 0x00020080

def mix2Bytes : List UInt8 := [0x33, 0x85, 0xa5, 0x00, 0x13, 0x55, 0x35, 0x00, 0x33, 0x45, 0xb5, 0x00, 0x67, 0x80, 0x00, 0x00]
def mix2PC : UInt32 := 0x00020070

example : imageUsesRVC = false := by decide +kernel
end RV32Kernels

open LeanNative.RV32NestedImages.RV32Calls LeanNative.RV32NestedImages.RV32Kernels

open LeanNative.RV32NestedImages.RV32Nested

theorem mix_placed : Placed false mixPC mixBytes _root_.LeanNative.RV32Kernels.mix := by
  apply BoundedImplements.place
  · rv32_validate
  · unfold aligned; decide +kernel
  · decide +kernel
  · decide +kernel

theorem mix2_placed : Placed false mix2PC mix2Bytes _root_.LeanNative.RV32Kernels.mix2 := by
  apply BoundedImplements.place
  · rv32_validate
  · unfold aligned; decide +kernel
  · decide +kernel
  · decide +kernel

theorem tagged_correct : RV32Call.Implements taggedPC taggedBytes mixPC mixBytes
    _root_.LeanNative.RV32Calls.tagged := by
  apply RV32Call.validate mix_placed
  · decide +kernel
  · intro left right
    rw [_root_.LeanNative.RV32Calls.tagged]
    try rw [UInt32.sub_eq_add_neg]
    apply congrArg (fun offset : UInt32 => _root_.LeanNative.RV32Kernels.mix left right + offset)
    decide +kernel

example : RV32Call.checkPair taggedPC (taggedBytes.modify 2 (· ^^^ 16)) mixPC mixBytes
    (RV32Call.adjustment taggedPC taggedBytes) = false := by decide +kernel
example : RV32Call.checkPair taggedPC (taggedBytes.modify 5 (· ^^^ 2)) mixPC mixBytes
    (RV32Call.adjustment taggedPC taggedBytes) = false := by decide +kernel
example : RV32Call.checkPair taggedPC (taggedBytes.modify 10 (· ^^^ 32)) mixPC mixBytes
    (RV32Call.adjustment taggedPC taggedBytes) = false := by decide +kernel
example : RV32Call.checkPair taggedPC (taggedBytes.modify 18 (· ^^^ 64)) mixPC mixBytes
    (RV32Call.adjustment taggedPC taggedBytes) = false := by decide +kernel
example : RV32Call.checkPair taggedPC (taggedBytes.modify 22 (· ^^^ 16)) mixPC mixBytes
    (RV32Call.adjustment taggedPC taggedBytes) = false := by decide +kernel
example : RV32Call.checkPair taggedPC (taggedBytes.modify 25 (· ^^^ 128)) mixPC mixBytes
    (RV32Call.adjustment taggedPC taggedBytes) = false := by decide +kernel

theorem tagged_wrong_result : ¬ ∀ left right, _root_.LeanNative.RV32Calls.tagged left right =
    _root_.LeanNative.RV32Kernels.mix left right + RV32Call.adjustment taggedPC (taggedBytes.modify 14 (· ^^^ 16)) := by
  intro same
  have wrong := same 0 0
  revert wrong
  decide +kernel

theorem adjusted_correct : RV32Call.Implements adjustedPC adjustedBytes mix2PC mix2Bytes
    _root_.LeanNative.RV32Calls.adjusted := by
  apply RV32Call.validate mix2_placed
  · decide +kernel
  · intro left right
    rw [_root_.LeanNative.RV32Calls.adjusted]
    try rw [UInt32.sub_eq_add_neg]
    apply congrArg (fun offset : UInt32 => _root_.LeanNative.RV32Kernels.mix2 left right + offset)
    decide +kernel

example : RV32Call.checkPair adjustedPC (adjustedBytes.modify 2 (· ^^^ 16)) mix2PC mix2Bytes
    (RV32Call.adjustment adjustedPC adjustedBytes) = false := by decide +kernel
example : RV32Call.checkPair adjustedPC (adjustedBytes.modify 5 (· ^^^ 2)) mix2PC mix2Bytes
    (RV32Call.adjustment adjustedPC adjustedBytes) = false := by decide +kernel
example : RV32Call.checkPair adjustedPC (adjustedBytes.modify 10 (· ^^^ 32)) mix2PC mix2Bytes
    (RV32Call.adjustment adjustedPC adjustedBytes) = false := by decide +kernel
example : RV32Call.checkPair adjustedPC (adjustedBytes.modify 18 (· ^^^ 64)) mix2PC mix2Bytes
    (RV32Call.adjustment adjustedPC adjustedBytes) = false := by decide +kernel
example : RV32Call.checkPair adjustedPC (adjustedBytes.modify 22 (· ^^^ 16)) mix2PC mix2Bytes
    (RV32Call.adjustment adjustedPC adjustedBytes) = false := by decide +kernel
example : RV32Call.checkPair adjustedPC (adjustedBytes.modify 25 (· ^^^ 128)) mix2PC mix2Bytes
    (RV32Call.adjustment adjustedPC adjustedBytes) = false := by decide +kernel

theorem adjusted_wrong_result : ¬ ∀ left right, _root_.LeanNative.RV32Calls.adjusted left right =
    _root_.LeanNative.RV32Kernels.mix2 left right + RV32Call.adjustment adjustedPC (adjustedBytes.modify 14 (· ^^^ 16)) := by
  intro same
  have wrong := same 0 0
  revert wrong
  decide +kernel

def bumpedSections : RV32Call.Sections := [(bumpedPC, bumpedBytes), (taggedPC, taggedBytes), (mixPC, mixBytes)]

theorem bumped_correct : RV32Call.Nested bumpedPC bumpedSections 2
    _root_.LeanNative.RV32Nested.bumped := by
  have mixChain := RV32Call.Chain.leaf mix_placed
  have taggedChain := RV32Call.Chain.push (pc := taggedPC) (bytes := taggedBytes)
    (fn := _root_.LeanNative.RV32Calls.tagged) mixChain (by decide +kernel) (by
      intro left right
      rw [_root_.LeanNative.RV32Calls.tagged]
      try rw [UInt32.sub_eq_add_neg]
      apply congrArg (fun offset : UInt32 => _root_.LeanNative.RV32Kernels.mix left right + offset)
      decide +kernel)
  have bumpedChain := RV32Call.Chain.push (pc := bumpedPC) (bytes := bumpedBytes)
    (fn := _root_.LeanNative.RV32Nested.bumped) taggedChain (by decide +kernel) (by
      intro left right
      rw [_root_.LeanNative.RV32Nested.bumped]
      try rw [UInt32.sub_eq_add_neg]
      apply congrArg (fun offset : UInt32 => _root_.LeanNative.RV32Calls.tagged left right + offset)
      decide +kernel)
  apply RV32Call.nested_correct bumpedChain
  · unfold RV32Call.Layout; decide +kernel
  · decide +kernel

example : RV32Call.checkPair bumpedPC (bumpedBytes.modify 2 (· ^^^ 16)) taggedPC taggedBytes
    (RV32Call.adjustment bumpedPC bumpedBytes) = false := by decide +kernel
example : RV32Call.checkPair bumpedPC (bumpedBytes.modify 5 (· ^^^ 2)) taggedPC taggedBytes
    (RV32Call.adjustment bumpedPC bumpedBytes) = false := by decide +kernel
example : RV32Call.checkPair bumpedPC (bumpedBytes.modify 10 (· ^^^ 32)) taggedPC taggedBytes
    (RV32Call.adjustment bumpedPC bumpedBytes) = false := by decide +kernel
example : RV32Call.checkPair bumpedPC (bumpedBytes.modify 18 (· ^^^ 64)) taggedPC taggedBytes
    (RV32Call.adjustment bumpedPC bumpedBytes) = false := by decide +kernel
example : RV32Call.checkPair bumpedPC (bumpedBytes.modify 22 (· ^^^ 16)) taggedPC taggedBytes
    (RV32Call.adjustment bumpedPC bumpedBytes) = false := by decide +kernel
example : RV32Call.checkPair bumpedPC (bumpedBytes.modify 25 (· ^^^ 128)) taggedPC taggedBytes
    (RV32Call.adjustment bumpedPC bumpedBytes) = false := by decide +kernel

theorem bumped_wrong_result : ¬ ∀ left right, _root_.LeanNative.RV32Nested.bumped left right =
    _root_.LeanNative.RV32Calls.tagged left right + RV32Call.adjustment bumpedPC (bumpedBytes.modify 14 (· ^^^ 16)) := by
  intro same
  have wrong := same 0 0
  revert wrong
  decide +kernel

def loweredSections : RV32Call.Sections := [(loweredPC, loweredBytes), (adjustedPC, adjustedBytes), (mix2PC, mix2Bytes)]

theorem lowered_correct : RV32Call.Nested loweredPC loweredSections 2
    _root_.LeanNative.RV32Nested.lowered := by
  have mix2Chain := RV32Call.Chain.leaf mix2_placed
  have adjustedChain := RV32Call.Chain.push (pc := adjustedPC) (bytes := adjustedBytes)
    (fn := _root_.LeanNative.RV32Calls.adjusted) mix2Chain (by decide +kernel) (by
      intro left right
      rw [_root_.LeanNative.RV32Calls.adjusted]
      try rw [UInt32.sub_eq_add_neg]
      apply congrArg (fun offset : UInt32 => _root_.LeanNative.RV32Kernels.mix2 left right + offset)
      decide +kernel)
  have loweredChain := RV32Call.Chain.push (pc := loweredPC) (bytes := loweredBytes)
    (fn := _root_.LeanNative.RV32Nested.lowered) adjustedChain (by decide +kernel) (by
      intro left right
      rw [_root_.LeanNative.RV32Nested.lowered]
      try rw [UInt32.sub_eq_add_neg]
      apply congrArg (fun offset : UInt32 => _root_.LeanNative.RV32Calls.adjusted left right + offset)
      decide +kernel)
  apply RV32Call.nested_correct loweredChain
  · unfold RV32Call.Layout; decide +kernel
  · decide +kernel

example : RV32Call.checkPair loweredPC (loweredBytes.modify 2 (· ^^^ 16)) adjustedPC adjustedBytes
    (RV32Call.adjustment loweredPC loweredBytes) = false := by decide +kernel
example : RV32Call.checkPair loweredPC (loweredBytes.modify 5 (· ^^^ 2)) adjustedPC adjustedBytes
    (RV32Call.adjustment loweredPC loweredBytes) = false := by decide +kernel
example : RV32Call.checkPair loweredPC (loweredBytes.modify 10 (· ^^^ 32)) adjustedPC adjustedBytes
    (RV32Call.adjustment loweredPC loweredBytes) = false := by decide +kernel
example : RV32Call.checkPair loweredPC (loweredBytes.modify 18 (· ^^^ 64)) adjustedPC adjustedBytes
    (RV32Call.adjustment loweredPC loweredBytes) = false := by decide +kernel
example : RV32Call.checkPair loweredPC (loweredBytes.modify 22 (· ^^^ 16)) adjustedPC adjustedBytes
    (RV32Call.adjustment loweredPC loweredBytes) = false := by decide +kernel
example : RV32Call.checkPair loweredPC (loweredBytes.modify 25 (· ^^^ 128)) adjustedPC adjustedBytes
    (RV32Call.adjustment loweredPC loweredBytes) = false := by decide +kernel

theorem lowered_wrong_result : ¬ ∀ left right, _root_.LeanNative.RV32Nested.lowered left right =
    _root_.LeanNative.RV32Calls.adjusted left right + RV32Call.adjustment loweredPC (loweredBytes.modify 14 (· ^^^ 16)) := by
  intro same
  have wrong := same 0 0
  revert wrong
  decide +kernel

end LeanNative.RV32NestedImages
