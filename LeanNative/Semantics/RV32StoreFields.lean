import LeanNative.Semantics.RV32StoreTrace
import LeanNative.Semantics.RV32ArenaSource

set_option autoImplicit false

namespace LeanNative.RV32StoreTrace

open RV32Leaf RV32Scalar RV32Memory RV32Buffers RV32CopyRange

def field (offset : UInt32) (value : Expr) : Effect :=
  ⟨.binary .add (.input 10) (.literal offset), value⟩

def twoFields (first second : UInt32) (left right : Expr) : Summary :=
  ⟨[], [field first left, field second right], .input 10⟩

theorem loaded_fields {fetch : Fetch} {pc : UInt32} {bytes : List UInt8} {fuel : Nat}
    {first second : UInt32} {left right : Expr} {args : Reg → UInt32} {data : Bytes}
    {writable : Writable} (loaded : Loaded fetch pc bytes)
    (checked : scan (image pc bytes) fuel pc Expr.input [] = some (twoFields first second left right))
    (packet : ByteArray) (initial : Represents data (args 10) packet)
    (inside : first.toNat < packet.size) (bound : second.toNat < packet.size)
    (readable : Writable) (writeFirst : writable (args 10 + first) = true)
    (writeSecond : writable (args 10 + second) = true) :
    let updated := packet.set first.toNat (left.eval args).toUInt8 inside
    ∃ final : Machine, RV32Permissions.run fetch readable writable fuel ⟨⟨pc, args⟩, data⟩ = some final ∧
      final.cpu.pc = args 1 &&& 0xfffffffe ∧ final.cpu.read 10 = args 10 ∧
      (∀ reg, temporary reg = false → final.cpu.regs reg = args reg) ∧
      Represents final.data (args 10) (updated.set second.toNat (right.eval args).toUInt8
        (by simp only [updated, ByteArray.size, ByteArray.data_set, Array.size_set]; exact bound)) ∧
      ∀ address, address ≠ args 10 + first → address ≠ args 10 + second → final.data address = data address := by
  have valid : (twoFields first second left right).Valid args writable := by
    constructor
    · simp [twoFields]
    · simp only [twoFields, List.forall_mem_cons]
      exact ⟨writeFirst, writeSecond, by simp⟩
  obtain ⟨out, ran, result, kept⟩ := loaded_trace loaded checked args readable writable data valid
  have firstStore := RV32ArenaGuard.put_set initial _ (left.eval args).toUInt8 inside
  have secondStore := RV32ArenaGuard.put_set firstStore.1 second.toNat (right.eval args).toUInt8
    (by simp only [ByteArray.size, ByteArray.data_set, Array.size_set]; exact bound)
  simp only [addr, UInt32.ofNat_toNat] at firstStore secondStore
  exact ⟨_, ran, rfl, result, kept, secondStore.1, fun address other different =>
    (secondStore.2 address different).trans (firstStore.2 address other)⟩

end LeanNative.RV32StoreTrace
