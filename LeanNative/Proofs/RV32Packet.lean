import LeanNative.Semantics.RV32StoreFields
import LeanNative.Tests.RV32Packet

set_option autoImplicit false

namespace LeanNative.RV32Packet

open RV32Leaf RV32Scalar RV32Memory RV32Buffers RV32StoreTrace

def headerTrace : Summary := twoFields 0 3 (.binary .xor (.input 12) (.input 11)) (.shift false (.input 12) 8)

def checkImage (pc : UInt32) (bytes : List UInt8) : Bool :=
  decide (pc.toNat % 4 = 0 ∧ bytes.length = 20 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    RV32StoreTrace.scan (image pc bytes) 5 pc Expr.input [] = some headerTrace)

theorem header_correct {fetch : Fetch} {pc : UInt32} {bytes : List UInt8}
    (checked : checkImage pc bytes = true)
    (loaded : Loaded fetch pc bytes) (packet : ByteArray) (room : 3 < packet.size)
    {args : Reg → UInt32} {data : Bytes} (initial : Represents data (args 10) packet)
    (readable writable : Writable) (first : writable (args 10) = true) (last : writable (args 10 + 3) = true) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable 5 ⟨⟨pc, args⟩, data⟩ = some final ∧
      final.cpu.pc = args 1 &&& 0xfffffffe ∧ final.cpu.read 10 = args 10 ∧
      (∀ reg, temporary reg = false → final.cpu.regs reg = args reg) ∧
      Represents final.data (args 10) (header packet (args 11) (args 12) room) ∧
      ∀ address, address ≠ args 10 → address ≠ args 10 + 3 → final.data address = data address := by
  obtain ⟨_, _, _, path⟩ := of_decide_eq_true checked
  unfold headerTrace at path
  have ran := loaded_fields loaded path packet initial (by rw [UInt32.toNat_zero]; omega) room
    readable (by rw [UInt32.add_zero]; exact first) last
  simpa only [Expr.eval, Op.eval, UInt32.add_zero, UInt32.xor_comm (args 12) (args 11), header] using! ran

end LeanNative.RV32Packet
