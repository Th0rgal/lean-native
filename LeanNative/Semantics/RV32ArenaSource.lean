import LeanNative.Semantics.RV32ArenaAccess
import LeanNative.Semantics.RV32Buffers

set_option autoImplicit false

namespace LeanNative.RV32ArenaGuard

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers

variable {pc base : UInt32} {bytes : List UInt8} {bits : Fin 32} {fetch : Fetch}
  {regs : Reg → UInt32} {data : Bytes} {readable writable : Writable} {arena : ByteArray}

private theorem position (initial : Represents data base arena) (index : USize)
    (inside : index.toNat < arena.size) (encoded : index64 regs = index.toNat) :
    base + regs 11 = addr base index.toNat := by
  have fits := initial.fits
  unfold index64 at encoded
  have lo : index.toNat = (regs 11).toNat := by omega
  rw [addr, lo, UInt32.ofNat_toNat]

theorem Placed.uget (placed : Placed pc bytes base bits false) (loaded : Loaded fetch pc bytes)
    (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    (index : USize) (inside : index.toNat < arena.size) (ptr : regs 10 = base)
    (encoded : index64 regs = index.toNat) (access : readable (addr base index.toNat) = true) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ = some final ∧
      final.cpu.pc = regs 1 &&& 0xfffffffe ∧ final.cpu.read 10 = (arena.uget index inside).toUInt32 ∧
      final.data = data := by
  have pos := position initial index inside encoded
  have good : Valid base bits regs := ⟨ptr, by rw [encoded, ← extent]; exact inside⟩
  refine ⟨_, placed.accepted loaded regs data readable writable good (by rw [pos]; exact access), rfl, ?_, rfl⟩
  have byte := initial.byte index.toNat inside
  rw [Array.getElem?_eq_getElem (show index.toNat < arena.data.size from inside)] at byte
  change (data (base + regs 11)).toUInt32 = _
  rw [pos, ← Option.some.inj byte]
  rfl

theorem put_set (initial : Represents data base arena) (index : Nat) (value : UInt8)
    (inside : index < arena.size) :
    Represents (put data (addr base index) value) base (arena.set index value inside) ∧
      ∀ address, address ≠ addr base index → put data (addr base index) value address = data address := by
  have size : (arena.set index value inside).size = arena.size := by
    simp only [ByteArray.size, ByteArray.data_set, Array.size_set]
  refine ⟨⟨by rw [size]; exact initial.fits, fun other bound => ?_⟩, fun address different => ?_⟩
  · rw [size] at bound
    rw [ByteArray.data_set, Array.getElem?_set]
    by_cases same : index = other
    · subst other; simp [put]
    have different : addr base other ≠ addr base index := by
      intro eq
      have conflict := congrArg UInt32.toNat eq
      rw [addr_nat initial.fits inside, addr_nat initial.fits bound] at conflict
      omega
    rw [ite_eq_right same, initial.byte other bound, put, ite_eq_right different]
  · simp [put, different]

theorem Placed.uset (placed : Placed pc bytes base bits true) (loaded : Loaded fetch pc bytes)
    (initial : Represents data base arena) (extent : arena.size = 2^bits.val)
    (index : USize) (inside : index.toNat < arena.size) (ptr : regs 10 = base)
    (encoded : index64 regs = index.toNat) (access : writable (addr base index.toNat) = true) :
    ∃ final : Machine, RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ = some final ∧
      final.cpu.pc = regs 1 &&& 0xfffffffe ∧ final.cpu.read 10 = base ∧
      Represents final.data base (arena.uset index (regs 13).toUInt8 inside) ∧
      ∀ address, address ≠ addr base index.toNat → final.data address = data address := by
  have pos := position initial index inside encoded
  have good : Valid base bits regs := ⟨ptr, by rw [encoded, ← extent]; exact inside⟩
  refine ⟨_, placed.accepted loaded regs data readable writable good (by rw [pos]; exact access), rfl, rfl, ?_⟩
  change Represents (put data (base + regs 11) (regs 13).toUInt8) base
    (arena.set index.toNat (regs 13).toUInt8 inside) ∧ _
  rw [pos]
  exact put_set initial index.toNat (regs 13).toUInt8 inside

end LeanNative.RV32ArenaGuard
