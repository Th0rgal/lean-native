import LeanNative.Semantics.RV32WriteBody
import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers

def mode (bytes : List UInt8) : Bool := bytes.length == 52

def checkImage (pc : UInt32) (bytes : List UInt8) : Bool :=
  setupCheck pc bytes (mode bytes) && widthCheck false bytes && bodyCheck pc bytes (mode bytes)

structure Placed (pc : UInt32) (bytes : List UInt8) (fn : Kernel) : Prop where
  entry : aligned false pc
  extent : bytes.length = (exitOffset (mode bytes)).toNat + 4
  fits : pc.toNat + bytes.length ≤ 2^32
  widths : widthCheck false bytes = true
  witness : Loaded (image pc bytes) pc bytes
  source : Recurrence fn (mode bytes)
  execution : ∀ fetch, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) (data : Bytes)
    (dst src : ByteArray) (hd : (regs 11).toNat ≤ dst.size) (hs : (regs 11).toNat ≤ src.size),
    Represents data (regs 10) dst → Represents data (regs 12) src → Separate dst src (regs 10) (regs 12) →
    aligned false (regs 1) → ∀ readable writable, Access (mode bytes) readable writable (regs 10) (regs 12) (regs 11).toNat →
    ∃ final : Machine, RV32Permissions.run fetch readable writable (steps (mode bytes) (regs 11))
      ⟨⟨pc, regs⟩, data⟩ = some final ∧ final.cpu.pc = regs 1 ∧ final.cpu.read 10 = regs 10 ∧
      (∀ reg, temporary reg = false → final.cpu.regs reg = regs reg) ∧
      Represents final.data (regs 10) (fn dst (regs 11) src hd hs) ∧ Represents final.data (regs 12) src ∧
      (∀ address, (∀ index < (regs 11).toNat, address ≠ addr (regs 10) index) → final.data address = data address) ∧
      (CodeBacked fetch writable data → CodeBacked fetch writable final.data) ∧
      (image pc bytes (regs 1) = none → RV32Permissions.FirstExit fetch pc bytes readable writable
        (steps (mode bytes) (regs 11)) ⟨⟨pc, regs⟩, data⟩ final)

theorem source_correct {pc : UInt32} {bytes : List UInt8} {fn : Kernel}
    (valid : checkImage pc bytes = true) (spec : Recurrence fn (mode bytes)) : Placed pc bytes fn := by
  simp only [checkImage, Bool.and_eq_true] at valid
  obtain ⟨⟨setup, widths⟩, checked⟩ := valid
  have layout := of_decide_eq_true setup
  obtain ⟨entry, extent, fits, _⟩ := layout
  refine ⟨entry, extent, fits, widths, image_loaded fits, spec, ?_⟩
  intro fetch mapped regs data dst src hd hs toDst fromSrc apart link readable writable access
  obtain ⟨final, ran, ret, value, saved⟩ := run_isolated setup (iteration checked) regs data access
  have loaded := (RV32Permissions.run_loaded mapped ran).1
  have returned := ret.trans (aligned_mask link)
  obtain ⟨written, retained⟩ := stores_correct spec toDst fromSrc apart (regs 11) hd hs
  exact ⟨_, loaded, returned, value, saved, written, retained,
    fun address => stores_frame _ _ _ address _ _, fun backed => RV32Permissions.code_preserved backed loaded,
    fun outside => RV32Permissions.firstExit mapped ran returned outside⟩

end LeanNative.RV32WriteLoop
