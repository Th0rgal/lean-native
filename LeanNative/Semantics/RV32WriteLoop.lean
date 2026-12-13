import LeanNative.Semantics.RV32WriteFailure

set_option autoImplicit false

namespace LeanNative.RV32WriteLoop

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32Buffers

def Executes (pc : UInt32) (bytes : List UInt8) (fn : Kernel)
    (isXor : Bool) (budget : UInt32 → Nat) : Prop :=
  ∀ fetch, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) (data : Bytes)
    (dst src : ByteArray) (hd : (regs 11).toNat ≤ dst.size) (hs : (regs 11).toNat ≤ src.size),
    Represents data (regs 10) dst → Represents data (regs 12) src → Separate dst src (regs 10) (regs 12) →
    aligned false (regs 1) → ∀ readable writable, Access isXor readable writable (regs 10) (regs 12) (regs 11).toNat →
    ∃ final : Machine, RV32Permissions.run fetch readable writable (budget (regs 11))
      ⟨⟨pc, regs⟩, data⟩ = some final ∧ final.cpu.pc = regs 1 ∧ final.cpu.read 10 = regs 10 ∧
      (∀ reg, temporary reg = false → final.cpu.regs reg = regs reg) ∧
      Represents final.data (regs 10) (fn dst (regs 11) src hd hs) ∧ Represents final.data (regs 12) src ∧
      (∀ address, (∀ index < (regs 11).toNat, address ≠ addr (regs 10) index) → final.data address = data address) ∧
      (CodeBacked fetch writable data → CodeBacked fetch writable final.data) ∧
      (image pc bytes (regs 1) = none → RV32Permissions.FirstExit fetch pc bytes readable writable
        (budget (regs 11)) ⟨⟨pc, regs⟩, data⟩ final)

structure Placed (pc : UInt32) (bytes : List UInt8) (fn : Kernel)
    (isXor : Bool) (budget : UInt32 → Nat) (size : Nat) : Prop where
  entry : aligned false pc
  extent : bytes.length = size
  fits : pc.toNat + bytes.length ≤ 2^32
  widths : widthCheck false bytes = true
  witness : Loaded (image pc bytes) pc bytes
  source : Recurrence fn isXor
  failure : ∀ {fetch : Fetch}, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable), RV32Permissions.run fetch readable writable (budget (regs 11))
      ⟨⟨pc, regs⟩, data⟩ = none ↔ ¬ Access isXor readable writable (regs 10) (regs 12) (regs 11).toNat
  execution : Executes pc bytes fn isXor budget

theorem source_correct {pc : UInt32} {bytes : List UInt8} {fn : Kernel}
    (valid : checkImage pc bytes = true) (spec : Recurrence fn (mode bytes)) :
    Placed pc bytes fn (mode bytes) (steps (mode bytes)) ((exitOffset (mode bytes)).toNat + 4) := by
  have layoutCheck := valid
  simp only [checkImage, Bool.and_eq_true] at layoutCheck
  obtain ⟨⟨setup, widths⟩, checked⟩ := layoutCheck
  have layout := of_decide_eq_true setup
  obtain ⟨entry, extent, fits, _⟩ := layout
  refine ⟨entry, extent, fits, widths, image_loaded fits, spec,
    fun mapped regs data _ _ => write_failure mapped valid regs data, ?_⟩
  intro fetch mapped regs data dst src hd hs toDst fromSrc apart link readable writable access
  obtain ⟨final, ran, ret, value, saved⟩ := run_isolated setup (iteration checked) regs data access
  have loaded := (RV32Permissions.run_loaded mapped ran).1
  have returned := ret.trans (aligned_mask link)
  obtain ⟨written, retained⟩ := stores_correct spec toDst fromSrc apart (regs 11) hd hs
  exact ⟨_, loaded, returned, value, saved, written, retained,
    fun address => stores_frame _ _ _ address _ _, fun backed => RV32Permissions.code_preserved backed loaded,
    fun outside => RV32Permissions.firstExit mapped ran returned outside⟩

end LeanNative.RV32WriteLoop
