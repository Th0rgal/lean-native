import LeanNative.Semantics.RV32CompressedSave

set_option autoImplicit false

namespace LeanNative.RV32CompressedSave

open RV32Scalar RV32Spill

private def prologue : List UInt8 := [0x7d, 0x71, 0x06, 0xc6, 0x22, 0xc4]
private def savedSlots : List Slot := [⟨1, 12⟩, ⟨8, 8⟩]

theorem compressed_save_witness : validate 0x1000 prologue 16 savedSlots = true := by
  decide +kernel

theorem reject_duplicate :
    let bytes : List UInt8 := [0x7d, 0x71, 0x06, 0xc6, 0x22, 0xc6]
    let slots : List Slot := [⟨1, 12⟩, ⟨8, 12⟩]
    scan (image 0x1000 bytes) 0x1002 slots = true ∧ validate 0x1000 bytes 16 slots = false := by
  decide +kernel

theorem reject_unaligned :
    validate 0x1000 prologue 16 [⟨1, 12⟩, ⟨8, 6⟩] = false ∧
    validate 0x1001 prologue 16 savedSlots = false := by
  decide +kernel

theorem reject_out_of_frame :
    let bytes : List UInt8 := [0x7d, 0x71, 0x06, 0xc6, 0x22, 0xc8]
    let slots : List Slot := [⟨1, 12⟩, ⟨8, 16⟩]
    scan (image 0x1000 bytes) 0x1002 slots = true ∧ validate 0x1000 bytes 16 slots = false := by
  decide +kernel

theorem reject_wrong_src :
    validate 0x1000 prologue 16 [⟨1, 12⟩, ⟨9, 8⟩] = false := by
  decide +kernel

theorem reject_shortened :
    validate 0x1000 (prologue.take 5) 16 savedSlots = false ∧
    validate 0x1000 (prologue.take 4) 16 savedSlots = false := by
  decide +kernel

theorem reject_pc_wrap :
    validate 0xfffffff8 prologue 16 savedSlots = true ∧
    validate 0xfffffffa prologue 16 savedSlots = false := by
  decide +kernel

end LeanNative.RV32CompressedSave
