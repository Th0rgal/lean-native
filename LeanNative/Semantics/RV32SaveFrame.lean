import LeanNative.Semantics.RV32Spill

set_option autoImplicit false

namespace LeanNative.RV32Spill

open RV32Leaf RV32Memory

variable {regs : Reg → UInt32} {slots : List Slot} {size : Nat}

private theorem byte_nat {sp offset : UInt32} (room : sp.toNat + size ≤ 2^32)
    (bound : offset.toNat + 4 ≤ size) (byte : UInt32) (small : byte.toNat < 4) :
    (sp + offset + byte).toNat = sp.toNat + offset.toNat + byte.toNat := by
  rw [UInt32.toNat_add, UInt32.toNat_add, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem save_unwritten (data : Bytes) (addr : UInt32)
    (room : (regs 2).toNat + size ≤ 2^32)
    (bounded : ∀ slot ∈ slots, slot.offset.toNat + 4 ≤ size)
    (outside : ∀ slot ∈ slots, addr.toNat < (regs 2).toNat + slot.offset.toNat ∨
      (regs 2).toNat + slot.offset.toNat + 4 ≤ addr.toNat) :
    slots.foldl (save regs) data addr = data addr := by
  induction slots generalizing data with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.foldl_cons, ih _ (fun other mem => bounded other (List.mem_cons_of_mem _ mem))
      (fun other mem => outside other (List.mem_cons_of_mem _ mem))]
    have span := byte_nat room (bounded slot (List.mem_cons_self ..))
    have away := outside slot (List.mem_cons_self ..)
    have different (byte : UInt32) (small : byte.toNat < 4) :
        addr ≠ regs 2 + slot.offset + byte := by
      intro same
      rw [same, span byte small] at away
      omega
    apply RV32Word.store_other
    · simpa using different 0 (by decide)
    · exact different 1 (by decide)
    · exact different 2 (by decide)
    · exact different 3 (by decide)

theorem save_frame (data : Bytes) (addr : UInt32)
    (room : (regs 2).toNat + size ≤ 2^32)
    (bounded : ∀ slot ∈ slots, slot.offset.toNat + 4 ≤ size)
    (outside : addr.toNat < (regs 2).toNat ∨ (regs 2).toNat + size ≤ addr.toNat) :
    slots.foldl (save regs) data addr = data addr := by
  apply save_unwritten data addr room bounded
  intro slot mem
  have := bounded slot mem
  omega

theorem load_save (data : Bytes) (room : (regs 2).toNat + size ≤ 2^32)
    (bounded : ∀ slot ∈ slots, slot.offset.toNat + 4 ≤ size)
    (aligned : ∀ slot ∈ slots, slot.offset.toNat % 4 = 0)
    (distinct : (slots.map Slot.offset).Nodup) (slot : Slot) (mem : slot ∈ slots) :
    RV32Word.load (slots.foldl (save regs) data) (regs 2 + slot.offset) =
      (if slot.src = 0 then 0 else regs slot.src) := by
  induction slots generalizing data with
  | nil => cases mem
  | cons head rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    have bounds := fun other (member : other ∈ rest) =>
      bounded other (List.mem_cons_of_mem _ member)
    have align := fun other (member : other ∈ rest) =>
      aligned other (List.mem_cons_of_mem _ member)
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · have span := byte_nat room (bounded slot (List.mem_cons_self ..))
      have first := aligned slot (List.mem_cons_self ..)
      have kept (byte : UInt32) (small : byte.toNat < 4) :
          rest.foldl (save regs) (save regs data slot) (regs 2 + slot.offset + byte) =
            save regs data slot (regs 2 + slot.offset + byte) := by
        apply save_unwritten _ _ room bounds
        intro other member
        have different : other.offset.toNat ≠ slot.offset.toNat := fun same =>
          distinct.1 (List.mem_map.mpr ⟨other, member, UInt32.toNat_inj.mp same⟩)
        have := align other member
        rw [span byte small]
        omega
      refine Eq.trans (RV32Word.load_congr ?_ (kept 1 (by decide)) (kept 2 (by decide))
        (kept 3 (by decide))) (RV32Word.load_store data _ _)
      simpa using kept 0 (by decide)
    · exact ih _ bounds align distinct.2 tail

end LeanNative.RV32Spill
