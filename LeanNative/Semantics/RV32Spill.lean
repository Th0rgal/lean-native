import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanNative.RV32Spill

open RV32Leaf RV32Memory

structure Slot where
  src : Reg
  offset : UInt32

def check (fetch : Fetch) : UInt32 → List Slot → Bool
  | _, [] => true
  | pc, slot :: rest =>
    decide (fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
      loadAt fetch pc = none ∧ wordAt fetch pc = some ⟨true, 2, slot.src, slot.offset⟩) &&
      check fetch (pc + 4) rest

def Permits (allowed : Writable) (sp : UInt32) (slots : List Slot) :=
  ∀ slot ∈ slots, wordAllowed allowed (sp + slot.offset) = true

def save (regs : Reg → UInt32) (data : Bytes) (slot : Slot) :=
  RV32Word.store data (regs 2 + slot.offset) (if slot.src = 0 then 0 else regs slot.src)

theorem validate {fetch : Fetch} {allowed : Writable} {pc : UInt32} {regs : Reg → UInt32}
    {slots : List Slot} (checked : check fetch pc slots = true)
    (access : Permits allowed (regs 2) slots) (data : Bytes) :
    RV32Memory.run fetch allowed slots.length ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + UInt32.ofNat slots.length * 4, regs⟩, slots.foldl (save regs) data⟩ := by
  induction slots generalizing pc data with
  | nil => simp [RV32Memory.run]
  | cons slot rest ih =>
    rw [check, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
    obtain ⟨⟨nr, ns, nc, nl, sw⟩, tail⟩ := checked
    have permitted := access slot (List.mem_cons_self ..)
    have following := ih tail (fun other member => access other (List.mem_cons_of_mem _ member))
      (save regs data slot)
    rw [List.length_cons, word_next ⟨true, 2, slot.src, slot.offset⟩ nr ns nc nl sw
      (by exact permitted), List.foldl_cons, UInt32.ofNat_add, UInt32.add_mul]
    rw [UInt32.add_comm (UInt32.ofNat rest.length * 4), ← UInt32.add_assoc]
    exact following

end LeanNative.RV32Spill
