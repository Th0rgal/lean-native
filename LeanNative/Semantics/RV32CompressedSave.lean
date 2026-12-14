import LeanNative.Semantics.RV32MemoryLoaded
import LeanNative.Semantics.RV32SaveFrame

set_option autoImplicit false

namespace LeanNative.RV32CompressedSave

open RV32Leaf RV32Scalar RV32Memory RV32Spill

def scan (code : Fetch) : UInt32 → List Slot → Bool
  | _, [] => true
  | pc, slot :: rest =>
    decide (fetchInst code pc = none ∧ storeAt code pc = none ∧
      stackAt code pc = some ⟨true, slot.src, slot.offset⟩) && scan code (pc + 2) rest

def validate (pc : UInt32) (bytes : List UInt8) (size : Nat) (slots : List Slot) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 2 + slots.length * 2 ∧ pc.toNat + bytes.length < 2^32 ∧
    0 < size ∧ size ≤ 512 ∧ size % 16 = 0 ∧ (slots.map Slot.offset).Nodup ∧
    fetchInst code pc = some (.addi 2 (0 - UInt32.ofNat size))) &&
  slots.all (fun slot => decide (slot.offset.toNat % 4 = 0 ∧ slot.offset.toNat + 4 ≤ size)) &&
  scan code (pc + 2) slots

def allocate (regs : Reg → UInt32) (size : Nat) (reg : Reg) : UInt32 :=
  if reg = 2 then regs 2 - UInt32.ofNat size else regs reg

theorem scan_run {code : Fetch} {pc : UInt32} {slots : List Slot} (valid : scan code pc slots = true)
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable)
    (access : Permits writable (regs 2) slots) :
    RV32Permissions.run code readable writable slots.length ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + UInt32.ofNat slots.length * 2, regs⟩, slots.foldl (save regs) data⟩ := by
  induction slots generalizing pc data with
  | nil => simp [RV32Permissions.run]
  | cons slot rest ih =>
    rw [scan, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
    obtain ⟨⟨noneReg, noneByte, store⟩, tail⟩ := valid
    have allowed := access slot (List.mem_cons_self ..)
    have next := ih tail (save regs data slot) (fun other member => access other (List.mem_cons_of_mem _ member))
    rw [List.length_cons, RV32Permissions.run, List.foldl_cons, UInt32.ofNat_add, UInt32.add_mul,
      UInt32.add_comm (UInt32.ofNat rest.length * 2), ← UInt32.add_assoc]
    simp [RV32Permissions.step, RV32Leaf.step, noneReg, noneByte, store, StackOp.address,
      State.read, allowed, guard, stackExec, save] at next ⊢
    exact next

theorem checked_run {pc bytes size slots} (valid : validate pc bytes size slots = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (room : size ≤ (regs 2).toNat) (aligned : (regs 2).toNat % 16 = 0)
    (access : Permits writable (regs 2 - UInt32.ofNat size) slots) :
    let updated := allocate regs size
    (updated 2).toNat + size = (regs 2).toNat ∧ (updated 2).toNat % 16 = 0 ∧
    RV32Permissions.run fetch readable writable (slots.length + 1) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + UInt32.ofNat bytes.length, updated⟩, slots.foldl (save updated) data⟩ := by
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, length, _, _, bound, multiple, _, adjust⟩, _⟩, rest⟩ := valid
  have sizeEq : (UInt32.ofNat size).toNat = size := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have le : UInt32.ofNat size ≤ regs 2 := UInt32.le_iff_toNat_le.mpr (by omega)
  have base : (allocate regs size 2).toNat = (regs 2).toNat - size := by
    simp only [allocate, ite_true, UInt32.toNat_sub_of_le _ _ le, sizeEq]
  refine ⟨by omega, by omega, ?_⟩
  apply (RV32Permissions.run_loaded loaded ?_).1
  have step : RV32Permissions.step (image pc bytes) readable writable ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 2, allocate regs size⟩, data⟩ := by
    simp [RV32Permissions.step, RV32Leaf.step, adjust, execute, State.write, State.read]
    funext reg
    by_cases hit : reg = 2
    · subst reg; simp [allocate, UInt32.sub_eq_add_neg]
    · simp [allocate, hit]
  rw [RV32Permissions.run, step, Option.bind_some, length, UInt32.ofNat_add, UInt32.ofNat_mul,
    ← UInt32.add_assoc]
  exact scan_run rest (allocate regs size) data readable writable access

theorem checked_frame {pc bytes size slots} (valid : validate pc bytes size slots = true)
    (regs : Reg → UInt32) (data : Bytes) (room : (regs 2).toNat + size ≤ 2^32) :
    let saved := slots.foldl (save regs) data
    (∀ addr : UInt32, addr.toNat < (regs 2).toNat ∨ (regs 2).toNat + size ≤ addr.toNat →
      saved addr = data addr) ∧
    ∀ slot ∈ slots, RV32Word.load saved (regs 2 + slot.offset) =
      (if slot.src = 0 then 0 else regs slot.src) := by
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, _, _, _, _, _, distinct, _⟩, all⟩, _⟩ := valid
  have fits (slot : Slot) (member : slot ∈ slots) :
      slot.offset.toNat % 4 = 0 ∧ slot.offset.toNat + 4 ≤ size := by
    exact of_decide_eq_true (List.all_eq_true.mp all slot member)
  have bounds := fun slot member => (fits slot member).2
  exact ⟨fun addr => save_frame data addr room bounds,
    load_save data room bounds (fun slot member => (fits slot member).1) distinct⟩

end LeanNative.RV32CompressedSave
