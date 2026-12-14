import LeanNative.Semantics.RV32MemoryLoaded
import LeanNative.Semantics.RV32Spill

set_option autoImplicit false

namespace LeanNative.RV32CompressedRestore

open RV32Leaf RV32Scalar RV32Memory RV32Spill

def scan (code : Fetch) (frameSize : Nat) : UInt32 → List Slot → Bool
  | pc, [] => decide ((halfword code pc).map (· / 8192) = some 3 ∧
      fetchInst code pc = some (.addi 2 (UInt32.ofNat frameSize)) ∧
      fetchInst code (pc + 2) = some (.jr 1))
  | pc, slot :: rest =>
    decide (slot.src ≠ 0 ∧ slot.src ≠ 2 ∧ slot.offset.toNat % 4 = 0 ∧
      slot.offset.toNat + 4 ≤ frameSize ∧ fetchInst code pc = none ∧ storeAt code pc = none ∧
      stackAt code pc = some ⟨false, slot.src, slot.offset⟩) && scan code frameSize (pc + 2) rest

def check (pc : UInt32) (bytes : List UInt8) (frameSize : Nat) (slots : List Slot) : Bool :=
  decide (pc.toNat % 2 = 0 ∧ bytes.length = slots.length * 2 + 4 ∧
    pc.toNat + bytes.length < 2^32 ∧ 0 < frameSize ∧ frameSize ≤ 496 ∧ frameSize % 16 = 0 ∧
    (slots.map Slot.offset).Nodup ∧ (slots.map Slot.src).Nodup) &&
  scan (image pc bytes) frameSize pc slots

def reload (data : Bytes) (regs : Reg → UInt32) (slot : Slot) (reg : Reg) : UInt32 :=
  if reg = slot.src then RV32Word.load data (regs 2 + slot.offset) else regs reg

def restored (regs : Reg → UInt32) (data : Bytes) (frameSize : Nat) (slots : List Slot)
    (reg : Reg) : UInt32 :=
  if reg = 2 then regs 2 + UInt32.ofNat frameSize else slots.foldl (reload data) regs reg

theorem scan_run {code : Fetch} {pc : UInt32} {frameSize : Nat} {slots : List Slot}
    (valid : scan code frameSize pc slots = true) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (access : Permits readable (regs 2) slots) :
    let updated := restored regs data frameSize slots
    RV32Permissions.run code readable writable (slots.length + 2) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨updated 1 &&& 0xfffffffe, updated⟩, data⟩ := by
  induction slots generalizing pc regs with
  | nil =>
    rw [scan, decide_eq_true_eq] at valid
    obtain ⟨_, adjust, ret⟩ := valid
    have step : RV32Permissions.step code readable writable ⟨⟨pc, regs⟩, data⟩ =
        some ⟨⟨pc + 2, restored regs data frameSize []⟩, data⟩ := by
      simp [RV32Permissions.step, RV32Leaf.step, adjust, execute, State.write, State.read]
      funext reg
      by_cases hit : reg = 2
      · subst reg; simp [restored]
      · simp [restored, hit]
    rw [List.length_nil, RV32Permissions.run, step, Option.bind_some]
    exact RV32Permissions.return_run _ _ (.inr ret)
  | cons slot rest ih =>
    rw [scan, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
    obtain ⟨⟨nonzero, notSp, _, _, noReg, noStore, load⟩, tail⟩ := valid
    have allowed := access slot (List.mem_cons_self ..)
    have sp : reload data regs slot 2 = regs 2 := by simp [reload, Ne.symm notSp]
    have step : RV32Permissions.step code readable writable ⟨⟨pc, regs⟩, data⟩ =
        some ⟨⟨pc + 2, reload data regs slot⟩, data⟩ := by
      simp [RV32Permissions.step, RV32Leaf.step, noReg, noStore, load, StackOp.address,
        State.read, allowed, guard, stackExec, State.write]
      funext reg
      by_cases hit : reg = slot.src
      · subst reg; simp [reload, nonzero]
      · simp [reload, hit]
    have next := ih tail (reload data regs slot) (by
      rw [sp]; exact fun other member => access other (List.mem_cons_of_mem _ member))
    rw [List.length_cons, Nat.succ_add, RV32Permissions.run, step, Option.bind_some]
    have same : restored regs data frameSize (slot :: rest) =
        restored (reload data regs slot) data frameSize rest := by
      funext reg
      simp only [restored, List.foldl_cons, sp]
    rw [same]
    exact next

theorem checked_run {pc bytes frameSize slots} (valid : check pc bytes frameSize slots = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) (access : Permits readable (regs 2) slots) :
    let updated := restored regs data frameSize slots
    RV32Permissions.run fetch readable writable (slots.length + 2) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨updated 1 &&& 0xfffffffe, updated⟩, data⟩ := by
  rw [check, Bool.and_eq_true_iff] at valid
  exact (RV32Permissions.run_loaded loaded (scan_run valid.2 regs data readable writable access)).1

theorem readback {pc bytes frameSize slots} (valid : check pc bytes frameSize slots = true)
    (regs saved : Reg → UInt32) (data : Bytes)
    (intact : ∀ slot ∈ slots, RV32Word.load data (regs 2 + slot.offset) = saved slot.src)
    (reg : Reg) :
    restored regs data frameSize slots reg =
      if reg = 2 then regs 2 + UInt32.ofNat frameSize
      else if slots.any (fun slot => decide (reg = slot.src)) then saved reg else regs reg := by
  rw [check, Bool.and_eq_true_iff] at valid
  have scanned := valid.2
  clear valid
  generalize image pc bytes = code at scanned
  induction slots generalizing pc regs with
  | nil => simp [restored]
  | cons slot rest ih =>
    rw [scan, Bool.and_eq_true_iff, decide_eq_true_eq] at scanned
    obtain ⟨⟨_, notSp, _⟩, tail⟩ := scanned
    have sp : reload data regs slot 2 = regs 2 := by simp [reload, Ne.symm notSp]
    have next := ih (reload data regs slot) (by
      rw [sp]; exact fun other member => intact other (List.mem_cons_of_mem _ member)) tail
    simp only [restored, List.foldl_cons, sp] at next ⊢
    rw [next]
    by_cases hit : reg = slot.src
    · subst reg
      simp [reload, intact slot (List.mem_cons_self ..)]
    · simp [reload, hit]

end LeanNative.RV32CompressedRestore
