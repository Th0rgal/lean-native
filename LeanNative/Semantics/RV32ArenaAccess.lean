import LeanNative.Semantics.RV32ArenaGuard
import LeanNative.Semantics.RV32ReadLoaded
import LeanNative.Semantics.RV32WriteLoaded

set_option autoImplicit false

namespace LeanNative.RV32ArenaGuard

open RV32Leaf RV32Scalar RV32Memory

def checkImage (pc : UInt32) (bytes : List UInt8) (base upper lower : UInt32) (bits : Fin 32)
    (store : Bool) : Bool :=
  let code := image pc bytes
  check pc bytes base upper lower bits store &&
    decide (fetchInst code (pc + 24) = some (.immediate 10 0 upper) ∧
      fetchInst code (pc + 28) = some (.immediate 10 10 lower) ∧
      fetchInst code (pc + 32) = some (.alu .add (if store then 11 else 10) 10 11) ∧
      fetchInst code (pc + 40) = some (.jalr 0 1 0) ∧
      bytes.drop 44 = [0x73, 0x10, 0x00, 0xc0]) &&
    (if store then RV32WriteLoaded.check code (pc + 36) ⟨11, 13, 0⟩
     else RV32ReadLoaded.check code (pc + 36) ⟨10, 10, 0⟩)

def returned (regs : Reg → UInt32) (base : UInt32) (data : Bytes) (store : Bool) (reg : Reg) : UInt32 :=
  if reg = 10 then (if store then base else (data (base + regs 11)).toUInt32)
  else if reg = scratch store then base
  else if store ∧ reg = 11 then base + regs 11 else regs reg

variable {pc base upper lower : UInt32} {bytes : List UInt8} {bits : Fin 32} {store : Bool}
  {fetch : Fetch} {regs : Reg → UInt32} {data : Bytes} {readable writable : Writable}

theorem reject (valid : checkImage pc bytes base upper lower bits store = true)
    (loaded : Loaded fetch pc bytes) (invalid : ¬ Valid base bits regs) :
    RV32Permissions.run fetch readable writable (fuel regs base) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 44, after regs base bits store⟩, data⟩ := by
  have ran := checked_run (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1 loaded regs data readable writable
  unfold Valid at invalid
  rwa [nextPC, ite_eq_right invalid] at ran

theorem success (valid : checkImage pc bytes base upper lower bits store = true)
    (loaded : Loaded fetch pc bytes) (good : Valid base bits regs)
    (access : (if store then writable else readable) (base + regs 11) = true) :
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, returned regs base data store⟩,
        if store then put data (base + regs 11) (regs 13).toUInt8 else data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨guarded, lui, addi, add, ret, _⟩, op⟩ := valid
  have shape := guarded
  simp only [check, decide_eq_true_eq] at shape
  obtain ⟨_, _, fits, _, sum, _⟩ := shape
  have ran := checked_run guarded (image_loaded fits) regs data readable writable
  unfold Valid at good
  rw [fuel, ite_eq_left good.1, nextPC, ite_eq_left good] at ran
  rw [RV32Permissions.run_append ran 5]
  cases store <;> simp only [Bool.false_eq_true, ite_false, ite_true, RV32ReadLoaded.check,
    RV32WriteLoaded.check, decide_eq_true_eq] at op add access
  all_goals
    obtain ⟨scalar, rest⟩ := op
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, lui, addi, add, ret, scalar,
      rest, execute, Op.eval, State.read, State.write, after, scratch, UInt32.add_assoc, sum,
      write, readByte, Store.address, Load.address, access, guard]
    funext reg
    by_cases result : reg = 10
    · subst reg; rfl
    by_cases index : reg = 11
    · subst reg; rfl
    simp [result, index, returned, scratch]

structure Placed (pc : UInt32) (bytes : List UInt8) (base : UInt32) (bits : Fin 32) (store : Bool) : Prop where
  layout : pc.toNat % 4 = 0 ∧ bytes.length = 48 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    base.toNat + 2^bits.val ≤ 2^32
  witness : Loaded (image pc bytes) pc bytes
  rejectionWord : bytes.drop 44 = [0x73, 0x10, 0x00, 0xc0]
  rejected : ∀ {fetch : Fetch}, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable), ¬ Valid base bits regs →
    RV32Permissions.run fetch readable writable (fuel regs base) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 44, after regs base bits store⟩, data⟩
  accepted : ∀ {fetch : Fetch}, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable), Valid base bits regs →
    (if store then writable else readable) (base + regs 11) = true →
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, returned regs base data store⟩,
        if store then put data (base + regs 11) (regs 13).toUInt8 else data⟩

theorem validate_correct (valid : checkImage pc bytes base upper lower bits store = true) :
    Placed pc bytes base bits store := by
  have shape := valid
  simp only [checkImage, check, Bool.and_eq_true, decide_eq_true_eq] at shape
  obtain ⟨⟨⟨entry, extent, fits, region, _⟩, _, _, _, _, word⟩, _⟩ := shape
  exact ⟨⟨entry, extent, fits, region⟩, image_loaded fits, word,
    fun loaded _ _ _ _ bad => reject valid loaded bad,
    fun loaded _ _ _ _ good access => success valid loaded good access⟩

end LeanNative.RV32ArenaGuard
