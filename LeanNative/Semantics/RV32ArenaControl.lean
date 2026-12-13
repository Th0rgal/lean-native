import LeanNative.Semantics.RV32ArenaSource

set_option autoImplicit false

namespace LeanNative.RV32ArenaGuard

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange

variable {pc base upper lower : UInt32} {bytes : List UInt8} {bits : Fin 32} {store : Bool}
  {fetch : Fetch} {regs : Reg → UInt32} {data : Bytes} {readable writable : Writable}

private def full : Inst → Bool
  | .immediate .. | .equality false .. | .srli .. | .alu .. | .jalr .. => true
  | _ => false

private def Short (op : Option Inst) := ∀ inst, op = some inst → full inst = false

private theorem short_if {test : Prop} [Decidable test] {yes no : Option Inst}
    (left : Short yes) (right : Short no) : Short (if test then yes else no) := by
  split <;> assumption

private theorem short_bind {check : Option Unit} {rest : Option Inst} (ok : Short rest) :
    Short (check.bind fun _ => rest) := by
  cases check with
  | none => exact fun _ impossible => by contradiction
  | some _ => exact ok

private theorem short_excluded (low : Nat) : Short (decode16 low) := by
  unfold decode16
  repeat' first | apply short_if | apply short_bind | (intro inst eq; cases eq; rfl)

private theorem long_excluded {word : Nat} {inst : Inst} (decoded : decode32 word = some inst) :
    word % 32 ≠ 31 := by
  intro long
  simp [decode32, show word % 128 ≠ 19 by omega, show word % 128 ≠ 55 by omega,
    show word % 128 ≠ 23 by omega, show word % 128 ≠ 103 by omega, show word % 128 ≠ 111 by omega,
    show word % 128 ≠ 99 by omega, show word % 128 ≠ 51 by omega, guard, failure] at decoded

private def width (first : Option UInt8) : Bool :=
  match first with
  | some byte => byte.toNat % 4 == 3 && byte.toNat % 32 != 31
  | none => false

private theorem width_low {low : Nat} (found : halfword fetch pc = some low)
    (wide : low % 4 = 3) (short : low % 32 ≠ 31) : width (fetch pc) = true := by
  cases first : fetch pc <;> cases second : fetch (pc + 1) <;> simp [halfword, first, second] at found
  rename_i byte high
  have lowBits : byte.toNat % 4 = 3 := by omega
  have notLong : (byte.toNat % 32 == 31) = false := by
    cases eq : byte.toNat % 32 == 31 with
    | false => rfl
    | true => rw [Nat.beq_eq_true_eq] at eq; omega
  simp only [width, lowBits, bne, notLong]; rfl

private theorem width_inst {inst : Inst} (decoded : fetchInst fetch pc = some inst)
    (wide : full inst = true) : width (fetch pc) = true := by
  by_cases even : pc.toNat % 2 = 0
  case neg => simp [fetchInst, even, guard, failure] at decoded
  cases low : halfword fetch pc <;> simp [fetchInst, even, low] at decoded
  split at decoded
  · rename_i fullWord
    cases high : halfword fetch (pc + 2) <;> simp [high] at decoded
    have short := long_excluded decoded
    exact width_low low fullWord (by omega)
  · rw [short_excluded _ _ decoded] at wide; contradiction

private theorem width_access (checked : (if store then RV32WriteLoaded.check fetch pc ⟨11, 13, 0⟩
    else RV32ReadLoaded.check fetch pc ⟨10, 10, 0⟩) = true) : width (fetch pc) = true := by
  cases store with
  | false =>
    have decoded := (of_decide_eq_true (show RV32ReadLoaded.check fetch pc ⟨10, 10, 0⟩ = true from checked)).2.2.2
    unfold loadAt at decoded
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨low, found, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, test, _⟩ := Option.bind_eq_some_iff.mp rest
    by_cases allow : low % 128 = 3 ∧ low / 4096 % 8 = 4
    · exact width_low found (by omega) (by omega)
    · simp [guard, allow, failure] at test
  | true =>
    have decoded := (of_decide_eq_true (show RV32WriteLoaded.check fetch pc ⟨11, 13, 0⟩ = true from checked)).2
    unfold storeAt at decoded
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨low, found, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, test, _⟩ := Option.bind_eq_some_iff.mp rest
    by_cases allow : low % 128 = 35
    · exact width_low found (by omega) (by omega)
    · simp [guard, allow, failure] at test

theorem checked_widths (valid : checkImage pc bytes base upper lower bits store = true) :
    widthCheck false bytes = true := by
  simp only [checkImage, check, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, extent, _, _, _, first, second, ptr, shift, high, branch⟩,
    lui, addi, add, ret, rejection⟩, access⟩ := valid
  simp only [widthCheck, Bool.false_eq_true, ite_false, extent, Bool.and_eq_true, List.all_eq_true,
    List.mem_range]
  refine ⟨by decide, fun index bound => ?_⟩
  change width bytes[4 * index]? = true
  have atPC : image pc bytes (pc + UInt32.ofNat (4 * index)) = bytes[4 * index]? := by
    rw [image, UInt32.add_comm, UInt32.add_sub_cancel, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [← atPC]
  match index with
  | 0 => simp only [Nat.mul_zero, show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero]; exact width_inst first rfl
  | 1 => exact width_inst second rfl
  | 2 => exact width_inst ptr rfl
  | 3 => exact width_inst shift rfl
  | 4 => exact width_inst high rfl
  | 5 => exact width_inst branch rfl
  | 6 => exact width_inst lui rfl
  | 7 => exact width_inst addi rfl
  | 8 => exact width_inst add rfl
  | 9 => exact width_access (store := store) access
  | 10 => exact width_inst ret rfl
  | 11 =>
    have last := congrArg (fun tail => tail[0]?) rejection
    simp only [List.getElem?_drop, Nat.add_zero] at last
    rw [atPC]; change width bytes[44]? = true; rw [last]; rfl
  | _ + 12 => omega

def acceptedState (regs : Reg → UInt32) (base : UInt32) (data : Bytes) (store : Bool) : Machine :=
  ⟨⟨regs 1 &&& 0xfffffffe, returned regs base data store⟩,
    if store then put data (base + regs 11) (regs 13).toUInt8 else data⟩

variable (placed : Placed pc bytes base bits store) (loaded : Loaded fetch pc bytes)
  (good : Valid base bits regs)
  (access : (if store then writable else readable) (base + regs 11) = true)
  (outside : image pc bytes (regs 1 &&& 0xfffffffe) = none)

include placed loaded good access in
theorem Placed.accepted_control (data : Bytes) :
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      some (acceptedState regs base data store) ∧
    RV32Permissions.Inside fetch pc bytes readable writable 11 ⟨⟨pc, regs⟩, data⟩ ∧
    (CodeBacked fetch writable data → CodeBacked fetch writable (acceptedState regs base data store).data) := by
  obtain ⟨ran, trace⟩ := RV32Permissions.run_loaded loaded
    (placed.accepted placed.witness regs data readable writable good access)
  exact ⟨ran, trace, fun backed => RV32Permissions.code_preserved backed ran⟩

include placed loaded good access outside in
theorem Placed.masked_first_exit (data : Bytes) :
    RV32Permissions.run fetch readable writable 11 ⟨⟨pc, regs⟩, data⟩ =
      some (acceptedState regs base data store) ∧
    image pc bytes (acceptedState regs base data store).cpu.pc = none ∧
    ∀ index middle, RV32Permissions.run fetch readable writable index ⟨⟨pc, regs⟩, data⟩ = some middle →
      image pc bytes middle.cpu.pc = none → 11 ≤ index := by
  obtain ⟨ran, trace, _⟩ := placed.accepted_control loaded good access data
  exact ⟨ran, outside, fun _ _ prior off => RV32Permissions.Within.earliest trace prior off⟩

include placed loaded good access outside in
theorem Placed.first_exit (link : regs 1 &&& 0xfffffffe = regs 1) (data : Bytes) :
    RV32Permissions.FirstExit fetch pc bytes readable writable 11 ⟨⟨pc, regs⟩, data⟩
      (acceptedState regs base data store) := by
  obtain ⟨ran, trace, _⟩ := placed.accepted_control loaded good access data
  exact ⟨ran, link, outside, trace⟩

include placed loaded in
theorem Placed.rejected_control (invalid : ¬ Valid base bits regs) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable (fuel regs base) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 44, after regs base bits store⟩, data⟩ ∧
    RV32Permissions.Inside fetch pc bytes readable writable (fuel regs base) ⟨⟨pc, regs⟩, data⟩ ∧
    image pc bytes (pc + 44) = some 0x73 := by
  obtain ⟨ran, trace⟩ := RV32Permissions.run_loaded loaded
    (placed.rejected placed.witness regs data readable writable invalid)
  refine ⟨ran, trace, ?_⟩
  have word := congrArg (fun tail => tail[0]?) placed.rejectionWord
  simp only [List.getElem?_drop, Nat.add_zero] at word
  rw [image, UInt32.add_comm, UInt32.add_sub_cancel]
  exact word

end LeanNative.RV32ArenaGuard
