import LeanNative.Semantics.RV32ShiftTail

set_option autoImplicit false

namespace LeanNative.RV32RoleGuard

open RV32Leaf RV32Scalar RV32Memory

def check (pc : UInt32) (bytes : List UInt8) (left right reject : UInt32) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 2 = 0 ∧ bytes.length = 24 ∧ pc.toNat + 24 < 2^32 ∧
    reject.toNat % 2 = 0 ∧ pc.toNat + 24 < reject.toNat ∧ left ≠ right ∧
    fetchInst code pc = some (.immediate 5 0 left) ∧
    fetchInst code (pc + 4) = some (.immediate 5 5 0) ∧
    fetchInst code (pc + 8) = some (.equality false false 10 5 (reject - (pc + 8))) ∧
    fetchInst code (pc + 12) = some (.immediate 10 0 right) ∧
    fetchInst code (pc + 16) = some (.immediate 10 10 0) ∧
    fetchInst code (pc + 20) = some (.equality false false 11 10 (reject - (pc + 20))))

def after (regs : Reg → UInt32) (left right : UInt32) (reg : Reg) : UInt32 :=
  if reg = 5 then left else if reg = 10 ∧ regs 10 = left then right else regs reg

def fuel (regs : Reg → UInt32) (left : UInt32) := if regs 10 = left then 6 else 3

theorem checked_run {pc bytes left right reject} (valid : check pc bytes left right reject = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    RV32Permissions.run fetch readable writable (fuel regs left) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨if regs 10 = left ∧ regs 11 = right then pc + 24 else reject,
        after regs left right⟩, data⟩ := by
  apply (RV32Permissions.run_loaded loaded ?_).1
  simp only [check, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, _, upper, lower, first, high, low, second⟩ := valid
  have branch (off : UInt32) : pc + (off + (reject - (pc + off))) = reject := by
    rw [← UInt32.add_assoc, UInt32.add_comm, UInt32.sub_add_cancel]
  by_cases same : regs 10 = left
  · by_cases other : regs 11 = right <;>
      simp [fuel, same, other, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
        upper, lower, first, high, low, second, execute, State.read, State.write, UInt32.add_assoc,
        branch] <;> funext reg <;>
      by_cases tmp : reg = 5 <;> by_cases arg : reg = 10 <;> simp [after, tmp, arg, same] <;> omega
  · simp [fuel, same, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step,
      upper, lower, first, execute, State.read, State.write, UInt32.add_assoc, branch]
    funext reg
    by_cases tmp : reg = 5 <;> simp [after, tmp, same]

theorem split_loaded {pc : UInt32} {fetch : Fetch} {bytes : List UInt8}
    (loaded : Loaded fetch pc bytes) (count : Nat) :
    Loaded fetch pc (bytes.take count) ∧ Loaded fetch (pc + UInt32.ofNat count) (bytes.drop count) := by
  rw [loaded_iff_bytes] at loaded
  constructor
  · apply loaded_iff_bytes.mpr
    intro pos value found
    rw [List.getElem?_take] at found
    split at found
    · exact loaded _ _ found
    · contradiction
  · apply loaded_iff_bytes.mpr
    intro pos value found
    rw [List.getElem?_drop] at found
    simpa only [UInt32.ofNat_add, UInt32.add_assoc] using loaded _ _ found

def checkEntry (pc : UInt32) (bytes : List UInt8) (left right target : UInt32) : Bool :=
  decide (bytes.length = 42 ∧ pc.toNat + 42 ≤ 2^32 ∧ bytes.drop 40 = [0, 0] ∧
    (target.toNat < pc.toNat ∨ pc.toNat + 42 ≤ target.toNat)) &&
  check pc (bytes.take 24) left right (pc + 40) &&
  RV32ShiftTail.check (pc + 24) ((bytes.drop 24).take 16) target

theorem zero_stop {fetch : Fetch} {pc : UInt32} (loaded : Loaded fetch pc [0, 0])
    (regs : Reg → UInt32) (data : Bytes) (readable writable : Writable) :
    RV32Permissions.step fetch readable writable ⟨⟨pc, regs⟩, data⟩ = none := by
  obtain ⟨low, high, _⟩ := loaded
  have zero : halfword fetch pc = some 0 := by simp [halfword, low, high]
  by_cases aligned : pc.toNat % 2 = 0 <;>
    simp [RV32Permissions.step, RV32Leaf.step, fetchInst, storeAt, stackAt, loadAt, wordAt,
      aligned, zero, guard] <;> rfl

theorem entry_run {pc bytes left right target} (valid : checkEntry pc bytes left right target = true)
    {fetch : Fetch} (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable) :
    let start : Machine := ⟨⟨pc, regs⟩, data⟩
    let guarded := after regs left right
    if regs 10 = left ∧ regs 11 = right then
      RV32Permissions.run fetch readable writable 13 start =
        some ⟨⟨target, RV32ShiftTail.after guarded⟩, data⟩
    else
      let failed : Machine := ⟨⟨pc + 40, guarded⟩, data⟩
      RV32Permissions.run fetch readable writable (fuel regs left) start = some failed ∧
        RV32Permissions.step fetch readable writable failed = none := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, _, stop, _⟩, guardOK⟩, tailOK⟩ := valid
  obtain ⟨front, rest⟩ := split_loaded loaded 24
  have ran := checked_run guardOK front regs data readable writable
  dsimp only
  split
  · rename_i good
    rw [ite_eq_left good, fuel, ite_eq_left good.1] at ran
    rw [show 13 = 6 + 7 by rfl, RV32Permissions.run_append ran]
    exact RV32ShiftTail.checked_run tailOK (split_loaded rest 16).1 _ _ _ _
  · rename_i bad
    rw [ite_eq_right bad] at ran
    have last := (split_loaded loaded 40).2
    rw [stop] at last
    exact ⟨ran, zero_stop last _ _ _ _⟩

end LeanNative.RV32RoleGuard
