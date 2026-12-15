import LeanNative.Semantics.RV32PairIndex

set_option autoImplicit false

namespace LeanNative.RV32PairWindow

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange RV32PairIndex

def offset (isXor steady : Bool) : UInt32 :=
  if steady then (if isXor then 0x84 else 0x7c) else 0x14

def destination (isXor steady : Bool) : Reg := if isXor && !steady then 6 else 5

private structure Lane where
  lo : Reg
  hi : Reg
  out : Reg
  flag : Reg
  tmp : Reg

private def source (steady : Bool) : Lane :=
  if steady then ⟨13, 14, 17, 5, 6⟩ else ⟨13, 14, 17, 10, 5⟩

private def target (isXor steady : Bool) : Lane :=
  if steady then ⟨11, 12, 5, 6, 7⟩ else if isXor then ⟨11, 12, 6, 10, 5⟩ else ⟨11, 12, 5, 10, 6⟩

private def decCheck (code : Fetch) (pc : UInt32) (steady : Bool) : Bool :=
  let tmp : Reg := if steady then 17 else 10
  decide (fetchInst code pc = some (.aluImm .sltu tmp 15 1) ∧
    fetchInst code (pc + 4) = some (.alu .sub 16 16 tmp) ∧
    fetchInst code (pc + 8) = some (.immediate 15 15 0xffffffff))

private def laneCheck (code : Fetch) (pc delta : UInt32) (lane : Lane) : Bool :=
  decide (fetchInst code pc = some (.alu .add lane.out 15 lane.lo) ∧
    fetchInst code (pc + 4) = some (.alu .sltu lane.flag lane.out 15) ∧
    fetchInst code (pc + 8) = some (.alu .add lane.tmp 16 lane.hi) ∧
    fetchInst code (pc + 12) = some (.alu .add lane.flag lane.tmp lane.flag) ∧
    fetchInst code (pc + 16) = some (.srli lane.tmp lane.out 16) ∧
    fetchInst code (pc + 20) = some (.alu .or lane.flag lane.flag lane.tmp) ∧
    fetchInst code (pc + 24) = some (.equality false false lane.flag 0 delta))

def check (code : Fetch) (pc : UInt32) (isXor steady : Bool) : Bool :=
  let trap := (if isXor then 0xec else 0xdc) - offset isXor steady
  decCheck code pc steady && laneCheck code (pc + 12) (trap - 36) (source steady) &&
    laneCheck code (pc + 40) (trap - 64) (target isXor steady)

def checkImage (pc : UInt32) (bytes : List UInt8) (isXor : Bool) : Bool :=
  let trap := if isXor then 0xec else 0xdc
  decide (pc.toNat % 4 = 0 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    bytes.drop trap = [0x73, 0x10, 0, 0xc0]) &&
  check (image pc bytes) (pc + offset isXor false) isXor false &&
  check (image pc bytes) (pc + offset isXor true) isXor true

private def decRegs (regs : Reg → UInt32) (steady : Bool) (reg : Reg) : UInt32 :=
  let borrow := Op.sltu.eval (regs 15) 1
  if reg = 15 then regs 15 + 0xffffffff else if reg = 16 then regs 16 - borrow
  else if reg = (if steady then 17 else 10) then borrow else regs reg

private def laneRegs (regs : Reg → UInt32) (lane : Lane) (reg : Reg) : UInt32 :=
  if reg = lane.flag then 0 else if reg = lane.tmp then 0
  else if reg = lane.out then regs 15 + regs lane.lo else regs reg

variable {code : Fetch} {pc delta : UInt32} {isXor steady : Bool} {readable writable : Writable}

private theorem dec_run (checked : decCheck code pc steady = true) (regs : Reg → UInt32) (data : Bytes) :
    RV32Permissions.run code readable writable 3 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 12, decRegs regs steady⟩, data⟩ := by
  cases steady <;> simp [decCheck] at checked <;> obtain ⟨first, second, third⟩ := checked <;>
    simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, first, second, third,
      execute, State.read, State.write, UInt32.add_assoc, Op.eval] <;>
    funext reg <;> by_cases zero : reg = 0 <;> simp [decRegs, zero, Op.eval]

private def Lane.valid (lane : Lane) : Prop :=
  lane.lo ≠ 0 ∧ lane.hi ≠ 0 ∧ lane.out ≠ 0 ∧ lane.flag ≠ 0 ∧ lane.tmp ≠ 0 ∧
  15 ≠ lane.out ∧ 16 ≠ lane.out ∧ 16 ≠ lane.flag ∧ lane.hi ≠ lane.out ∧ lane.hi ≠ lane.flag ∧
  lane.flag ≠ lane.tmp ∧ lane.out ≠ lane.tmp ∧ lane.out ≠ lane.flag
  deriving Decidable

private theorem lane_run {lane : Lane} (hvalid : lane.valid)
    (checked : laneCheck code pc delta lane = true) (regs : Reg → UInt32) (data : Bytes)
    (accepted : let sum := regs 15 + regs lane.lo
                let high := Op.add.eval (Op.add.eval (regs 16) (regs lane.hi)) (Op.sltu.eval sum (regs 15))
                Op.or.eval high (sum >>> UInt32.ofNat (16 : Fin 32).val) = 0) :
    RV32Permissions.run code readable writable 7 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 28, laneRegs regs lane⟩, data⟩ := by
  obtain ⟨alo, ahi, out, flag, tmp, lowOut, highOut, highFlag, hiOut, hiFlag, ft, ot, ofl⟩ := hvalid
  obtain ⟨first, carry, high, combine, shift, test, branch⟩ := of_decide_eq_true checked
  simp only [Op.eval, UInt32.or_eq_zero_iff, UInt32.add_assoc] at accepted
  obtain ⟨upper, lower⟩ := accepted
  simp [*, RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, execute, State.read,
    State.write, UInt32.add_assoc, Op.eval]
  funext reg
  by_cases same : reg = lane.flag
  · subst reg; simp [laneRegs, flag]
  by_cases work : reg = lane.tmp
  · subst reg; simp [laneRegs, same, tmp]
  by_cases zero : reg = 0
  · subst reg; simp [laneRegs, same, work, Ne.symm out]
  simp [laneRegs, same, work, zero]

def after (regs : Reg → UInt32) (isXor steady : Bool) (reg : Reg) : UInt32 :=
  let prev := regs 15 + 0xffffffff
  if reg = 15 then prev
  else if reg = 16 then regs 16 - Op.sltu.eval (regs 15) 1
  else if reg = 17 then prev + regs 13
  else if reg = destination isXor steady then prev + regs 11
  else if reg = 5 ∨ reg = 6 ∨ reg = (if steady then 7 else 10) then 0
  else regs reg

private theorem frame (regs : Reg → UInt32) (isXor steady : Bool) :
    laneRegs (laneRegs (decRegs regs steady) (source steady)) (target isXor steady) =
      after regs isXor steady := by
  funext reg
  cases steady <;> cases isXor <;> simp [laneRegs, decRegs, source, target, after, destination]
  all_goals
    by_cases touched : reg = 5 ∨ reg = 6 ∨ reg = 7 ∨ reg = 10 ∨ reg = 15 ∨ reg = 16 ∨ reg = 17
    · rcases touched with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    simp only [not_or] at touched
    obtain ⟨five, six, seven, ten, lo, hi, src⟩ := touched
    simp [*]

variable {base : UInt32} {regs : Reg → UInt32}

theorem checked_run (checked : check code pc isXor steady = true)
    (positive : 0 < value (regs 15) (regs 16))
    (src : value (regs 13) (regs 14) + value (regs 15) (regs 16) ≤ 65536)
    (dst : value (regs 11) (regs 12) + value (regs 15) (regs 16) ≤ 65536)
    (fits : base.toNat + 65536 ≤ 2^32) (data : Bytes) (read write : Writable) :
    RV32Permissions.run code read write 17 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 68, after regs isXor steady⟩, data⟩ := by
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨⟨dec, first⟩, second⟩ := checked
  have srcOK := (iteration_index (regs 15) (regs 16) (regs 13) (regs 14) base 16 positive src fits).1
  have dstOK := (iteration_index (regs 15) (regs 16) (regs 11) (regs 12) base 16 positive dst fits).1
  have decStep := dec_run (readable := read) (writable := write) dec regs data
  have srcStep := lane_run (readable := read) (writable := write)
    (by cases steady <;> decide) first (decRegs regs steady) data (by cases steady <;> exact srcOK)
  have dstStep := lane_run (readable := read) (writable := write)
    (by cases steady <;> cases isXor <;> decide) second
    (laneRegs (decRegs regs steady) (source steady)) data
    (by cases steady <;> cases isXor <;> exact dstOK)
  rw [RV32Permissions.run_append decStep 14, RV32Permissions.run_append srcStep 7,
    UInt32.add_assoc, show (12 : UInt32) + 28 = 40 by rfl, dstStep, frame, UInt32.add_assoc]
  rfl

theorem indices (positive : 0 < value (regs 15) (regs 16))
    (src : value (regs 13) (regs 14) + value (regs 15) (regs 16) ≤ 65536)
    (dst : value (regs 11) (regs 12) + value (regs 15) (regs 16) ≤ 65536)
    (fits : base.toNat + 65536 ≤ 2^32) (isXor steady : Bool) :
    let next := after regs isXor steady
    let prev := value (regs 15) (regs 16) - 1
    value (next 15) (next 16) = prev ∧
    base + next 17 = addr base (value (regs 13) (regs 14) + prev) ∧
    base + next (destination isXor steady) = addr base (value (regs 11) (regs 12) + prev) := by
  have sourceAddr := (iteration_index (regs 15) (regs 16) (regs 13) (regs 14) base 16 positive src fits).2.1
  have targetAddr := (iteration_index (regs 15) (regs 16) (regs 11) (regs 12) base 16 positive dst fits).2.1
  cases steady <;> cases isXor <;> exact ⟨decrement (regs 15) (regs 16) positive, sourceAddr, targetAddr⟩

theorem loaded_run {fetch : Fetch} {bytes : List UInt8}
    (checked : checkImage pc bytes isXor = true) (loaded : Loaded fetch pc bytes)
    (positive : 0 < value (regs 15) (regs 16))
    (src : value (regs 13) (regs 14) + value (regs 15) (regs 16) ≤ 65536)
    (dst : value (regs 11) (regs 12) + value (regs 15) (regs 16) ≤ 65536)
    (fits : base.toNat + 65536 ≤ 2^32) (steady : Bool) (data : Bytes) (read write : Writable) :
    let start := pc + offset isXor steady
    RV32Permissions.run fetch read write 17 ⟨⟨start, regs⟩, data⟩ =
      some ⟨⟨start + 68, after regs isXor steady⟩, data⟩ := by
  simp only [checkImage, Bool.and_eq_true] at checked
  have window : check (image pc bytes) (pc + offset isXor steady) isXor steady = true := by
    cases steady
    · exact checked.1.2
    · exact checked.2
  exact (RV32Permissions.run_loaded loaded (checked_run window positive src dst fits data read write)).1

end LeanNative.RV32PairWindow
