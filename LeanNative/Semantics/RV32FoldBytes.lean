import LeanNative.Semantics.RV32Checksum

set_option autoImplicit false

namespace LeanNative.RV32FoldBytes

open RV32Leaf RV32Scalar RV32Memory RV32Buffers RV32CopyRange

abbrev Kernel := (acc count : UInt32) → (src : ByteArray) → count.toNat ≤ src.size → UInt32

def Recurrence (fn : Kernel) (op : Op) : Prop :=
  (∀ acc src fits, fn acc 0 src fits = acc) ∧
  ∀ acc count src fits, count ≠ 0 → ∀ inside : (count - 1).toNat < src.size,
    fn acc count src fits = fn (op.eval acc (src.get (count - 1).toNat inside).toUInt32)
      (count - 1) src (Nat.le_of_lt inside)

def checkImage (pc : UInt32) (bytes : List UInt8) (op : Op) : Bool :=
  let code := image pc bytes
  decide (pc.toNat % 4 = 0 ∧ bytes.length = 36 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    fetchInst code pc = some (.equality false true 11 0 32) ∧
    fetchInst code (pc + 4) = some (.immediate 12 12 0xffffffff) ∧
    fetchInst code (pc + 8) = some (.alu .add 13 12 11)) &&
  RV32ReadLoaded.check code (pc + 12) ⟨13, 13, 0⟩ &&
  decide (fetchInst code (pc + 16) = some (.immediate 14 11 0xffffffff) ∧
    fetchInst code (pc + 20) = some (.alu op 10 10 13) ∧
    fetchInst code (pc + 24) = some (.immediate 11 14 0) ∧
    fetchInst code (pc + 28) = some (.equality false false 14 0 0xffffffec) ∧
    fetchInst code (pc + 32) = some (.jalr 0 1 0))

def inferOp (pc : UInt32) (bytes : List UInt8) : Option Op := do
  let .alu op 10 10 13 ← fetchInst (image pc bytes) (pc + 20) | none
  return op

variable {pc : UInt32} {bytes : List UInt8} {op : Op} {readable writable : Writable}

private theorem next {fetch : Fetch} {state : Machine} {fuel : Nat} {inst : Inst}
    (decoded : fetchInst fetch state.cpu.pc = some inst) :
    RV32Permissions.run fetch readable writable (fuel + 1) state =
      RV32Permissions.run fetch readable writable fuel ⟨execute state.cpu inst, state.data⟩ := by
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, decoded]

private def headPC (pc count : UInt32) := if count = 0 then pc + 32 else pc + 8

private def updated (regs : Reg → UInt32) (value : UInt32) (op : Op) (reg : Reg) :=
  if reg = 10 then op.eval (regs 10) value else if reg = 11 ∨ reg = 14 then regs 11 - 1
  else if reg = 13 then value else regs reg

private theorem iteration (valid : checkImage pc bytes op = true) (regs : Reg → UInt32) (data : Bytes)
    (access : readable (regs 12 + regs 11) = true) :
    RV32Permissions.run (image pc bytes) readable writable 6 ⟨⟨pc + 8, regs⟩, data⟩ =
      some ⟨⟨headPC pc (regs 11 - 1), updated regs (data (regs 12 + regs 11)).toUInt32 op⟩, data⟩ := by
  simp only [checkImage, RV32ReadLoaded.check, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, _, _, _, _, add⟩, nr, ns, nc, load⟩, dec, combine, move, back, _⟩ := valid
  let start : Machine := ⟨⟨pc + 8, regs⟩, data⟩
  let pointer : Machine := ⟨execute start.cpu (.alu .add 13 12 11), data⟩
  let loaded := readByte pointer ⟨13, 13, 0⟩
  let smaller : Machine := ⟨execute loaded.cpu (.immediate 14 11 0xffffffff), loaded.data⟩
  let mixed : Machine := ⟨execute smaller.cpu (.alu op 10 10 13), smaller.data⟩
  let copied : Machine := ⟨execute mixed.cpu (.immediate 11 14 0), mixed.data⟩
  have read : RV32Permissions.step (image pc bytes) readable writable pointer = some loaded := by
    have pos : pointer.cpu.pc = pc + 12 := by simp [pointer, start, execute, UInt32.add_assoc]
    have address : (Load.mk 13 13 0).address pointer.cpu = regs 12 + regs 11 := by
      simp [pointer, start, execute, State.read, State.write, Load.address, Op.eval]
    simp [RV32Permissions.step, RV32Leaf.step, pos, nr, ns, nc, load, address, access, loaded, guard]
  rw [next (state := start) add, RV32Permissions.run, read, Option.bind_some]
  have pos : loaded.cpu.pc = pc + 16 := by
    simp [loaded, readByte, pointer, start, execute, State.write, UInt32.add_assoc]
  have pos' : smaller.cpu.pc = pc + 20 := by simp [smaller, execute, pos, UInt32.add_assoc]
  have pos'' : mixed.cpu.pc = pc + 24 := by simp [mixed, execute, pos', UInt32.add_assoc]
  have pos''' : copied.cpu.pc = pc + 28 := by simp [copied, execute, pos'', UInt32.add_assoc]
  rw [← pos] at dec
  rw [← pos'] at combine
  rw [← pos''] at move
  rw [← pos'''] at back
  rw [next (state := loaded) dec, next (state := smaller) combine, next (state := mixed) move,
    next (state := copied) back]
  have plus (left right : UInt32) : Op.add.eval left right = left + right := rfl
  simp [RV32Permissions.run, copied, mixed, smaller, loaded, pointer, start, execute, State.read,
    State.write, readByte, Load.address, plus, UInt32.add_assoc, headPC, UInt32.sub_eq_add_neg,
    show -(1 : UInt32) = 0xffffffff by rfl]
  constructor
  · by_cases zero : regs 11 + 0xffffffff = 0 <;> simp [zero]
  funext reg
  by_cases acc : reg = 10
  · subst reg; simp [updated]
  by_cases count : reg = 11
  · subst reg; simp [updated, UInt32.sub_eq_add_neg, show -(1 : UInt32) = 0xffffffff by rfl]
  by_cases value : reg = 13
  · subst reg; simp [updated]
  by_cases counter : reg = 14
  · subst reg; simp [updated, UInt32.sub_eq_add_neg, show -(1 : UInt32) = 0xffffffff by rfl]
  simp [updated, acc, count, value, counter]

private theorem finish_run (valid : checkImage pc bytes op = true) (regs : Reg → UInt32) (data : Bytes) :
    RV32Permissions.run (image pc bytes) readable writable 1 ⟨⟨pc + 32, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, data⟩ := by
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at valid
  rw [next (state := ⟨⟨pc + 32, regs⟩, data⟩) valid.2.2.2.2.2]
  simp [RV32Permissions.run, execute, State.write, State.read]

private theorem stable (regs : Reg → UInt32) (value : UInt32) (reg : Reg)
    (keep : temporary reg = false) : updated regs value op reg = regs reg := by
  have different (index : Reg) (temp : temporary index = true) : reg ≠ index := by
    intro same
    rw [same, temp] at keep
    contradiction
  simp [updated, different 10 (by decide), different 11 (by decide), different 13 (by decide),
    different 14 (by decide)]

def PrefixRep (data : Bytes) (base : UInt32) (src : ByteArray) : Nat → Prop
  | 0 => True
  | last + 1 => RV32Checksum.PrefixRep data base src last

theorem prefixRep_iff {data : Bytes} {base : UInt32} {src : ByteArray} {count : Nat} :
    PrefixRep data base src count ↔ base.toNat + count ≤ 2^32 ∧
      ∀ index < count, src.data[index]? = some (data (addr base index)) := by
  cases count with
  | zero => simp [PrefixRep, Nat.le_of_lt base.toNat_lt]
  | succ last =>
    simp only [PrefixRep, Nat.lt_succ_iff]
    exact ⟨fun rep => ⟨rep.fits, rep.byte⟩, fun rep => ⟨rep.1, rep.2⟩⟩

theorem prefix_of_represents {data : Bytes} {base : UInt32} {src : ByteArray} {count : Nat}
    (represented : Represents data base src) (fits : count ≤ src.size) : PrefixRep data base src count :=
  prefixRep_iff.mpr ⟨Nat.le_trans (Nat.add_le_add_left fits _) represented.fits,
    fun index inside => represented.byte index (Nat.lt_of_lt_of_le inside fits)⟩

private theorem loop_run {fn : Kernel} (valid : checkImage pc bytes op = true) (spec : Recurrence fn op)
    {data : Bytes} {src : ByteArray} {base : UInt32}
    (regs : Reg → UInt32) (pointer : regs 12 = base - 1) (fits : (regs 11).toNat ≤ src.size)
    (represented : ∀ index < (regs 11).toNat, src.data[index]? = some (data (addr base index)))
    (access : ∀ index < (regs 11).toNat, readable (addr base index) = true) :
    ∃ final : State, RV32Permissions.run (image pc bytes) readable writable (6 * (regs 11).toNat + 1)
      ⟨⟨headPC pc (regs 11), regs⟩, data⟩ = some ⟨final, data⟩ ∧ final.pc = regs 1 &&& 0xfffffffe ∧
      final.read 10 = fn (regs 10) (regs 11) src fits ∧
      ∀ reg, temporary reg = false → final.regs reg = regs reg := by
  generalize size : (regs 11).toNat = count
  induction count generalizing regs with
  | zero =>
    have zero : regs 11 = 0 := UInt32.toNat_inj.mp size
    refine ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, ?_, rfl, ?_, fun _ _ => rfl⟩
    · rw [headPC, ite_eq_left zero]
      exact finish_run valid regs data
    · simp [State.read, zero, spec.1]
  | succ count ih =>
    have nonzero : regs 11 ≠ 0 := fun eq => Nat.noConfusion (show 0 = count + 1 by rw [← size, eq]; rfl)
    have positive : 1 ≤ regs 11 := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ (regs 11).toNat; omega)
    have prev : (regs 11 - 1).toNat = count := by rw [UInt32.toNat_sub_of_le _ _ positive, size]; rfl
    have inside : (regs 11 - 1).toNat < src.size := by omega
    have address : regs 12 + regs 11 = addr base (regs 11 - 1).toNat := by
      rw [addr, UInt32.ofNat_toNat, pointer, UInt32.sub_eq_add_neg, UInt32.sub_eq_add_neg,
        UInt32.add_assoc, UInt32.add_comm (-(1 : UInt32))]
    have byte := represented (regs 11 - 1).toNat (by omega)
    rw [Array.getElem?_eq_getElem (show (regs 11 - 1).toNat < src.data.size from inside), ← address] at byte
    have value : src.get (regs 11 - 1).toNat inside = data (regs 12 + regs 11) := Option.some.inj byte
    have permitted : readable (regs 12 + regs 11) = true := by rw [address]; exact access _ (by omega)
    let after := updated regs (data (regs 12 + regs 11)).toUInt32 op
    have smaller : (after 11).toNat = count := prev
    obtain ⟨final, ran, link, answer, frame⟩ := ih after pointer (Nat.le_of_lt inside)
      (fun index ok => represented index (by omega)) (fun index ok => access index (by omega)) smaller
    refine ⟨final, ?_, link, ?_, fun reg keep => (frame reg keep).trans (stable regs _ reg keep)⟩
    · rw [headPC, ite_eq_right nonzero, Nat.mul_succ, show 6 * count + 6 + 1 = 6 + (6 * count + 1) by omega,
        RV32Permissions.run_append (iteration valid regs data permitted)]
      exact ran
    · rw [spec.2 _ _ _ _ nonzero inside, value]
      exact answer

def steps (count : UInt32) : Nat := if count = 0 then 2 else 6 * count.toNat + 3

private theorem run_isolated {fn : Kernel} (valid : checkImage pc bytes op = true) (spec : Recurrence fn op)
    {data : Bytes} {src : ByteArray} (regs : Reg → UInt32) (fits : (regs 11).toNat ≤ src.size)
    (represented : PrefixRep data (regs 12) src (regs 11).toNat)
    (access : ∀ index < (regs 11).toNat, readable (addr (regs 12) index) = true) :
    ∃ final : State, RV32Permissions.run (image pc bytes) readable writable (steps (regs 11))
      ⟨⟨pc, regs⟩, data⟩ = some ⟨final, data⟩ ∧ final.pc = regs 1 &&& 0xfffffffe ∧
      final.read 10 = fn (regs 10) (regs 11) src fits ∧
      ∀ reg, temporary reg = false → final.regs reg = regs reg := by
  have decoded := valid
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at decoded
  obtain ⟨⟨⟨_, _, _, guard, bias, _⟩, _⟩, _⟩ := decoded
  by_cases zero : regs 11 = 0
  · refine ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, ?_, rfl, ?_, fun _ _ => rfl⟩
    · rw [steps, ite_eq_left zero, next (state := ⟨⟨pc, regs⟩, data⟩) guard]
      simpa [execute, State.read, zero] using finish_run (readable := readable) (writable := writable) valid regs data
    · simp [State.read, zero, spec.1]
  let adjusted := fun reg : Reg => if reg ≠ 0 ∧ reg = 12 then regs 12 + 0xffffffff else regs reg
  have pointer : adjusted 12 = regs 12 - 1 := by rw [UInt32.sub_eq_add_neg]; rfl
  obtain ⟨final, ran, link, value, saved⟩ := loop_run (writable := writable) valid spec
    adjusted pointer fits (prefixRep_iff.mp represented).2 access
  refine ⟨final, ?_, link, value, ?_⟩
  · rw [steps, ite_eq_right zero, next (state := ⟨⟨pc, regs⟩, data⟩) guard]
    simp [execute, State.read, zero]
    rw [next (state := ⟨⟨pc + 4, regs⟩, data⟩) bias]
    have nonzero : adjusted 11 ≠ 0 := zero
    rw [headPC, ite_eq_right nonzero] at ran
    simpa [execute, State.write, State.read, adjusted, UInt32.add_assoc] using ran
  intro reg keep
  have different : reg ≠ 12 := by intro same; subst reg; exact (by decide : temporary 12 ≠ false) keep
  rw [saved reg keep]
  simp [adjusted, different]

structure Placed (pc : UInt32) (bytes : List UInt8) (fn : Kernel) : Prop where
  entry : aligned false pc
  extent : bytes.length = 36
  fits : pc.toNat + bytes.length ≤ 2^32
  widths : widthCheck false bytes = true
  witness : Loaded (image pc bytes) pc bytes
  failure : ∀ {fetch : Fetch}, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) (data : Bytes)
    (readable writable : Writable),
    RV32Permissions.run fetch readable writable (steps (regs 11)) ⟨⟨pc, regs⟩, data⟩ = none ↔
      ∃ index < (regs 11).toNat, readable (addr (regs 12) index) = false
  execution : ∀ fetch, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) (data : Bytes)
    (src : ByteArray) (fits : (regs 11).toNat ≤ src.size), PrefixRep data (regs 12) src (regs 11).toNat →
    aligned false (regs 1) → ∀ (readable writable : Writable),
    (∀ index < (regs 11).toNat, readable (addr (regs 12) index) = true) →
    ∃ final : State, RV32Permissions.run fetch readable writable (steps (regs 11)) ⟨⟨pc, regs⟩, data⟩ =
      some ⟨final, data⟩ ∧ final.pc = regs 1 ∧ final.read 10 = fn (regs 10) (regs 11) src fits ∧
      (∀ reg, temporary reg = false → final.regs reg = regs reg) ∧
      (image pc bytes (regs 1) = none → RV32Permissions.FirstExit fetch pc bytes readable writable
        (steps (regs 11)) ⟨⟨pc, regs⟩, data⟩ ⟨final, data⟩)

theorem Placed.unique {left right : Kernel} (first : Placed pc bytes left) (second : Placed pc bytes right)
    (acc count : UInt32) (src : ByteArray) (fits : count.toNat ≤ src.size) :
    left acc count src fits = right acc count src fits := by
  let regs := fun reg : Reg => if reg = 10 then acc else if reg = 11 then count else (0 : UInt32)
  let data : Bytes := fun address => src.data[address.toNat]?.getD 0
  have represented : PrefixRep data 0 src count.toNat := by
    refine prefixRep_iff.mpr ⟨by simpa using Nat.le_of_lt count.toNat_lt, fun index inside => ?_⟩
    have small : index < 4294967296 := Nat.lt_trans inside count.toNat_lt
    simp [data, addr, Nat.mod_eq_of_lt small, Array.getElem?_eq_getElem
      (show index < src.data.size from Nat.lt_of_lt_of_le inside fits)]
  have alignedLink : aligned false (regs 1) := by change aligned false 0; unfold aligned; decide
  obtain ⟨_, ranLeft, _, resultLeft, _⟩ := first.execution _ first.witness regs data src fits represented
    alignedLink (fun _ => true) (fun _ => false) (fun _ _ => rfl)
  obtain ⟨_, ranRight, _, resultRight, _⟩ := second.execution _ second.witness regs data src fits represented
    alignedLink (fun _ => true) (fun _ => false) (fun _ _ => rfl)
  rw [ranLeft] at ranRight
  cases ranRight
  exact resultLeft.symm.trans resultRight

private theorem denied {fetch : Fetch} (mapped : Loaded fetch pc bytes)
    (valid : checkImage pc bytes op = true) (regs : Reg → UInt32) (data : Bytes)
    (blocked : readable (regs 12 + regs 11) = false) :
    RV32Permissions.run fetch readable writable 2 ⟨⟨pc + 8, regs⟩, data⟩ = none := by
  simp only [checkImage, RV32ReadLoaded.check, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, _, _, _, _, add⟩, nr, ns, nc, load⟩, _⟩ := valid
  obtain ⟨sameReg, sameStore, sameStack, sameLoad⟩ :=
    RV32CopyRange.decoders_loaded mapped (.inl ⟨_, load⟩)
  let start : Machine := ⟨⟨pc + 8, regs⟩, data⟩
  let pointer := execute start.cpu (.alu .add 13 12 11)
  have pos : pointer.pc = pc + 12 := by simp [pointer, start, execute, UInt32.add_assoc]
  have address : (Load.mk 13 13 0).address pointer = regs 12 + regs 11 := by
    simp [pointer, start, execute, State.read, State.write, Load.address, Op.eval]
  rw [next (state := start) (fetch_loaded mapped add)]
  change RV32Permissions.run fetch readable writable 1 ⟨pointer, data⟩ = none
  simp [RV32Permissions.run, RV32Permissions.step, RV32Leaf.step, pos, sameReg, sameStore,
    sameStack, sameLoad, nr, ns, nc, load, address, blocked, guard]

private theorem loop_failure {fetch : Fetch} (mapped : Loaded fetch pc bytes)
    (valid : checkImage pc bytes op = true) {base : UInt32} (regs : Reg → UInt32) (data : Bytes)
    (pointer : regs 12 = base - 1) :
    RV32Permissions.run fetch readable writable (6 * (regs 11).toNat + 1)
      ⟨⟨headPC pc (regs 11), regs⟩, data⟩ = none ↔
      ∃ index < (regs 11).toNat, readable (addr base index) = false := by
  generalize size : (regs 11).toNat = count
  induction count generalizing regs with
  | zero =>
    have zero : regs 11 = 0 := UInt32.toNat_inj.mp size
    rw [headPC, ite_eq_left zero, (RV32Permissions.run_loaded mapped
      (finish_run (readable := readable) (writable := writable) valid regs data)).1]
    simp
  | succ count ih =>
    have nonzero : regs 11 ≠ 0 := fun eq => Nat.noConfusion (show 0 = count + 1 by rw [← size, eq]; rfl)
    have positive : 1 ≤ regs 11 := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ (regs 11).toNat; omega)
    have prev : (regs 11 - 1).toNat = count := by rw [UInt32.toNat_sub_of_le _ _ positive, size]; rfl
    have address : regs 12 + regs 11 = addr base count := by
      rw [← prev, addr, UInt32.ofNat_toNat, pointer, UInt32.sub_eq_add_neg, UInt32.sub_eq_add_neg,
        UInt32.add_assoc, UInt32.add_comm (-(1 : UInt32))]
    rw [headPC, ite_eq_right nonzero, Nat.mul_succ]
    cases access : readable (regs 12 + regs 11) with
    | false =>
      have failed := denied (writable := writable) mapped valid regs data access
      rw [show 6 * count + 6 + 1 = 2 + (6 * count + 5) by omega, RV32Permissions.failed_more failed]
      exact iff_of_true rfl ⟨count, by omega, address ▸ access⟩
    | true =>
      have ran := (RV32Permissions.run_loaded mapped (iteration (writable := writable) valid regs data access)).1
      rw [show 6 * count + 6 + 1 = 6 + (6 * count + 1) by omega, RV32Permissions.run_append ran]
      let after := updated regs (data (regs 12 + regs 11)).toUInt32 op
      refine (ih after pointer prev).trans ?_
      constructor
      · rintro ⟨index, inside, blocked⟩
        exact ⟨index, by omega, blocked⟩
      · rintro ⟨index, inside, blocked⟩
        have different : index ≠ count := by
          intro same
          rw [same, ← address, access] at blocked
          contradiction
        exact ⟨index, by omega, blocked⟩

theorem fold_failure {fetch : Fetch} (mapped : Loaded fetch pc bytes)
    (valid : checkImage pc bytes op = true) (regs : Reg → UInt32) (data : Bytes) :
    RV32Permissions.run fetch readable writable (steps (regs 11)) ⟨⟨pc, regs⟩, data⟩ = none ↔
      ∃ index < (regs 11).toNat, readable (addr (regs 12) index) = false := by
  have decoded := valid
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at decoded
  obtain ⟨⟨⟨_, _, _, guard, bias, _⟩, _⟩, _⟩ := decoded
  by_cases zero : regs 11 = 0
  · rw [steps, ite_eq_left zero, next (state := ⟨⟨pc, regs⟩, data⟩) (fetch_loaded mapped guard)]
    have ran := (RV32Permissions.run_loaded mapped
      (finish_run (readable := readable) (writable := writable) valid regs data)).1
    simp [execute, State.read, zero, ran]
  let adjusted := fun reg : Reg => if reg ≠ 0 ∧ reg = 12 then regs 12 + 0xffffffff else regs reg
  have pointer : adjusted 12 = regs 12 - 1 := by rw [UInt32.sub_eq_add_neg]; rfl
  have result := loop_failure (readable := readable) (writable := writable) mapped valid adjusted data pointer
  have nonzero : adjusted 11 ≠ 0 := zero
  rw [headPC, ite_eq_right nonzero] at result
  rw [steps, ite_eq_right zero, next (state := ⟨⟨pc, regs⟩, data⟩) (fetch_loaded mapped guard)]
  simp [execute, State.read, zero]
  rw [next (state := ⟨⟨pc + 4, regs⟩, data⟩) (fetch_loaded mapped bias)]
  simpa [execute, State.write, State.read, adjusted, UInt32.add_assoc] using result

theorem source_correct {fn : Kernel} (valid : checkImage pc bytes op = true)
    (widths : widthCheck false bytes = true) (spec : Recurrence fn op) : Placed pc bytes fn := by
  have layout := valid
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq] at layout
  obtain ⟨⟨⟨entry, extent, fits, _⟩, _⟩, _⟩ := layout
  refine ⟨entry, extent, fits, widths, image_loaded fits,
    fun mapped regs data _ _ => fold_failure mapped valid regs data, ?_⟩
  intro fetch mapped regs data src size represented link readable writable access
  obtain ⟨final, ran, ret, value, saved⟩ := run_isolated (writable := writable) valid spec regs size represented access
  have returned := ret.trans (aligned_mask link)
  exact ⟨final, (RV32Permissions.run_loaded mapped ran).1, returned, value, saved,
    fun outside => RV32Permissions.firstExit mapped ran returned outside⟩

theorem validate {fn : Kernel}
    (valid : checkImage pc bytes ((inferOp pc bytes).getD .add) = true)
    (widths : widthCheck false bytes = true)
    (spec : Recurrence fn ((inferOp pc bytes).getD .add)) : Placed pc bytes fn :=
  source_correct valid widths spec

end LeanNative.RV32FoldBytes
