import LeanNative.Semantics.RV32Branch

set_option autoImplicit false

namespace LeanNative.RV32Scalar

open RV32Leaf RV32Memory RV32Block

def scanCounted (fetch : Fetch) (pc : UInt32) : Nat → Option (List Assignment)
  | 0 => none
  | fuel + 1 => do
    let inst ← fetchInst fetch pc
    if let .equality _ false 11 0 _ := inst then return []
    let assign ← assign? inst
    return assign :: (← scanCounted fetch (pc + width assign.action) fuel)

def inferCountedAt (fetch : Fetch) (pc : UInt32) (fuel : Nat) : Option (List Assignment) := do
  let .equality short true 11 0 _ ← fetchInst fetch pc | none
  scanCounted fetch (pc + if short then 2 else 4) fuel

def inferCounted (pc : UInt32) (bytes : List UInt8) := inferCountedAt (image pc bytes) pc bytes.length

def inferPreheader (pc : UInt32) (bytes : List UInt8) :=
  scanUntil (fun inst => match inst with | .equality _ true 11 0 _ => true | _ => false)
    (image pc bytes) pc bytes.length

def inferLoopBody (pc : UInt32) (bytes : List UInt8) (pre : List Assignment) :=
  inferCountedAt (image pc bytes) (finish pc pre) bytes.length

def shortBranch (fetch : Fetch) (pc : UInt32) : Bool :=
  match fetchInst fetch pc with
  | some (.equality short ..) => short
  | _ => false

def afterBranch (fetch : Fetch) (pc : UInt32) : UInt32 :=
  pc + if shortBranch fetch pc then 2 else 4

def countedCode (fetch : Fetch) (pc : UInt32) (block : List Assignment) : Bool :=
  let body := afterBranch fetch pc
  let back := finish body block
  let exit := afterBranch fetch back
  RV32Block.check fetch body block && block.all scalar &&
    decide (fetchInst fetch pc = some (.equality (shortBranch fetch pc) true 11 0 (exit - pc)) ∧
      fetchInst fetch back = some (.equality (shortBranch fetch back) false 11 0 (body - back)) ∧
      (fetchInst fetch exit = some (.jalr 0 1 0) ∨ fetchInst fetch exit = some (.jr 1)))

private def stripCounterCopies : Expr → Expr
  | .binary .add src (.literal 0) => stripCounterCopies src
  | .binary .add (.literal 0) src => stripCounterCopies src
  | .binary .add src rhs => .binary .add (stripCounterCopies src) rhs
  | expr => expr

private theorem stripCounterCopies_eval (expr : Expr) (regs : Reg → UInt32) :
    (stripCounterCopies expr).eval regs = expr.eval regs := by
  fun_induction stripCounterCopies expr <;>
    simp_all only [Expr.eval, Op.eval, UInt32.add_zero, UInt32.zero_add]

def decrements (block : List Assignment) : Bool :=
  decide (stripCounterCopies (block.foldl symbolic Expr.input 11) =
    .binary .add (.input 11) (.literal 0xffffffff))

theorem decrements_correct {block : List Assignment} (checked : decrements block = true)
    (regs : Reg → UInt32) : blockRegs block regs 11 = regs 11 - 1 := by
  unfold blockRegs
  rw [← stripCounterCopies_eval, of_decide_eq_true checked, UInt32.sub_eq_add_neg]
  rfl

def checkCountedAt (pc : UInt32) (bytes : List UInt8) (entry : UInt32) (block : List Assignment) : Bool :=
  let fetch := image pc bytes
  let back := finish (afterBranch fetch entry) block
  let backWidth : Nat := if shortBranch fetch back then 2 else 4
  let retWidth : Nat := if fetchInst fetch (afterBranch fetch back) = some (.jr 1) then 2 else 4
  countedCode fetch entry block && decrements block &&
    decide (pc.toNat + bytes.length ≤ 2 ^ 32 ∧
      back.toNat + backWidth + retWidth = pc.toNat + bytes.length)

def checkCounted (pc : UInt32) (bytes : List UInt8) := checkCountedAt pc bytes pc

def checkLoopPrefix (pc : UInt32) (bytes : List UInt8) (pre block : List Assignment) : Bool :=
  RV32Block.check (image pc bytes) pc pre && pre.all scalar &&
    checkCountedAt pc bytes (finish pc pre) block

def loopHead (body exit count : UInt32) : UInt32 := if count = 0 then exit else body

private theorem guard_step {fetch : Fetch} {pc exit : UInt32} (regs : Reg → UInt32)
    (allowed : Writable) (data : Bytes) (fuel : Nat)
    (guarded : fetchInst fetch pc = some (.equality (shortBranch fetch pc) true 11 0 (exit - pc))) :
    RV32Memory.run fetch allowed (fuel + 1) ⟨⟨pc, regs⟩, data⟩ =
      RV32Memory.run fetch allowed fuel ⟨⟨loopHead (afterBranch fetch pc) exit (regs 11), regs⟩, data⟩ := by
  rw [reg_next _ guarded]
  by_cases zero : regs 11 = 0 <;>
    simp [execute, State.read, loopHead, afterBranch, zero, UInt32.add_comm pc, UInt32.sub_add_cancel]

private theorem back_step {fetch : Fetch} {back body : UInt32} (regs : Reg → UInt32)
    (allowed : Writable) (data : Bytes) (fuel : Nat)
    (jump : fetchInst fetch back = some (.equality (shortBranch fetch back) false 11 0 (body - back))) :
    RV32Memory.run fetch allowed (fuel + 1) ⟨⟨back, regs⟩, data⟩ =
      RV32Memory.run fetch allowed fuel ⟨⟨loopHead body (afterBranch fetch back) (regs 11), regs⟩, data⟩ := by
  rw [reg_next _ jump]
  by_cases zero : regs 11 = 0 <;>
    simp [execute, State.read, loopHead, afterBranch, zero, UInt32.add_comm back, UInt32.sub_add_cancel]

theorem return_run {fetch : Fetch} {pc : UInt32} (regs : Reg → UInt32)
    (allowed : Writable) (data : Bytes)
    (ret : fetchInst fetch pc = some (.jalr 0 1 0) ∨ fetchInst fetch pc = some (.jr 1)) :
    RV32Memory.run fetch allowed 1 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, data⟩ := by
  rcases ret with ret | ret <;> rw [reg_next _ ret] <;>
    simp [RV32Memory.run, execute, State.write, State.read]

private theorem remaining {count : UInt32} {steps : Nat} (value : count.toNat = steps + 1) :
    (count - 1).toNat = steps := by
  have enough : 1 ≤ count := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ count.toNat; omega)
  rw [UInt32.toNat_sub_of_le _ _ enough, value]
  rfl

theorem counted_run {fetch : Fetch} {pc : UInt32} {block : List Assignment}
    {source : UInt32 → UInt32 → UInt32} (checked : countedCode fetch pc block = true)
    (base : ∀ acc, source acc 0 = acc)
    (decrement : ∀ regs, blockRegs block regs 11 = regs 11 - 1)
    (recurrence : ∀ regs : Reg → UInt32, regs 11 ≠ 0 →
      source (regs 10) (regs 11) = source (blockRegs block regs 10) (regs 11 - 1))
    (regs : Reg → UInt32) (allowed : Writable) (data : Bytes) :
    ∃ final : State, RV32Memory.run fetch allowed ((block.length + 1) * (regs 11).toNat + 2)
        ⟨⟨pc, regs⟩, data⟩ = some ⟨final, data⟩ ∧ final.pc = regs 1 &&& 0xfffffffe ∧
      final.read 10 = source (regs 10) (regs 11) ∧
      ∀ reg, temporary reg = false → final.regs reg = regs reg := by
  simp only [countedCode, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨code, valid⟩, guarded, jump, ret⟩ := checked
  rw [guard_step _ _ _ _ guarded]
  generalize value : (regs 11).toNat = count
  induction count generalizing regs with
  | zero =>
    have zero : regs 11 = 0 := UInt32.toNat_inj.mp value
    rw [zero, base, loopHead, ite_eq_left rfl, Nat.mul_zero]
    refine ⟨⟨regs 1 &&& 0xfffffffe, regs⟩, ?_, rfl, rfl, fun _ _ => rfl⟩
    exact return_run regs allowed data ret
  | succ count ih =>
    have nonzero : regs 11 ≠ 0 := by
      intro eq
      rw [eq] at value
      exact Nat.noConfusion (show 0 = count + 1 from value)
    obtain ⟨ran, preserved⟩ := scalar_block code valid regs allowed data
    have next : (blockRegs block regs 11).toNat = count := by rw [decrement]; exact remaining value
    obtain ⟨final, done, link, output, frame⟩ := ih _ next
    refine ⟨final, ?_, link.trans ?_, ?_, fun reg keep => (frame reg keep).trans (preserved reg keep)⟩
    · rw [loopHead, ite_eq_right nonzero, Nat.mul_succ,
        show (block.length + 1) * count + (block.length + 1) + 1 =
          block.length + ((block.length + 1) * count + 1 + 1) by omega,
        RV32Memory.run_append ran, back_step _ _ _ _ jump]
      exact done
    · rw [preserved 1 (by decide)]
    · rw [output, decrement, recurrence regs nonzero]

theorem counted_bounded {pc entry : UInt32} {bytes : List UInt8} {source : UInt32 → UInt32 → UInt32}
    {block : List Assignment} (checked : checkCountedAt pc bytes entry block = true)
    (base : ∀ acc, source acc 0 = acc)
    (recurrence : ∀ regs : Reg → UInt32, regs 11 ≠ 0 →
      source (regs 10) (regs 11) = source (blockRegs block regs 10) (regs 11 - 1)) :
    Bounded (image pc bytes) entry (fun regs => source (regs 10) (regs 11)) := by
  refine ⟨(block.length + 1) * 2^32 + 2, fun regs =>
    ⟨(block.length + 1) * (regs 11).toNat + 2, by omega, ?_, ?_⟩⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt (regs 11).toNat_lt)) _
  · simp only [checkCountedAt, Bool.and_eq_true] at checked
    obtain ⟨⟨code, dec⟩, _⟩ := checked
    exact counted_run code base (decrements_correct dec) recurrence regs

theorem prefixed_counted_correct (pc : UInt32) (bytes : List UInt8)
    (source loop : UInt32 → UInt32 → UInt32) (pre block : List Assignment)
    (checked : checkLoopPrefix pc bytes pre block = true)
    (init : ∀ regs, source (regs 10) (regs 11) = loop (blockRegs pre regs 10) (blockRegs pre regs 11))
    (base : ∀ acc, loop acc 0 = acc)
    (recurrence : ∀ regs : Reg → UInt32, regs 11 ≠ 0 →
      loop (regs 10) (regs 11) = loop (blockRegs block regs 10) (regs 11 - 1)) :
    BoundedImplements pc bytes source := by
  simp only [checkLoopPrefix, Bool.and_eq_true] at checked
  have isolated := (counted_bounded checked.2 base recurrence).prepend checked.1.1 checked.1.2
  simp only [← init] at isolated
  exact ⟨isolated, fun _ mapped => isolated.loaded mapped⟩

theorem counted_source_correct (pc : UInt32) (bytes : List UInt8) (source : UInt32 → UInt32 → UInt32)
    (block : List Assignment) (checked : checkCounted pc bytes block = true)
    (base : ∀ acc, source acc 0 = acc)
    (recurrence : ∀ regs : Reg → UInt32, regs 11 ≠ 0 →
      source (regs 10) (regs 11) = source (blockRegs block regs 10) (regs 11 - 1)) :
    BoundedImplements pc bytes source :=
  prefixed_counted_correct pc bytes source source [] block checked (fun _ => rfl) base recurrence

end LeanNative.RV32Scalar
