import LeanNative.Semantics.RV32ScalarLoaded

set_option autoImplicit false

namespace LeanNative.RV32Scalar

open RV32Leaf RV32Memory RV32Block

def Bounded (fetch : Fetch) (pc : UInt32) (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ bound : Nat, ∀ regs : Reg → UInt32, ∃ steps : Nat, 0 < steps ∧ steps ≤ bound ∧
    ∀ (allowed : Writable) (data : Bytes), ∃ final : State,
      RV32Memory.run fetch allowed steps ⟨⟨pc, regs⟩, data⟩ = some ⟨final, data⟩ ∧
      final.pc = regs 1 &&& 0xfffffffe ∧ final.read 10 = result regs ∧
      ∀ reg, temporary reg = false → final.regs reg = regs reg

theorem Refines.bounded {fetch : Fetch} {pc : UInt32} {result : (Reg → UInt32) → UInt32}
    (impl : Refines fetch pc result) : Bounded fetch pc result := by
  obtain ⟨steps, positive, runs⟩ := impl
  exact ⟨steps, fun regs => ⟨steps, positive, Nat.le_refl _, runs regs⟩⟩

theorem Bounded.loaded {pc entry : UInt32} {bytes : List UInt8} {result : (Reg → UInt32) → UInt32}
    (impl : Bounded (image pc bytes) entry result) {fetch : Fetch} (loaded : Loaded fetch pc bytes) :
    Bounded fetch entry result := by
  obtain ⟨bound, runs⟩ := impl
  refine ⟨bound, fun regs => ?_⟩
  obtain ⟨steps, positive, limit, run⟩ := runs regs
  refine ⟨steps, positive, limit, fun allowed data => ?_⟩
  obtain ⟨final, ran, post⟩ := run (fun _ => false) data
  exact ⟨final, run_loaded loaded ran allowed, post⟩

theorem Bounded.prepend {fetch : Fetch} {pc : UInt32} {block : List Assignment}
    {result : (Reg → UInt32) → UInt32} (tail : Bounded fetch (finish pc block) result)
    (code : RV32Block.check fetch pc block = true) (valid : block.all scalar = true) :
    Bounded fetch pc (fun regs => result (blockRegs block regs)) := by
  obtain ⟨bound, runs⟩ := tail
  refine ⟨block.length + bound, fun regs => ?_⟩
  obtain ⟨steps, positive, limit, run⟩ := runs (blockRegs block regs)
  refine ⟨block.length + steps, by omega, by omega, fun allowed data => ?_⟩
  obtain ⟨ran, preserved⟩ := scalar_block code valid regs allowed data
  obtain ⟨final, done, link, value, saved⟩ := run allowed data
  rw [RV32Memory.run_append ran]
  rw [preserved 1 (by decide)] at link
  exact ⟨final, done, link, value, fun reg keep => (saved reg keep).trans (preserved reg keep)⟩

inductive BranchKind where
  | unsigned (onLess : Bool)
  | equality (compressed onEqual : Bool)

def BranchKind.inst (kind : BranchKind) (left right : Reg) (offset : UInt32) : Inst :=
  match kind with
  | .unsigned onLess => .branch onLess left right offset
  | .equality short onEqual => .equality short onEqual left right offset

def BranchKind.size : BranchKind → UInt32
  | .unsigned _ => 4
  | .equality short _ => if short then 2 else 4

private def branchInfo? : Inst → Option (BranchKind × Reg × Reg × UInt32)
  | .branch onLess left right offset => some (.unsigned onLess, left, right, offset)
  | .equality short onEqual left right offset => some (.equality short onEqual, left, right, offset)
  | _ => none

def testBranch (kind : BranchKind) (left right : Reg) (regs : Reg → UInt32) : Bool :=
  let state := State.mk 0 regs
  match kind with
  | .unsigned onLess => decide (state.read left < state.read right) == onLess
  | .equality _ onEqual => decide (state.read left = state.read right) == onEqual

theorem branch_correct {fetch : Fetch} {pc offset : UInt32} {kind : BranchKind} {left right : Reg}
    {yes no : (Reg → UInt32) → UInt32}
    (decoded : fetchInst fetch pc = some (kind.inst left right offset))
    (taken : Bounded fetch (pc + offset) yes) (fall : Bounded fetch (pc + kind.size) no) :
    Bounded fetch pc (fun regs => if testBranch kind left right regs then yes regs else no regs) := by
  obtain ⟨boundY, runY⟩ := taken
  obtain ⟨boundN, runN⟩ := fall
  refine ⟨max boundY boundN + 1, ?_⟩
  intro regs
  have next (allowed : Writable) (data : Bytes) (steps : Nat) :
      RV32Memory.run fetch allowed (steps + 1) ⟨⟨pc, regs⟩, data⟩ =
      RV32Memory.run fetch allowed steps
        ⟨⟨pc + (if testBranch kind left right regs then offset else kind.size), regs⟩, data⟩ := by
    rw [reg_next _ decoded]
    cases kind <;> rfl
  cases choice : testBranch kind left right regs with
  | true =>
    obtain ⟨steps, _, limit, runs⟩ := runY regs
    refine ⟨steps + 1, by omega, by omega, ?_⟩
    intro allowed data
    simpa only [next, choice, ↓reduceIte] using runs allowed data
  | false =>
    obtain ⟨steps, _, limit, runs⟩ := runN regs
    refine ⟨steps + 1, by omega, by omega, ?_⟩
    intro allowed data
    simpa only [next, choice, Bool.false_eq_true, ↓reduceIte] using runs allowed data

structure Decision where
  kind : BranchKind
  left : Reg
  right : Reg
  offset : UInt32
  yes : Expr
  no : Expr

def Decision.eval (decision : Decision) (regs : Reg → UInt32) : UInt32 :=
  if testBranch decision.kind decision.left decision.right regs then decision.yes.eval regs
  else decision.no.eval regs

def branchExtent (base : UInt32) (bytes : List UInt8) (offset : UInt32) (pc := base)
    (size : UInt32 := 4) : Bool := Id.run do
  let fetch := image base bytes
  let target := pc + offset
  let some fall := scan fetch (pc + size) bytes.length | return false
  let some taken := scan fetch target bytes.length | return false
  let endOf := fun last => last.toNat + (if fetchInst fetch last = some (.jr 1) then 2 else 4)
  let last := finish (pc + size) fall
  return decide (base.toNat + bytes.length ≤ 2 ^ 32 ∧ base ≤ pc ∧ pc.toNat + size.toNat ≤ target.toNat ∧
    (target = last ∨ target.toNat = endOf last) ∧
    endOf (finish target taken) = base.toNat + bytes.length)

def checkDecision (base : UInt32) (bytes : List UInt8) (decision : Decision) (pc := base) : Bool :=
  let fetch := image base bytes
  decide (fetchInst fetch pc = some (decision.kind.inst decision.left decision.right decision.offset)) &&
    validate fetch (pc + decision.offset) bytes.length decision.yes &&
    validate fetch (pc + decision.kind.size) bytes.length decision.no &&
    branchExtent base bytes decision.offset pc decision.kind.size

def inferDecision (base : UInt32) (bytes : List UInt8) (pc := base) : Option Decision := do
  let fetch := image base bytes
  let (kind, left, right, offset) ← branchInfo? (← fetchInst fetch pc)
  return ⟨kind, left, right, offset, ← inferExpr fetch (pc + offset) bytes.length,
    ← inferExpr fetch (pc + kind.size) bytes.length⟩

structure BoundedImplements (pc : UInt32) (bytes : List UInt8) (source : UInt32 → UInt32 → UInt32) : Prop where
  isolated : Bounded (image pc bytes) pc (fun regs => source (regs 10) (regs 11))
  loaded : ∀ fetch, Loaded fetch pc bytes → Bounded fetch pc (fun regs => source (regs 10) (regs 11))

def aligned (compressed : Bool) (addr : UInt32) : Prop :=
  addr.toNat % (if compressed then 2 else 4) = 0

theorem aligned_mask {compressed : Bool} {addr : UInt32} (ok : aligned compressed addr) :
    addr &&& 0xfffffffe = addr := by
  have even : addr.toNat % 2 = 0 := by
    cases compressed <;> simp [aligned] at ok <;> omega
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro index
  rw [Nat.testBit_and]
  by_cases small : index < 32
  · cases index with
    | zero => simp [Nat.testBit_zero, even]
    | succ index =>
      have ones : ∀ bit : Fin 31, Nat.testBit 0xfffffffe (bit.val + 1) = true := by decide +kernel
      rw [show (0xfffffffe : UInt32).toNat = 0xfffffffe from rfl, ones ⟨index, by omega⟩]
      simp
  · have high := Nat.lt_of_lt_of_le addr.toNat_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt small))
    simp [Nat.testBit_lt_two_pow high]

def AbiReturns (compressed : Bool) (fetch : Fetch) (pc : UInt32) (source : UInt32 → UInt32 → UInt32) : Prop :=
  ∃ bound : Nat, ∀ regs : Reg → UInt32, aligned compressed (regs 1) →
    ∃ steps : Nat, 0 < steps ∧ steps ≤ bound ∧ ∀ (allowed : Writable) (data : Bytes),
      ∃ final : State, RV32Memory.run fetch allowed steps ⟨⟨pc, regs⟩, data⟩ = some ⟨final, data⟩ ∧
        final.pc = regs 1 ∧ aligned compressed final.pc ∧ final.read 10 = source (regs 10) (regs 11) ∧
        ∀ reg, temporary reg = false → final.read reg = (State.mk pc regs).read reg

theorem BoundedImplements.abi {pc : UInt32} {bytes : List UInt8} {source : UInt32 → UInt32 → UInt32}
    (impl : BoundedImplements pc bytes source) (compressed : Bool) {fetch : Fetch}
    (mapped : Loaded fetch pc bytes) : AbiReturns compressed fetch pc source := by
  obtain ⟨bound, runs⟩ := impl.loaded fetch mapped
  refine ⟨bound, fun regs link => ?_⟩
  obtain ⟨steps, positive, limit, run⟩ := runs regs
  refine ⟨steps, positive, limit, fun allowed data => ?_⟩
  obtain ⟨final, ran, returned, answer, frame⟩ := run allowed data
  rw [aligned_mask link] at returned
  refine ⟨final, ran, returned, returned.symm ▸ link, answer, fun reg keep => ?_⟩
  simp only [State.read, frame reg keep]

def widthCheck (compressed : Bool) (bytes : List UInt8) : Bool :=
  if compressed then bytes.length % 2 == 0 else
    bytes.length % 4 == 0 && (List.range (bytes.length / 4)).all fun index =>
      match bytes[4 * index]? with
      | some byte => byte.toNat % 4 == 3 && byte.toNat % 32 != 31
      | none => false

structure Placed (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (source : UInt32 → UInt32 → UInt32) : Prop where
  entry : aligned compressed pc
  widths : widthCheck compressed bytes = true
  fits : pc.toNat + bytes.length ≤ 2^32
  witness : Loaded (image pc bytes) pc bytes
  execution : BoundedImplements pc bytes source
  returns : ∀ fetch, Loaded fetch pc bytes → AbiReturns compressed fetch pc source

theorem BoundedImplements.place {pc : UInt32} {bytes : List UInt8} {source : UInt32 → UInt32 → UInt32}
    (impl : BoundedImplements pc bytes source) {compressed : Bool} (entry : aligned compressed pc)
    (widths : widthCheck compressed bytes = true)
    (fits : pc.toNat + bytes.length ≤ 2^32) : Placed compressed pc bytes source :=
  ⟨entry, widths, fits, image_loaded fits, impl, fun _ mapped => impl.abi compressed mapped⟩

def FirstExitResult (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ bound : Nat, ∀ regs : Reg → UInt32, aligned compressed (regs 1) → image pc bytes (regs 1) = none →
    ∃ steps : Nat, 0 < steps ∧ steps ≤ bound ∧ ∀ fetch, Loaded fetch pc bytes →
      ∀ (allowed : Writable) (data : Bytes), ∃ final : State,
        RV32Memory.run fetch allowed steps ⟨⟨pc, regs⟩, data⟩ = some ⟨final, data⟩ ∧
        final.pc = regs 1 ∧ final.read 10 = result regs ∧
        (∀ reg, temporary reg = false → final.read reg = (State.mk pc regs).read reg) ∧
        ∀ index, index < steps → ∃ middle inst,
          RV32Memory.run fetch allowed index ⟨⟨pc, regs⟩, data⟩ = some ⟨middle, data⟩ ∧
          middle.pc ≠ regs 1 ∧ fetchInst (image pc bytes) middle.pc = some inst ∧
          fetchInst fetch middle.pc = some inst

theorem Bounded.firstExit {pc : UInt32} {bytes : List UInt8} {result : (Reg → UInt32) → UInt32}
    {compressed : Bool} (impl : Bounded (image pc bytes) pc result) : FirstExitResult compressed pc bytes result := by
  obtain ⟨bound, runs⟩ := impl
  refine ⟨bound, fun regs link outside => ?_⟩
  obtain ⟨steps, positive, limit, run⟩ := runs regs
  refine ⟨steps, positive, limit, fun fetch mapped allowed data => ?_⟩
  obtain ⟨final, ran, returned, answer, frame⟩ := run (fun _ => false) data
  refine ⟨final, run_loaded mapped ran allowed, returned.trans (aligned_mask link), answer,
    fun reg keep => ?_, fun index earlier => ?_⟩
  · simp only [State.read, frame reg keep]
  · obtain ⟨middle, inst, prefixRun, decoded, actual⟩ := prefix_loaded mapped ran earlier allowed
    refine ⟨middle, inst, prefixRun, ?_, decoded, actual⟩
    intro reached
    rw [reached] at decoded
    by_cases even : (regs 1).toNat % 2 = 0 <;>
      simp [fetchInst, halfword, outside, even, guard, failure, Alternative.failure, Option.bind] at decoded

def FirstExit (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (source : UInt32 → UInt32 → UInt32) : Prop :=
  FirstExitResult compressed pc bytes (fun regs => source (regs 10) (regs 11))

theorem Placed.firstExit {pc : UInt32} {bytes : List UInt8} {source : UInt32 → UInt32 → UInt32}
    {compressed : Bool} (placed : Placed compressed pc bytes source) : FirstExit compressed pc bytes source :=
  placed.execution.isolated.firstExit

theorem FirstExitResult.agree {pc : UInt32} {bytes : List UInt8} {left right : (Reg → UInt32) → UInt32}
    {compressed : Bool} (first : FirstExitResult compressed pc bytes left)
    (second : FirstExitResult compressed pc bytes right) {fetch : Fetch} (mapped : Loaded fetch pc bytes)
    (regs : Reg → UInt32) (alignedLink : aligned compressed (regs 1))
    (outside : image pc bytes (regs 1) = none) : left regs = right regs := by
  obtain ⟨_, runLeft⟩ := first
  obtain ⟨_, runRight⟩ := second
  obtain ⟨steps, _, _, execLeft⟩ := runLeft regs alignedLink outside
  obtain ⟨count, _, _, execRight⟩ := runRight regs alignedLink outside
  obtain ⟨lhs, ranLeft, exitLeft, valueLeft, _, beforeLeft⟩ := execLeft fetch mapped (fun _ => false) (fun _ => 0)
  obtain ⟨rhs, ranRight, exitRight, valueRight, _, beforeRight⟩ := execRight fetch mapped (fun _ => false) (fun _ => 0)
  rcases Nat.lt_trichotomy steps count with earlier | same | later
  · obtain ⟨_, _, ran, distinct, _⟩ := beforeRight steps earlier
    cases Option.some.inj (ran.symm.trans ranLeft)
    exact False.elim (distinct exitLeft)
  · subst count
    cases Option.some.inj (ranLeft.symm.trans ranRight)
    exact valueLeft.symm.trans valueRight
  · obtain ⟨_, _, ran, distinct, _⟩ := beforeLeft count later
    cases Option.some.inj (ran.symm.trans ranRight)
    exact False.elim (distinct exitRight)

theorem FirstExit.unique {pc : UInt32} {bytes : List UInt8} {left right : UInt32 → UInt32 → UInt32}
    {compressed : Bool} (first : FirstExit compressed pc bytes left) (second : FirstExit compressed pc bytes right)
    {fetch : Fetch} (mapped : Loaded fetch pc bytes) {link : UInt32}
    (alignedLink : aligned compressed link) (outside : image pc bytes link = none) : left = right := by
  funext arg other
  let regs : Reg → UInt32 := fun reg => if reg = 10 then arg else if reg = 11 then other else link
  exact FirstExitResult.agree first second mapped regs alignedLink outside

theorem Implements.toBounded {pc : UInt32} {bytes : List UInt8} {source : UInt32 → UInt32 → UInt32}
    (impl : Implements pc bytes source) : BoundedImplements pc bytes source :=
  ⟨Refines.bounded impl, fun _ mapped => (impl.loaded mapped).bounded⟩

theorem decision_correct {base pc : UInt32} {bytes : List UInt8} {decision : Decision}
    (checked : checkDecision base bytes decision pc = true) :
    Bounded (image base bytes) pc decision.eval := by
  simp only [checkDecision, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨decoded, yes⟩, no⟩, _⟩ := checked
  exact branch_correct decoded (compile_correct yes).bounded (compile_correct no).bounded

def scanUntil (stop : Inst → Bool) (fetch : Fetch) (pc : UInt32) : Nat → Option (List Assignment)
  | 0 => none
  | fuel + 1 => do
    let inst ← fetchInst fetch pc
    if stop inst then return []
    let assign ← assign? inst
    return assign :: (← scanUntil stop fetch (pc + width assign.action) fuel)

def scanPrefix := scanUntil (fun inst => (branchInfo? inst).isSome)

def inferPrefix (pc : UInt32) (bytes : List UInt8) := scanPrefix (image pc bytes) pc bytes.length

def checkPrefix (pc : UInt32) (bytes : List UInt8) (block : List Assignment) (decision : Decision) : Bool :=
  RV32Block.check (image pc bytes) pc block && block.all scalar &&
    checkDecision pc bytes decision (finish pc block)

theorem prefix_source_correct (pc : UInt32) (bytes : List UInt8) (source : UInt32 → UInt32 → UInt32)
    (block : List Assignment) (decision : Decision) (checked : checkPrefix pc bytes block decision = true)
    (same : ∀ regs, decision.eval (blockRegs block regs) = source (regs 10) (regs 11)) :
    BoundedImplements pc bytes source := by
  simp only [checkPrefix, Bool.and_eq_true] at checked
  have ran := (decision_correct checked.2).prepend checked.1.1 checked.1.2
  simp only [same] at ran
  exact ⟨ran, fun _ mapped => ran.loaded mapped⟩

theorem branch_source_correct (pc : UInt32) (bytes : List UInt8) (source : UInt32 → UInt32 → UInt32)
    (decision : Decision) (checked : checkDecision pc bytes decision = true)
    (same : ∀ regs, decision.eval regs = source (regs 10) (regs 11)) : BoundedImplements pc bytes source :=
  prefix_source_correct pc bytes source [] decision checked same

end LeanNative.RV32Scalar
