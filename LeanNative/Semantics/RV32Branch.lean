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

def testBranch (onLess : Bool) (left right : Reg) (regs : Reg → UInt32) : Bool :=
  decide ((State.mk 0 regs).read left < (State.mk 0 regs).read right) == onLess

theorem branch_correct {fetch : Fetch} {pc offset : UInt32} {onLess : Bool} {left right : Reg}
    {yes no : (Reg → UInt32) → UInt32}
    (decoded : fetchInst fetch pc = some (.branch onLess left right offset))
    (taken : Bounded fetch (pc + offset) yes) (fall : Bounded fetch (pc + 4) no) :
    Bounded fetch pc (fun regs => if testBranch onLess left right regs then yes regs else no regs) := by
  obtain ⟨boundY, runY⟩ := taken
  obtain ⟨boundN, runN⟩ := fall
  refine ⟨max boundY boundN + 1, ?_⟩
  intro regs
  have next (allowed : Writable) (data : Bytes) (steps : Nat) :
      RV32Memory.run fetch allowed (steps + 1) ⟨⟨pc, regs⟩, data⟩ =
      RV32Memory.run fetch allowed steps
        ⟨⟨pc + (if testBranch onLess left right regs then offset else 4), regs⟩, data⟩ := by
    rw [reg_next _ decoded]; rfl
  cases choice : testBranch onLess left right regs with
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
  onLess : Bool
  left : Reg
  right : Reg
  offset : UInt32
  yes : Expr
  no : Expr

def Decision.eval (decision : Decision) (regs : Reg → UInt32) : UInt32 :=
  if testBranch decision.onLess decision.left decision.right regs then decision.yes.eval regs
  else decision.no.eval regs

def branchExtent (base : UInt32) (bytes : List UInt8) (offset : UInt32) (pc := base) : Bool := Id.run do
  let fetch := image base bytes
  let target := pc + offset
  let some fall := scan fetch (pc + 4) bytes.length | return false
  let some taken := scan fetch target bytes.length | return false
  let endOf := fun last => last.toNat + (if fetchInst fetch last = some (.jr 1) then 2 else 4)
  let last := finish (pc + 4) fall
  return decide (base.toNat + bytes.length ≤ 2 ^ 32 ∧ base ≤ pc ∧ pc.toNat + 4 ≤ target.toNat ∧
    (target = last ∨ target.toNat = endOf last) ∧
    endOf (finish target taken) = base.toNat + bytes.length)

def checkDecision (base : UInt32) (bytes : List UInt8) (decision : Decision) (pc := base) : Bool :=
  let fetch := image base bytes
  decide (fetchInst fetch pc = some (.branch decision.onLess decision.left decision.right decision.offset)) &&
    validate fetch (pc + decision.offset) bytes.length decision.yes &&
    validate fetch (pc + 4) bytes.length decision.no && branchExtent base bytes decision.offset pc

def inferDecision (base : UInt32) (bytes : List UInt8) (pc := base) : Option Decision := do
  let fetch := image base bytes
  let .branch onLess left right offset ← fetchInst fetch pc | none
  return ⟨onLess, left, right, offset, ← inferExpr fetch (pc + offset) bytes.length,
    ← inferExpr fetch (pc + 4) bytes.length⟩

structure BoundedImplements (pc : UInt32) (bytes : List UInt8) (source : UInt32 → UInt32 → UInt32) : Prop where
  isolated : Bounded (image pc bytes) pc (fun regs => source (regs 10) (regs 11))
  loaded : ∀ fetch, Loaded fetch pc bytes → Bounded fetch pc (fun regs => source (regs 10) (regs 11))

theorem Implements.toBounded {pc : UInt32} {bytes : List UInt8} {source : UInt32 → UInt32 → UInt32}
    (impl : Implements pc bytes source) : BoundedImplements pc bytes source :=
  ⟨Refines.bounded impl, fun _ mapped => (impl.loaded mapped).bounded⟩

theorem decision_correct {base pc : UInt32} {bytes : List UInt8} {decision : Decision}
    (checked : checkDecision base bytes decision pc = true) :
    Bounded (image base bytes) pc decision.eval := by
  simp only [checkDecision, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨decoded, yes⟩, no⟩, _⟩ := checked
  exact branch_correct decoded (compile_correct yes).bounded (compile_correct no).bounded

def scanPrefix (fetch : Fetch) (pc : UInt32) : Nat → Option (List Assignment)
  | 0 => none
  | fuel + 1 => do
    let inst ← fetchInst fetch pc
    if let .branch .. := inst then return []
    let assign ← assign? inst
    return assign :: (← scanPrefix fetch (pc + width assign.action) fuel)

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
