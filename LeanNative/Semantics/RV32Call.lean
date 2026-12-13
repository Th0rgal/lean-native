import LeanNative.Semantics.RV32MemoryLoaded
import LeanNative.Semantics.RV32PermissionsLocality

set_option autoImplicit false

namespace LeanNative.RV32Call

open RV32Leaf RV32Scalar RV32Memory

def slot (sp : UInt32) := sp + 0xfffffff0 + 12

theorem slot_bounds {sp : UInt32} (alignedStack : sp.toNat % 16 = 0) (room : 16 ≤ sp.toNat) :
    (sp + 0xfffffff0).toNat + 16 = sp.toNat ∧ (sp + 0xfffffff0).toNat % 16 = 0 ∧
    (slot sp).toNat + 4 = sp.toNat := by
  have size := sp.toNat_lt
  have frame : (sp + 0xfffffff0).toNat = sp.toNat - 16 := by
    rw [UInt32.toNat_add]
    change (sp.toNat + 4294967280) % 4294967296 = sp.toNat - 16
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [frame, slot, UInt32.toNat_add, frame]
  change _ ∧ _ ∧ (sp.toNat - 16 + 12) % 4294967296 + 4 = sp.toNat
  rw [Nat.mod_eq_of_lt (show sp.toNat - 16 + 12 < 4294967296 by omega)]
  exact ⟨by omega, by omega, by omega⟩

def word (code : Fetch) (pc : UInt32) (saving : Bool) : Bool :=
  decide (fetchInst code pc = none ∧ storeAt code pc = none ∧ stackAt code pc = none ∧
    loadAt code pc = none ∧ wordAt code pc = some ⟨saving, 2, 1, 12⟩)

def resumePC (pc : UInt32) := pc + 4 + 4 + 4

def check (pc : UInt32) (bytes : List UInt8) (target delta : UInt32) : Bool :=
  let code := image pc bytes
  let resumeAt := resumePC pc
  decide (pc.toNat % 4 = 0 ∧ bytes.length = 28 ∧ pc.toNat + bytes.length ≤ 2^32 ∧
    resumeAt.toNat % 4 = 0 ∧ fetchInst code pc = some (.immediate 2 2 0xfffffff0)) &&
  word code (pc + 4) true &&
  decide (fetchInst code (pc + 4 + 4) = some (.jal 1 (target - (pc + 4 + 4))) ∧
    fetchInst code resumeAt = some (.immediate 10 10 delta)) &&
  word code (resumeAt + 4) false &&
  decide (fetchInst code (resumeAt + 4 + 4) = some (.immediate 2 2 16) ∧
    fetchInst code (resumeAt + 4 + 4 + 4) = some (.jalr 0 1 0))

variable {code : Fetch} {pc target delta : UInt32} {allowed : Writable}

private theorem word_run {state : Machine} {saving : Bool} (fuel : Nat)
    (decoded : word code state.cpu.pc saving = true)
    (access : wordAllowed allowed (state.cpu.read 2 + 12) = true) :
    RV32Memory.run code allowed (fuel + 1) state = RV32Memory.run code allowed fuel
      (wordExec state ⟨saving, 2, 1, 12⟩) := by
  obtain ⟨nr, ns, nc, nl, op⟩ := of_decide_eq_true decoded
  exact word_next _ nr ns nc nl op access

def enter (pc : UInt32) (regs : Reg → UInt32) : Reg → UInt32 :=
  fun reg => if reg = 1 then resumePC pc else if reg = 2 then regs 2 + 0xfffffff0 else regs reg

theorem prologue (regs : Reg → UInt32) (data : Bytes)
    (alloc : fetchInst code pc = some (.immediate 2 2 0xfffffff0))
    (save : word code (pc + 4) true = true)
    (call : fetchInst code (pc + 4 + 4) = some (.jal 1 (target - (pc + 4 + 4))))
    (access : wordAllowed allowed (slot (regs 2)) = true) :
    RV32Memory.run code allowed 3 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨target, enter pc regs⟩, RV32Word.store data (slot (regs 2)) (regs 1)⟩ := by
  rw [reg_next _ (state := ⟨⟨pc, regs⟩, data⟩) alloc]
  let first : Machine := ⟨execute ⟨pc, regs⟩ (.immediate 2 2 0xfffffff0), data⟩
  rw [word_run (state := first) 1 save access,
    reg_next _ (state := wordExec first ⟨true, 2, 1, 12⟩) call]
  simp [RV32Memory.run, first, execute, wordExec, WordOp.address, State.write, State.read,
    slot]
  constructor
  · rw [UInt32.add_comm, UInt32.sub_add_cancel]
  funext reg
  by_cases one : reg = 1
  · subst reg; rfl
  by_cases two : reg = 2
  · subst reg; rfl
  simp [enter, one, two]

theorem epilogue_loaded (mid : State) (saved : Bytes) (sp link : UInt32)
    (intact : RV32Word.load saved (slot sp) = link)
    (stack : mid.read 2 = sp + 0xfffffff0) (alignedLink : aligned false link)
    (adjust : fetchInst code mid.pc = some (.immediate 10 10 delta))
    (restore : word code (mid.pc + 4) false = true)
    (release : fetchInst code (mid.pc + 4 + 4) = some (.immediate 2 2 16))
    (ret : fetchInst code (mid.pc + 4 + 4 + 4) = some (.jalr 0 1 0))
    (access : wordAllowed allowed (slot sp) = true) :
    ∃ final : State, RV32Memory.run code allowed 4 ⟨mid, saved⟩ =
      some ⟨final, saved⟩ ∧ final.pc = link ∧
      final.read 10 = mid.read 10 + delta ∧ final.read 1 = link ∧ final.read 2 = sp ∧
      ∀ reg, reg ≠ 1 → reg ≠ 2 → reg ≠ 10 → final.read reg = mid.read reg := by
  let first : Machine := ⟨execute mid (.immediate 10 10 delta), saved⟩
  let second := wordExec first ⟨false, 2, 1, 12⟩
  let third : Machine := ⟨execute second.cpu (.immediate 2 2 16), second.data⟩
  have pointer : mid.regs 2 = sp + 0xfffffff0 := stack
  have permitted : wordAllowed allowed (first.cpu.read 2 + 12) = true := by
    simpa [first, execute, State.write, State.read, pointer, slot] using access
  rw [reg_next _ (state := ⟨mid, saved⟩) adjust, word_run (state := first) 2 restore permitted,
    reg_next _ (state := second) release, reg_next _ (state := third) ret]
  refine ⟨_, rfl, ?_⟩
  simp [slot, UInt32.add_assoc] at intact
  simp [first, second, third, execute, wordExec, WordOp.address, State.write, State.read,
    pointer, intact, aligned_mask alignedLink, UInt32.add_assoc]
  intro reg notLink notStack notResult
  simp [notLink, notStack, notResult]

theorem epilogue (mid : State) (data : Bytes) (sp link : UInt32)
    (stack : mid.read 2 = sp + 0xfffffff0) (alignedLink : aligned false link)
    (adjust : fetchInst code mid.pc = some (.immediate 10 10 delta))
    (restore : word code (mid.pc + 4) false = true)
    (release : fetchInst code (mid.pc + 4 + 4) = some (.immediate 2 2 16))
    (ret : fetchInst code (mid.pc + 4 + 4 + 4) = some (.jalr 0 1 0))
    (access : wordAllowed allowed (slot sp) = true) :
    ∃ final : State, RV32Memory.run code allowed 4 ⟨mid, RV32Word.store data (slot sp) link⟩ =
      some ⟨final, RV32Word.store data (slot sp) link⟩ ∧ final.pc = link ∧
      final.read 10 = mid.read 10 + delta ∧ final.read 1 = link ∧ final.read 2 = sp ∧
      ∀ reg, reg ≠ 1 → reg ≠ 2 → reg ≠ 10 → final.read reg = mid.read reg :=
  epilogue_loaded mid _ sp link (RV32Word.load_store ..) stack alignedLink adjust restore release ret access

def contains (fetch : Fetch) : UInt32 → List UInt8 → Bool
  | _, [] => true
  | base, byte :: rest => decide (fetch base = some byte) && contains fetch (base + 1) rest
termination_by structural _ bytes => bytes

theorem contains_loaded {bytes : List UInt8} (checked : contains code pc bytes = true) :
    Loaded code pc bytes := by
  induction bytes generalizing pc with
  | nil => trivial
  | cons byte rest ih =>
    simp only [contains, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨checked.1, ih checked.2⟩

def join (pc : UInt32) (caller : List UInt8) (target : UInt32) (callee : List UInt8) : Fetch :=
  fun address => image pc caller address <|> image target callee address

def checkPair (pc : UInt32) (caller : List UInt8) (target : UInt32) (callee : List UInt8)
    (delta : UInt32) : Bool :=
  let fetch := join pc caller target callee
  check pc caller target delta && contains fetch pc caller && contains fetch target callee &&
    decide (image target callee (resumePC pc) = none ∧
      (pc.toNat + caller.length ≤ target.toNat ∨ target.toNat + callee.length ≤ pc.toNat))

abbrev Fn := UInt32 → UInt32 → UInt32

structure Implements (pc : UInt32) (caller : List UInt8) (target : UInt32) (callee : List UInt8)
    (fn : Fn) : Prop where
  witness : ∃ fetch, Loaded fetch pc caller ∧ Loaded fetch target callee
  layout : pc.toNat % 4 = 0 ∧ caller.length = 28 ∧ pc.toNat + caller.length ≤ 2^32 ∧
    aligned false target ∧ target.toNat + callee.length ≤ 2^32 ∧
    0 < callee.length ∧ widthCheck false callee = true ∧
    (pc.toNat + caller.length ≤ target.toNat ∨ target.toNat + callee.length ≤ pc.toNat)
  execution : ∃ bound : Nat, ∀ fetch, Loaded fetch pc caller → Loaded fetch target callee →
    ∀ regs : Reg → UInt32, aligned false (regs 1) → (regs 2).toNat % 16 = 0 → 16 ≤ (regs 2).toNat →
    ∃ steps, 7 < steps ∧ steps ≤ bound ∧ ∀ (data : Bytes) (readable writable : Writable),
      wordAllowed (fun address => readable address && writable address) (slot (regs 2)) = true →
      ∃ final : State, RV32Permissions.run fetch readable writable steps ⟨⟨pc, regs⟩, data⟩ =
        some ⟨final, RV32Word.store data (slot (regs 2)) (regs 1)⟩ ∧
        final.pc = regs 1 ∧ final.read 10 = fn (regs 10) (regs 11) ∧
        ∀ reg, temporary reg = false → final.read reg = (State.mk pc regs).read reg

theorem callee_nonempty {callee : List UInt8} {leaf : Fn}
    (placed : RV32Scalar.Placed false target callee leaf) : 0 < callee.length := by
  cases callee with
  | cons => exact Nat.succ_pos _
  | nil =>
    obtain ⟨_, runs⟩ := placed.firstExit
    obtain ⟨_, positive, _, run⟩ := runs (fun _ => target) placed.entry (by simp [image])
    obtain ⟨_, _, _, _, _, trace⟩ := run _ placed.witness (fun _ => false) (fun _ => 0)
    obtain ⟨_, _, start, outside, _⟩ := trace 0 positive
    cases Option.some.inj start
    exact False.elim (outside rfl)

theorem source_correct {caller callee : List UInt8} {fn leaf : Fn}
    (placed : RV32Scalar.Placed false target callee leaf)
    (valid : checkPair pc caller target callee delta = true)
    (source : ∀ left right, fn left right = leaf left right + delta) :
    Implements pc caller target callee fn := by
  simp only [checkPair, check, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨checked, hasCaller⟩, hasCallee⟩, outside, apart⟩ := valid
  obtain ⟨⟨⟨⟨⟨entry, extent, fits, resumeAligned, alloc⟩, save⟩, call, adjust⟩, restore⟩,
    release, ret⟩ := checked
  obtain ⟨bound, runs⟩ := placed.firstExit
  refine ⟨⟨_, contains_loaded hasCaller, contains_loaded hasCallee⟩,
    ⟨entry, extent, fits, placed.entry, placed.fits, callee_nonempty placed, placed.widths, apart⟩,
    bound + 7, ?_⟩
  intro fetch mapped loaded regs link _ _
  obtain ⟨fuel, positive, limit, run⟩ := runs (enter pc regs) resumeAligned outside
  refine ⟨3 + fuel + 4, by omega, by omega, ?_⟩
  intro data readable writable access
  let both := fun address => readable address && writable address
  have pre := prologue regs data alloc save call access
  rw [← RV32Permissions.run_same] at pre
  have before := (RV32Permissions.run_loaded mapped pre).1
  obtain ⟨mid, ran, pos, answer, frame, _⟩ := run fetch loaded both (RV32Word.store data (slot (regs 2)) (regs 1))
  rw [← RV32Permissions.run_same] at ran
  have stack : mid.read 2 = regs 2 + 0xfffffff0 := frame 2 (by decide)
  change mid.pc = resumePC pc at pos
  rw [← pos] at adjust restore release ret
  obtain ⟨final, post, returned, value, ra, sp, other⟩ := epilogue mid data _ _ stack link adjust restore release ret access
  rw [← RV32Permissions.run_same] at post
  refine ⟨final, ?_, returned, value.trans (by rw [answer, source]; rfl), ?_⟩
  · apply RV32Permissions.run_widen (readable := both) (writable := both)
      (fun _ ok => (Bool.and_eq_true_iff.mp ok).1) (fun _ ok => (Bool.and_eq_true_iff.mp ok).2)
    rw [Nat.add_assoc, RV32Permissions.run_append before, RV32Permissions.run_append ran]
    exact (RV32Permissions.run_loaded mapped post).1
  · intro reg keep
    by_cases one : reg = 1
    · subst reg; exact ra
    by_cases two : reg = 2
    · subst reg; exact sp
    have notResult : reg ≠ 10 := by
      intro same
      rw [same] at keep
      exact (by decide : temporary 10 ≠ false) keep
    rw [other reg one two notResult, frame reg keep]
    simp [State.read, enter, one, two]

def adjustment (pc : UInt32) (caller : List UInt8) : UInt32 :=
  match fetchInst (image pc caller) (resumePC pc) with
  | some (.immediate _ _ value) => value
  | _ => 0

theorem validate {caller callee : List UInt8} {fn leaf : Fn}
    (placed : RV32Scalar.Placed false target callee leaf)
    (valid : checkPair pc caller target callee (adjustment pc caller) = true)
    (source : ∀ left right, fn left right = leaf left right + adjustment pc caller) :
    Implements pc caller target callee fn := source_correct placed valid source

end LeanNative.RV32Call
