import LeanNative.Semantics.RV32Call

set_option autoImplicit false

namespace LeanNative.RV32Call

open RV32Leaf RV32Scalar RV32Memory

abbrev Sections := List (UInt32 × List UInt8)

def Mapped (fetch : Fetch) : Sections → Prop
  | [] => True
  | (pc, bytes) :: rest => Loaded fetch pc bytes ∧ Mapped fetch rest

def overlay : Sections → Fetch
  | [] => fun _ => none
  | (pc, bytes) :: rest => fun addr => image pc bytes addr <|> overlay rest addr

def covers (fetch : Fetch) : Sections → Bool
  | [] => true
  | (pc, bytes) :: rest => contains fetch pc bytes && covers fetch rest

theorem covers_mapped {fetch : Fetch} {sections : Sections} (ok : covers fetch sections = true) :
    Mapped fetch sections := by
  induction sections with
  | nil => trivial
  | cons piece rest ih =>
    obtain ⟨pc, bytes⟩ := piece
    simp only [covers, Bool.and_eq_true] at ok
    exact ⟨contains_loaded ok.1, ih ok.2⟩

def Access (allowed : Writable) : Nat → UInt32 → Prop
  | 0, _ => True
  | depth + 1, sp => wordAllowed allowed (slot sp) = true ∧ Access allowed depth (sp + 0xfffffff0)

def Framed (depth : Nat) (sp : UInt32) (initial final : Bytes) : Prop :=
  ∀ addr : UInt32, addr.toNat + 16 * depth < sp.toNat ∨ sp.toNat ≤ addr.toNat →
    final addr = initial addr

theorem frame_push {depth : Nat} {sp link : UInt32} {initial final : Bytes}
    (alignment : sp.toNat % 16 = 0) (room : 16 ≤ sp.toNat)
    (child : Framed depth (sp + 0xfffffff0) (RV32Word.store initial (slot sp) link) final) :
    RV32Word.load final (slot sp) = link ∧ Framed (depth + 1) sp initial final := by
  obtain ⟨base, _, top⟩ := slot_bounds alignment room
  have size := sp.toNat_lt
  have span (offset : UInt32) (small : offset.toNat < 4) :
      (slot sp + offset).toNat = (slot sp).toNat + offset.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have one := span 1 (by decide)
  have two := span 2 (by decide)
  have three := span 3 (by decide)
  change (slot sp + 1).toNat = (slot sp).toNat + 1 at one
  change (slot sp + 2).toNat = (slot sp).toNat + 2 at two
  change (slot sp + 3).toNat = (slot sp).toNat + 3 at three
  constructor
  · refine Eq.trans (RV32Word.load_congr ?_ ?_ ?_ ?_) (RV32Word.load_store initial (slot sp) link)
    all_goals apply child; right; omega
  intro addr outside
  rw [child addr (by omega)]
  apply RV32Word.store_other <;> intro same <;> subst addr <;> omega

inductive Chain : UInt32 → Sections → Nat → Fn → Prop where
  | leaf {pc bytes fn} (placed : Placed false pc bytes fn) : Chain pc [(pc, bytes)] 0 fn
  | push {pc bytes target sections depth fn child}
      (tail : Chain target sections depth child)
      (valid : check pc bytes target (adjustment pc bytes) = true)
      (source : ∀ left right, fn left right = child left right + adjustment pc bytes) :
      Chain pc ((pc, bytes) :: sections) (depth + 1) fn

def Runs (pc : UInt32) (sections : Sections) (depth : Nat) (fn : Fn) : Prop :=
  ∀ fetch, Mapped fetch sections → ∃ bound : Nat, ∀ regs : Reg → UInt32,
    aligned false (regs 1) → (regs 2).toNat % 16 = 0 → 16 * depth ≤ (regs 2).toNat →
    ∃ steps, 7 * depth < steps ∧ steps ≤ bound ∧ ∀ (data : Bytes) (allowed : Writable),
      Access allowed depth (regs 2) → ∃ (final : State) (result : Bytes),
        RV32Memory.run fetch allowed steps ⟨⟨pc, regs⟩, data⟩ = some ⟨final, result⟩ ∧
        final.pc = regs 1 ∧ final.read 10 = fn (regs 10) (regs 11) ∧
        (∀ reg, temporary reg = false → final.read reg = (State.mk pc regs).read reg) ∧
        Framed depth (regs 2) data result

theorem Chain.runs {pc sections depth fn} (chain : Chain pc sections depth fn) :
    Runs pc sections depth fn := by
  induction chain with
  | leaf placed =>
    intro fetch mapped
    obtain ⟨bound, runs⟩ := placed.returns fetch mapped.1
    refine ⟨bound, fun regs link _ _ => ?_⟩
    obtain ⟨steps, positive, limit, run⟩ := runs regs link
    refine ⟨steps, positive, limit, fun data allowed _ => ?_⟩
    obtain ⟨final, ran, returned, _, value, saved⟩ := run allowed data
    exact ⟨final, data, ran, returned, value, saved, fun _ _ => rfl⟩
  | @push pc bytes target sections depth fn child tail valid source ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨_, _, _, alignedResume, alloc⟩, save⟩, call, adjust⟩, restore⟩, release, ret⟩ := valid
    intro fetch mapped
    obtain ⟨bound, runs⟩ := ih fetch mapped.2
    refine ⟨bound + 7, fun regs link alignment room => ?_⟩
    obtain ⟨base, childAlign, _⟩ := slot_bounds alignment (by omega)
    have space : 16 * depth ≤ (regs 2 + 0xfffffff0).toNat := by omega
    obtain ⟨fuel, positive, limit, run⟩ := runs (enter pc regs) alignedResume childAlign space
    refine ⟨3 + fuel + 4, by omega, by omega, fun data allowed access => ?_⟩
    obtain ⟨mid, result, ran, pos, answer, frame, memory⟩ :=
      run (RV32Word.store data (slot (regs 2)) (regs 1)) allowed access.2
    obtain ⟨intact, outside⟩ := frame_push alignment (by omega) memory
    have stack : mid.read 2 = regs 2 + 0xfffffff0 := frame 2 (by decide)
    change mid.pc = resumePC pc at pos
    rw [← pos] at adjust restore release ret
    have pre := prologue regs data alloc save call access.1
    obtain ⟨final, post, returned, value, ra, sp, other⟩ :=
      epilogue_loaded mid result _ _ intact stack link adjust restore release ret access.1
    refine ⟨final, result, ?_, returned, value.trans (by rw [answer, source]; rfl), ?_, outside⟩
    · rw [← RV32Permissions.run_same] at pre post ran ⊢
      rw [Nat.add_assoc, RV32Permissions.run_append (RV32Permissions.run_loaded mapped.1 pre).1,
        RV32Permissions.run_append ran]
      exact (RV32Permissions.run_loaded mapped.1 post).1
    intro reg keep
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

def Layout (sections : Sections) : Prop :=
  (∀ part ∈ sections, part.1.toNat % 4 = 0 ∧ part.1.toNat + part.2.length ≤ 2^32) ∧
  sections.Pairwise (fun left right => left.1.toNat + left.2.length ≤ right.1.toNat ∨
    right.1.toNat + right.2.length ≤ left.1.toNat)

structure Nested (pc : UInt32) (sections : Sections) (depth : Nat) (fn : Fn) : Prop where
  layout : Layout sections
  witness : Mapped (overlay sections) sections
  execution : ∀ fetch, Mapped fetch sections → ∃ bound : Nat, ∀ regs : Reg → UInt32,
    aligned false (regs 1) → (regs 2).toNat % 16 = 0 → 16 * depth ≤ (regs 2).toNat →
    ∃ steps, 7 * depth < steps ∧ steps ≤ bound ∧ ∀ (data : Bytes) (readable writable : Writable),
      Access (fun addr => readable addr && writable addr) depth (regs 2) →
      ∃ (final : State) (result : Bytes),
        RV32Permissions.run fetch readable writable steps ⟨⟨pc, regs⟩, data⟩ = some ⟨final, result⟩ ∧
        final.pc = regs 1 ∧ final.read 10 = fn (regs 10) (regs 11) ∧
        (∀ reg, temporary reg = false → final.read reg = (State.mk pc regs).read reg) ∧
        Framed depth (regs 2) data result ∧
        (RV32CopyRange.CodeBacked fetch writable data → RV32CopyRange.CodeBacked fetch writable result)

theorem nested_correct {pc sections depth fn} (chain : Chain pc sections depth fn)
    (layout : Layout sections) (joint : covers (overlay sections) sections = true) :
    Nested pc sections depth fn := by
  refine ⟨layout, covers_mapped joint, fun fetch mapped => ?_⟩
  obtain ⟨bound, runs⟩ := chain.runs fetch mapped
  refine ⟨bound, fun regs link alignment room => ?_⟩
  obtain ⟨steps, positive, limit, run⟩ := runs regs link alignment room
  refine ⟨steps, positive, limit, fun data readable writable access => ?_⟩
  obtain ⟨final, result, ran, returned, value, saved, memory⟩ := run data _ access
  rw [← RV32Permissions.run_same] at ran
  have widened := RV32Permissions.run_widen (moreRead := readable) (moreWrite := writable)
    (fun _ ok => (Bool.and_eq_true_iff.mp ok).1) (fun _ ok => (Bool.and_eq_true_iff.mp ok).2) ran
  exact ⟨final, result, widened, returned, value, saved, memory,
    fun backed => RV32Permissions.code_preserved backed widened⟩

end LeanNative.RV32Call
