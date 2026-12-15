import LeanNative.Semantics.RV32MemoryLoaded

set_option autoImplicit false

namespace LeanNative.RV32Permissions

open RV32Leaf RV32Scalar RV32Memory RV32CopyRange

def mappedStep (fetch rom : Fetch) (readable writable : Writable) (state : Machine) : Option Machine := do
  if let some next := step fetch readable writable state then return next
  let load ← compactAt fetch state.cpu.pc
  let word ← readOnlyWord rom writable (load.address state.cpu)
  return ⟨{ state.cpu.write load.dst word with pc := state.cpu.pc + 2 }, state.data⟩

def mappedRun (fetch rom : Fetch) (readable writable : Writable) : Nat → Machine → Option Machine
  | 0, state => some state
  | fuel + 1, state =>
    (mappedStep fetch rom readable writable state).bind (mappedRun fetch rom readable writable fuel)

variable {fetch rom src romSrc : Fetch} {readable writable moreRead moreWrite : Writable}
  {start middle final : Machine} {fuel first second : Nat}

theorem lift_mapped (ran : run fetch readable writable fuel start = some final) (rom : Fetch) :
    mappedRun fetch rom readable writable fuel start = some final := by
  induction fuel generalizing start with
  | zero => exact ran
  | succ fuel ih =>
    rw [run] at ran
    cases next : step fetch readable writable start <;> simp [next] at ran
    simp [mappedRun, mappedStep, next, ih ran]

theorem mapped_append (ran : mappedRun fetch rom readable writable first start = some middle) (second : Nat) :
    mappedRun fetch rom readable writable (first + second) start =
      mappedRun fetch rom readable writable second middle := by
  induction first generalizing start with
  | zero => simp [mappedRun] at ran; simp [ran]
  | succ first ih =>
    rw [Nat.succ_add, mappedRun]; rw [mappedRun] at ran
    cases next : mappedStep fetch rom readable writable start <;> simp [next] at ran ⊢
    exact ih ran

private theorem compact_step_none {load : Load} (decoded : compactAt fetch start.cpu.pc = some load)
    (read write : Writable) : step fetch read write start = none := by
  by_cases even : start.cpu.pc.toNat % 2 = 0
  · cases h : halfword fetch start.cpu.pc with
    | none => simp [compactAt, even, h, guard] at decoded
    | some half =>
      have bits : half % 4 = 0 := by
        by_cases bad : half % 4 = 0
        · exact bad
        · simp [compactAt, even, h, bad, guard, failure] at decoded
      have ns : half % 128 ≠ 35 := by omega
      have nl : half % 128 ≠ 3 := by omega
      simp [step, RV32Leaf.step, fetchInst, decode16, storeAt, stackAt, loadAt, wordAt,
        even, h, bits, ns, nl, guard, failure]
  · simp [compactAt, even, guard, failure] at decoded

private theorem readOnly_widen (protectedBytes : ∀ p, rom p ≠ none → moreWrite p = false)
    {addr value : UInt32} (read : readOnlyWord rom writable addr = some value) :
    readOnlyWord rom moreWrite addr = some value := by
  cases h : wordAllowed (fun p => !writable p) addr <;> simp [readOnlyWord, h, guard, failure] at read
  simp only [wordAllowed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨aligned, _⟩, _⟩, _⟩, _⟩ := h
  have bytes (p : UInt32) (ok : halfword rom p ≠ none) : moreWrite p = false ∧ moreWrite (p + 1) = false := by
    constructor <;> apply protectedBytes <;> intro missing <;> simp [halfword, missing] at ok
  cases lo : halfword rom addr <;> simp [lo] at read
  cases hi : halfword rom (addr + 2) <;> simp [hi] at read
  obtain ⟨p0, p1⟩ := bytes addr (by simp [lo]); obtain ⟨p2, p3⟩ := bytes (addr + 2) (by simp [hi])
  rw [UInt32.add_assoc] at p3; change moreWrite (addr + 3) = false at p3
  simpa [readOnlyWord, wordAllowed, aligned, p0, p1, p2, p3, guard, lo, hi] using read

theorem mappedRun_frame (ran : mappedRun fetch rom readable writable fuel start = some final)
    (address : UInt32) (off : writable address = false) : final.data address = start.data address := by
  induction fuel generalizing start with
  | zero => cases ran; rfl
  | succ fuel ih =>
    cases h : mappedStep fetch rom readable writable start <;> simp [mappedRun, h] at ran
    apply (ih ran).trans; unfold mappedStep at h
    cases hs : step fetch readable writable start with
    | some next =>
      have f := run_frame (show run fetch readable writable 1 start = some next by rw [run, hs]; rfl) address off
      simp [hs] at h; cases h; exact f
    | none =>
      simp [hs] at h
      cases dec : compactAt fetch start.cpu.pc <;> simp [dec] at h
      rename_i load; cases read : readOnlyWord rom writable (load.address start.cpu) <;> simp [read] at h
      cases h; rfl

theorem mappedRun_widen (reads : ∀ p, readable p = true → moreRead p = true)
    (writes : ∀ p, writable p = true → moreWrite p = true)
    (protectedBytes : ∀ p, rom p ≠ none → moreWrite p = false)
    (ran : mappedRun fetch rom readable writable fuel start = some final) :
    mappedRun fetch rom moreRead moreWrite fuel start = some final := by
  induction fuel generalizing start with
  | zero => exact ran
  | succ fuel ih =>
    cases h : mappedStep fetch rom readable writable start <;> simp [mappedRun, h] at ran
    rename_i mid; rw [mappedRun]
    suffices mappedStep fetch rom moreRead moreWrite start = some mid from by rw [this]; exact ih ran
    cases hs : step fetch readable writable start with
    | some next =>
      have wider := run_widen reads writes (show run fetch readable writable 1 start = some next by rw [run, hs]; rfl)
      rw [run] at wider; cases hw : step fetch moreRead moreWrite start <;> simp [hw, run] at wider
      simp [mappedStep, hs] at h; cases h; simp [mappedStep, hw, wider]
    | none =>
      simp [mappedStep, hs] at h
      cases dec : compactAt fetch start.cpu.pc <;> simp [dec] at h
      rename_i load; cases read : readOnlyWord rom writable (load.address start.cpu) <;> simp [read] at h
      have hnone := compact_step_none dec moreRead moreWrite
      simp [mappedStep, hnone, dec, readOnly_widen protectedBytes read, h]

theorem code_preserved_mapped (backed : CodeBacked fetch writable start.data)
    (ran : mappedRun fetch rom readable writable fuel start = some final) :
    CodeBacked fetch writable final.data := fun addr byte mapped =>
  let ⟨off, val⟩ := backed addr byte mapped; ⟨off, (mappedRun_frame ran addr off).trans val⟩

private theorem compactAt_ext (mapped : Extends src fetch) {pc : UInt32} {load : Load}
    (dec : compactAt src pc = some load) : compactAt fetch pc = some load := by
  by_cases even : pc.toNat % 2 = 0
  · cases h : halfword src pc with
    | none => simp [compactAt, even, h, guard] at dec
    | some half => simpa [compactAt, even, h, halfword_ext mapped h] using dec
  · simp [compactAt, even, guard, failure] at dec

private theorem readOnlyWord_ext (mapped : Extends romSrc rom) {addr word : UInt32}
    (read : readOnlyWord romSrc writable addr = some word) : readOnlyWord rom writable addr = some word := by
  cases h : wordAllowed (fun p => !writable p) addr <;> simp [readOnlyWord, h, guard, failure] at read
  cases lo : halfword romSrc addr <;> simp [lo] at read
  cases hi : halfword romSrc (addr + 2) <;> simp [hi] at read
  simpa [readOnlyWord, h, guard, halfword_ext mapped lo, halfword_ext mapped hi] using read

theorem mappedStep_extends (mapped : Extends src fetch) (romMapped : Extends romSrc rom)
    (ran : mappedStep src romSrc readable writable start = some final) :
    mappedStep fetch rom readable writable start = some final := by
  cases hs : step src readable writable start with
  | some next => simp [mappedStep, hs] at ran; cases ran; simp [mappedStep, (step_extends mapped hs).2]
  | none =>
    simp [mappedStep, hs] at ran
    cases dec : compactAt src start.cpu.pc <;> simp [dec] at ran
    rename_i load; cases read : readOnlyWord romSrc writable (load.address start.cpu) <;> simp [read] at ran
    have dec' := compactAt_ext mapped dec; have hnone := compact_step_none dec' readable writable
    simp [mappedStep, hnone, dec', readOnlyWord_ext romMapped read, ran]

theorem mappedRun_extends (mapped : Extends src fetch) (romMapped : Extends romSrc rom)
    (ran : mappedRun src romSrc readable writable fuel start = some final) :
    mappedRun fetch rom readable writable fuel start = some final := by
  induction fuel generalizing start with
  | zero => exact ran
  | succ fuel ih =>
    rw [mappedRun] at ran
    cases first : mappedStep src romSrc readable writable start <;> simp [first] at ran
    rw [mappedRun, mappedStep_extends mapped romMapped first, Option.bind_some]; exact ih ran

theorem mappedRun_loaded {pc romPc : UInt32} {bytes romBytes : List UInt8}
    (mapped : Loaded fetch pc bytes) (romMapped : Loaded rom romPc romBytes)
    (ran : mappedRun (image pc bytes) (image romPc romBytes) readable writable fuel start = some final) :
    mappedRun fetch rom readable writable fuel start = some final :=
  mappedRun_extends (image_ext mapped) (image_ext romMapped) ran

end LeanNative.RV32Permissions
