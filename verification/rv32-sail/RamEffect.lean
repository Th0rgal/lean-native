import LeanRV32D.Mem

set_option autoImplicit false

open Sail Sail.ArchSem
namespace LeanRV32D.RamEffect
open Functions

def request (address : BitVec 34) (width : Nat) : MemRequest where
  accessKind := access_kind.AK_Read (.Read_plain, .InstructionFetch ())
  address := address
  addressSpace := ()
  size := width
  numTag := 0

abbrev Reply (width : Nat) := Except Unit (BitVec (8 * width) × BitVec 0)
abbrev Output (width : Nat) := SailM (BitVec (8 * width) × Unit)

def resumeRead {width : Nat} (reply : Reply width) : Output width :=
  match reply with
  | .ok (value, _) => .pure (from_bytes_le (bitvec_to_vecbytes value), ())
  | .error () => .impure (.inl (.error .Exit)) Empty.elim

theorem fetchFlags : read_kind_of_flags false false false = pure read_kind.Read_plain := by rfl

def instructionRead (address : BitVec 34) (width : Nat) : Output width := do
  let kind ← read_kind_of_flags false false false
  read_ram kind (.InstructionFetch ()) (.Physaddr address) width false

theorem flaggedRead (address : BitVec 34) (width : Nat) :
    instructionRead address width = read_ram .Read_plain (.InstructionFetch ()) (.Physaddr address) width false := by
  unfold instructionRead
  rw [fetchFlags]
  rfl

theorem rawRead (address : BitVec 34) (width : Nat) :
    read_ram .Read_plain (.InstructionFetch ()) (.Physaddr address) width false =
      FreeM.impure (.inl (.ok (.memRead (request address width)))) (resumeRead (width := width)) := by
  apply congrArg (fun next : Reply width → Output width =>
    (FreeM.impure (.inl (.ok (.memRead (request address width)))) next : Output width))
  funext reply
  cases reply with
  | ok pair => cases pair; rfl
  | error abort => cases abort; rfl

theorem denied (width : Nat) : resumeRead (width := width) (.error ()) =
    FreeM.impure (.inl (.error .Exit)) Empty.elim := by rfl

private def put {size : Nat} (base word : BitVec size) (lo : Nat) :=
  Sail.BitVec.updateSubrange' base lo 8 (BitVec.setWidth 8 (word.extractLsb' lo 8))

private def maskOK (size lo : Nat) := ∀ index : Fin size,
  (~~~((BitVec.allOnes 8).zeroExtend size <<< lo)).getLsbD index.val =
    !(decide (lo ≤ index.val ∧ index.val < lo + 8))

private instance (size lo : Nat) : Decidable (maskOK size lo) := by unfold maskOK; infer_instance

private theorem bitPut {size : Nat} (base word : BitVec size) (lo pos : Nat) (bound : pos < size)
    (mask : maskOK size lo) :
    (put base word lo).getLsbD pos =
      if lo ≤ pos ∧ pos < lo + 8 then word.getLsbD pos else base.getLsbD pos := by
  unfold put Sail.BitVec.updateSubrange'
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, mask ⟨pos, bound⟩]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', decide_eq_true bound,
    decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le pos lo) bound), Bool.true_and]
  by_cases low : pos < lo
  · simp [low, Nat.not_le_of_lt low]
  have lower := Nat.le_of_not_lt low
  have offset : pos - lo < 8 ↔ pos < lo + 8 := by
    rw [← Nat.add_lt_add_iff_left (k := lo) (n := pos - lo), Nat.add_sub_of_le lower]
  by_cases high : pos < lo + 8 <;>
    simp [low, lower, offset, high, Nat.add_sub_of_le lower]

local macro "unrollBytes" count:num : tactic => `(tactic| (
  simp only [from_bytes_le, Id.run, bind, pure, forIn, forIn', IntRange.forIn']
  iterate $count
    rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
    simp only [bind, pure]
  rw [IntRange.forIn'.loop, dite_eq_right (by decide)]))

theorem round1 (word : BitVec 8) : from_bytes_le (n := 1) (bitvec_to_vecbytes word) = word := by
  unrollBytes 1
  change put 0 word 0 = word
  apply BitVec.eq_of_getLsbD_eq
  intro pos bound
  rw [bitPut _ _ _ _ bound (by decide), ite_eq_left ⟨Nat.zero_le _, bound⟩]

theorem round2 (word : BitVec 16) : from_bytes_le (n := 2) (bitvec_to_vecbytes word) = word := by
  unrollBytes 2
  change put (put 0 word 0) word 8 = word
  apply BitVec.eq_of_getLsbD_eq
  intro pos bound
  simp (disch := decide) only [bitPut _ _ _ _ bound]
  by_cases below : pos < 8
  · rw [ite_eq_right (fun test => Nat.not_le_of_lt below test.1), ite_eq_left ⟨Nat.zero_le _, below⟩]
  · rw [ite_eq_left ⟨Nat.le_of_not_lt below, bound⟩]

theorem round4 (word : BitVec 32) : from_bytes_le (n := 4) (bitvec_to_vecbytes word) = word := by
  unrollBytes 4
  change put (put (put (put 0 word 0) word 8) word 16) word 24 = word
  apply BitVec.eq_of_getLsbD_eq
  intro pos bound
  simp (disch := decide) only [bitPut _ _ _ _ bound]
  by_cases below24 : pos < 24
  · rw [ite_eq_right (fun test => Nat.not_le_of_lt below24 test.1)]
    by_cases below16 : pos < 16
    · rw [ite_eq_right (fun test => Nat.not_le_of_lt below16 test.1)]
      by_cases below8 : pos < 8
      · rw [ite_eq_right (fun test => Nat.not_le_of_lt below8 test.1), ite_eq_left ⟨Nat.zero_le _, below8⟩]
      · rw [ite_eq_left ⟨Nat.le_of_not_lt below8, below16⟩]
    · rw [ite_eq_left ⟨Nat.le_of_not_lt below16, below24⟩]
  · rw [ite_eq_left ⟨Nat.le_of_not_lt below24, bound⟩]

theorem success {width : Nat} (valid : width = 1 ∨ width = 2 ∨ width = 4)
    (value : BitVec (8 * width)) (tags : BitVec 0) :
    resumeRead (width := width) (.ok (value, tags)) = FreeM.pure (value, ()) := by
  change FreeM.pure (from_bytes_le (n := width) (bitvec_to_vecbytes value), ()) = _
  rcases valid with rfl | rfl | rfl
  · rw [round1]
  · rw [round2]
  · rw [round4]

theorem fetchRead (address : BitVec 34) {width : Nat} (valid : width = 1 ∨ width = 2 ∨ width = 4) :
    read_ram .Read_plain (.InstructionFetch ()) (.Physaddr address) width false =
      FreeM.impure (.inl (.ok (.memRead (request address width))))
        (fun reply : Reply width => match reply with
          | .ok (value, _) => FreeM.pure (value, ())
          | .error () => FreeM.impure (.inl (.error .Exit)) Empty.elim) := by
  rw [rawRead]
  apply congrArg (fun next : Reply width → Output width =>
    (FreeM.impure (.inl (.ok (.memRead (request address width)))) next : Output width))
  funext reply
  match reply with
  | .ok (value, tags) => exact success valid value tags
  | .error () => exact denied width

theorem xorBytes : bitvec_to_vecbytes (n := 4) 0x00e845b3#32 = #v[0xb3#8, 0x45#8, 0xe8#8, 0x00#8] := by rfl

theorem xorResponse : resumeRead (width := 4) (.ok (0x00e845b3#32, 0#0)) =
    FreeM.pure (0x00e845b3#32, ()) := success (.inr (.inr rfl)) _ _
end LeanRV32D.RamEffect
