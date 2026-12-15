import SchedulerTrace

namespace LeanRV32D.Functions.Scheduler

private theorem lowBits (pc : BitVec 32) :
    Sail.BitVec.access pc 0 = BitVec.ofBool ((pc.toNat % 4).testBit 0) ∧
    Sail.BitVec.access pc 1 = BitVec.ofBool ((pc.toNat % 4).testBit 1) := by
  have zero := Nat.testBit_mod_two_pow pc.toNat 2 0
  have one := Nat.testBit_mod_two_pow pc.toNat 2 1
  change (pc.toNat % 4).testBit 0 = pc.toNat.testBit 0 at zero
  change (pc.toNat % 4).testBit 1 = pc.toNat.testBit 1 at one
  constructor
  · rw [Sail.BitVec.access, getElem!_pos pc 0 (by decide), BitVec.getElem_eq_testBit_toNat, zero]
  · rw [Sail.BitVec.access, getElem!_pos pc 1 (by decide), BitVec.getElem_eq_testBit_toNat, one]

private theorem alignment (pc : BitVec 32) :
    is_aligned_vaddr (.Virtaddr pc) 4 = decide (Int.ofNat (pc.toNat % 4) = 0) := by
  change decide (Int.tmod (pc.toNat : Int) (↑(4 : Nat)) = 0) = decide (↑(pc.toNat % 4) = (0 : Int))
  rw [Int.ofNat_tmod]

theorem wideProfile (pc : BitVec 32) (compressed : Bool) (residue : pc.toNat % 4 = 0) :
    valid pc compressed = true ∧ is_aligned_vaddr (.Virtaddr pc) 4 = true := by
  rw [valid, (lowBits pc).1, (lowBits pc).2, alignment, residue]
  exact ⟨rfl, rfl⟩

theorem splitProfile (pc : BitVec 32) (residue : pc.toNat % 4 = 2) :
    valid pc true = true ∧ is_aligned_vaddr (.Virtaddr pc) 4 = false := by
  rw [valid, (lowBits pc).1, (lowBits pc).2, alignment, residue]
  exact ⟨rfl, rfl⟩

theorem baseProfile (halfword : BitVec 16) (compressed : Bool) (residue : halfword.toNat % 4 = 3) :
    base halfword compressed = true := by
  have tag : Sail.BitVec.extractLsb halfword 1 0 = 0b11#2 := by
    apply BitVec.eq_of_toNat_eq
    change (halfword.toNat >>> 0) % 4 = 3
    rw [Nat.shiftRight_zero, residue]
  rw [base, tag]
  rfl

theorem rvcTag (halfword : BitVec 16) (residue : halfword.toNat % 4 ≠ 3) :
    base halfword true = false := by
  have val : (Sail.BitVec.extractLsb halfword 1 0).toNat = halfword.toNat % 4 := by
    change (halfword.toNat >>> 0) % 4 = halfword.toNat % 4
    rw [Nat.shiftRight_zero]
  have lt : (Sail.BitVec.extractLsb halfword 1 0).toNat < 4 := by
    rw [val]; exact Nat.mod_lt _ (by decide)
  have ne : (Sail.BitVec.extractLsb halfword 1 0).toNat ≠ 3 := by rw [val]; exact residue
  have b : Sail.BitVec.extractLsb halfword 1 0 = 0b00#2 ∨
      Sail.BitVec.extractLsb halfword 1 0 = 0b01#2 ∨
      Sail.BitVec.extractLsb halfword 1 0 = 0b10#2 := by
    match h : (Sail.BitVec.extractLsb halfword 1 0).toNat with
    | 0 => exact .inl (BitVec.eq_of_toNat_eq h)
    | 1 => exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    | 2 => exact .inr (.inr (BitVec.eq_of_toNat_eq h))
    | 3 => exact absurd h ne
    | n + 4 =>
      rw [h] at lt
      exact absurd lt (Nat.not_lt.mpr (Nat.le_add_left 4 n))
  rcases b with eq | eq | eq <;> rw [base, eq] <;> rfl

open Lean in
run_cmd do
  for decl in [``lowBits, ``alignment, ``wideProfile, ``splitProfile, ``baseProfile, ``rvcTag] do
    let deps ← collectAxioms decl
    unless deps.all (fun dep => dep == ``propext || dep == ``Quot.sound) do
      throwError "unexpected axioms: {decl}: {deps}"
    logInfo m!"strict: {decl}: {deps}"

end LeanRV32D.Functions.Scheduler
