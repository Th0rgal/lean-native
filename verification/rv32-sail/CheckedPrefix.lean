import PmaRead

set_option autoImplicit false

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions.StrictPma

namespace LeanNative.RV32Sail.Checked

abbrev Outcome (width : Nat) := Result (BitVec (8 * width) × Unit) (physaddr × ExceptionType)
abbrev Loop (width : Nat) := Int → Int → SailME (Outcome width) (Outcome width)

def prefixRead (addr : physaddr) (width : Nat) (check : SailM Status) (loop : Loop width) :
    SailM (Outcome width) := SailME.run do
  let info ← ((do
    match ← check with
    | .Ok info => pure info
    | .Err err => SailME.throw (.Err (addr, err) : Outcome width)) :
    SailME (Outcome width) Phys_Mem_Access_Info)
  let (count, bytes) ← do Split.splitRead addr width info.granule_size_exp info.splittable
  loop count bytes

theorem grant_step (addr : BitVec 34) (width : Nat) (regions : List PMA_Region)
    (check : SailM Status) (loop : Loop width) (trace : ReadsRegions regions grant check) :
    ∃ next : List PMA_Region → SailM (Outcome width),
      prefixRead (.Physaddr addr) width check loop = .impure (.inl (.ok (.regRead .pma_regions none))) next ∧
      next regions = SailME.run (loop 1 width) := by
  cases trace with
  | step done =>
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [done]
    rfl

theorem enter (priv : Privilege) (addr : BitVec 34) (width : Nat) (regions : List PMA_Region)
    (loop : Loop width) (trace : ReadsRegions regions grant (fetch addr width)) :
    ∃ next : List PMA_Region → SailM (Outcome width),
      prefixRead (.Physaddr addr) width (Attributes.priority priv addr width) loop =
        .impure (.inl (.ok (.regRead .pma_regions none))) next ∧
      next regions = SailME.run (loop 1 width) := by
  apply grant_step
  obtain ⟨next, action, done⟩ := Attributes.respond priv addr width _ _ trace
  rw [action]
  exact ReadsRegions.step done

end LeanNative.RV32Sail.Checked
