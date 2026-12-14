import LeanRV32D.SplitAccessUtils
import RamRoute

set_option autoImplicit false

namespace LeanNative.RV32Sail.Split

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions

def withinRegion {bits : Nat} (addr : BitVec bits) (bytes exponent : Nat) : Bool :=
  letI : BEq (BitVec bits) := ⟨fun lhs rhs => lhs.toNat == rhs.toNat⟩
  let mask : BitVec bits := ~~~(zero_extend (m := Sail.BitVec.length addr) (ones (n := exponent)))
  (addr &&& mask) == (BitVec.addInt addr (bytes -i 1) &&& mask)

def allowed (addr : BitVec 32) (width exponent : Nat) : Bool :=
  if width >b (2 ^i exponent) then false else withinRegion addr width exponent

def splitRead (physical : physaddr) (width granule : Nat) (policy : Splittability) : SailM (Int × Int) := do
  letI : BEq Int := ⟨fun lhs rhs => @decide (lhs = rhs) (Int.decEq lhs rhs)⟩
  let .Physaddr addr := physical
  if policy == .CannotSplit || (Int.tmod (BitVec.toNatInt addr) width == 0 ||
      allowed (Sail.BitVec.extractLsb addr (Functions.xlen -i 1) 0) width granule) then
    pure (1, width)
  else if sys_misaligned_byte_by_byte then pure (width, 1)
  else split_access addr width

theorem aligned (addr : BitVec 34) (width granule : Nat) (policy : Splittability)
    (alignedAddr : addr.toNat % width = 0) :
    splitRead (.Physaddr addr) width granule policy = pure (1, (width : Int)) := by
  have rem : Int.tmod (Sail.BitVec.toNatInt addr) width = 0 := by
    change Int.ofNat (addr.toNat % width) = 0
    rw [alignedAddr]; rfl
  simp only [splitRead, rem]
  cases policy <;> rfl

theorem order (count : Int) : misaligned_order count = (0, count - 1, 1) := by rfl

def plan (addr : BitVec 34) (width granule : Nat) (policy : Splittability) :
    SailM (Int × Int × Int × Int × Int) := do
  let (count, bytes) ← splitRead (.Physaddr addr) width granule policy
  pure (count, bytes, misaligned_order count)

theorem single (addr : BitVec 34) (width granule : Nat) (policy : Splittability)
    (alignedAddr : addr.toNat % width = 0) :
    plan addr width granule policy = pure (1, (width : Int), 0, 0, 1) := by
  unfold plan
  rw [aligned addr width granule policy alignedAddr]
  rfl

theorem boundaries (granule : Nat) (policy : Splittability) :
    plan 0x3fffffffc 4 granule policy = pure (1, 4, 0, 0, 1) ∧
    plan 0x20002 2 granule policy = pure (1, 2, 0, 0, 1) ∧ (0x20002#34).toNat % 4 ≠ 0 :=
  ⟨single _ _ _ _ (by decide), single _ _ _ _ (by decide), by decide⟩

def plannedRead (memory : Physical) (hart : BitVec 32) (addr : BitVec 34)
    (width granule : Nat) (policy : Splittability) : RamEffect.Output width := do
  let (count, bytes, first, last, stride) ← plan addr width granule policy
  if count = 1 ∧ bytes = (width : Int) ∧ first = 0 ∧ last = 0 ∧ stride = 1 then
    routedRead memory hart none addr width
  else throw Sail.Error.Exit

theorem planned_response (memory : Physical) (hart : BitVec 32) (addr : BitVec 34)
    {width : Nat} (granule : Nat) (policy : Splittability) (valid : width = 2 ∨ width = 4)
    (alignedAddr : addr.toNat % width = 0) (ordinary : Ordinary addr width) :
    plannedRead memory hart addr width granule policy = match answer memory (RamEffect.request addr width) with
      | .ok (value, _) => pure (value, ())
      | .error () => throw Sail.Error.Exit := by
  have positive : 0 < width := by omega
  unfold Ordinary at ordinary
  unfold plannedRead
  rw [single addr width granule policy alignedAddr]
  change (if (1 : Int) = 1 ∧ (width : Int) = width ∧ (0 : Int) = 0 ∧ (0 : Int) = 0 ∧ (1 : Int) = 1
    then routedRead memory hart none addr width else throw Sail.Error.Exit) = _
  rw [ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩]
  exact routed_response memory hart addr valid (by omega) (by omega)

theorem split_denied (memory : Physical) (hart : BitVec 32) :
    plan 0x20002 4 0 .CannotSplit = pure (1, 4, 0, 0, 1) ∧
    plan 0x20002 4 0 .CanSplit = pure (2, 2, 0, 1, 1) ∧
    plannedRead memory hart 0x20002 4 0 .CanSplit = throw Sail.Error.Exit := by
  have atAddr : Sail.BitVec.countTrailingZeros (0x20002 : BitVec 34) = 1 := by decide +kernel
  have atWidth : Sail.BitVec.countTrailingZeros (to_bits (l := 13) 4) = 2 := by decide +kernel
  have chunks : plan 0x20002 4 0 .CanSplit = pure (2, 2, 0, 1, 1) := by
    simp only [plan, splitRead, split_access, atAddr, atWidth]
    rfl
  refine ⟨rfl, chunks, ?_⟩
  unfold plannedRead
  rw [chunks]
  rfl

end LeanNative.RV32Sail.Split
