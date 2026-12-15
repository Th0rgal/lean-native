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

def onSingle (addr : BitVec 34) (width granule : Nat) (policy : Splittability)
    (next : RamEffect.Output width) : RamEffect.Output width := do
  let (count, bytes, first, last, stride) ← plan addr width granule policy
  if count = 1 ∧ bytes = (width : Int) ∧ first = 0 ∧ last = 0 ∧ stride = 1 then
    next
  else throw Sail.Error.Exit

theorem onSingle_eq (addr : BitVec 34) (width granule : Nat) (policy : Splittability)
    (next : RamEffect.Output width) (alignedAddr : addr.toNat % width = 0) :
    onSingle addr width granule policy next = next := by
  unfold onSingle
  rw [single addr width granule policy alignedAddr]
  change (if (1 : Int) = 1 ∧ (width : Int) = width ∧ (0 : Int) = 0 ∧ (0 : Int) = 0 ∧ (1 : Int) = 1
    then next else throw Sail.Error.Exit) = _
  rw [ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩]

def plannedRead (memory : Physical) (hart : BitVec 32) (addr : BitVec 34)
    (width granule : Nat) (policy : Splittability) : RamEffect.Output width :=
  onSingle addr width granule policy (routedRead memory hart none addr width)

theorem planned_eq (memory : Physical) (hart : BitVec 32) (addr : BitVec 34)
    (width granule : Nat) (policy : Splittability) (alignedAddr : addr.toNat % width = 0) :
    plannedRead memory hart addr width granule policy = routedRead memory hart none addr width :=
  onSingle_eq addr width granule policy _ alignedAddr

theorem planned_response (memory : Physical) (hart : BitVec 32) (addr : BitVec 34)
    {width : Nat} (granule : Nat) (policy : Splittability) (valid : width = 2 ∨ width = 4)
    (alignedAddr : addr.toNat % width = 0) (ordinary : Ordinary addr width) :
    plannedRead memory hart addr width granule policy = match answer memory (RamEffect.request addr width) with
      | .ok (value, _) => pure (value, ())
      | .error () => throw Sail.Error.Exit := by
  have positive : 0 < width := by omega
  unfold Ordinary at ordinary
  rw [planned_eq memory hart addr width granule policy alignedAddr]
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
  unfold plannedRead onSingle
  rw [chunks]
  rfl

open RV32Leaf RV32Words RV32Scalar

structure Config where
  hart : BitVec 32
  attributes : BitVec 34 → Nat → Nat × Splittability

def bits (memory : Physical) (config : Config) : ReadBits := fun addr width =>
  let (granule, policy) := config.attributes addr width
  match plannedRead memory config.hart addr width granule policy with
  | .pure (value, ()) => some value
  | _ => none

theorem bits_eq (memory : Physical) (config : Config) (addr : BitVec 34) (width : Nat)
    (valid : addr.toNat % width = 0) : bits memory config addr width =
      routedBits memory config.hart none addr width := by
  unfold bits
  simp only [planned_eq memory config.hart addr width _ _ valid]
  rfl

def AlignedWindow (resolve : Resolve) (ziccif : Bool) (pc : UInt32) : Prop :=
  pc.toNat % 2 = 0 →
    if pc.toNat % 4 = 0 ∧ ziccif = true then (resolve pc).toNat % 4 = 0
    else (resolve pc).toNat % 2 = 0 ∧ (resolve (pc + 2)).toNat % 2 = 0

theorem upper_aligned (pc : UInt32) (ziccif : Bool) : AlignedWindow upperMap ziccif pc := by
  intro even
  split
  · rw [upper_address]; omega
  · rw [upper_address, upper_address, UInt32.toNat_add, show (2 : UInt32).toNat = 2 by rfl]
    constructor <;> omega

def mappedWindow : ReadWindow := fun memory resolve fetch ziccif pc =>
  RoutedWindow memory resolve fetch ziccif pc ∧ AlignedWindow resolve ziccif pc

theorem decode_eq {memory : Physical} {resolve : Resolve} {fetch : Fetch} {ziccif : Bool} {pc : UInt32}
    (mapped : mappedWindow memory resolve fetch ziccif pc) (compressed : Bool) (config : Config)
    (tail : BitVec 32 → SailM instruction) : decodeReads compressed ziccif (bits memory config) resolve tail pc =
      decodeAt compressed fetch tail pc := by
  rw [← routed_decode compressed ziccif config.hart tail pc mapped.1.1 mapped.1.2]
  by_cases entry : pc.toNat % (if compressed then 2 else 4) = 0
  case neg => simp only [decodeReads, entry, ite_false]
  have even : pc.toNat % 2 = 0 := by cases compressed <;> simp at entry <;> omega
  have physical := mapped.2 even
  split at physical
  · rename_i full
    simp only [decodeReads, ite_eq_left full, bits_eq memory config _ _ physical]
  · rename_i halves
    simp only [decodeReads, halves, ite_false, bits_eq memory config _ _ physical.1,
      bits_eq memory config _ _ physical.2]

theorem reads {memory : Physical} {resolve : Resolve} {fetch : Fetch} {ziccif : Bool}
    {pc : UInt32} {count : Nat} (mapped : AtWords (mappedWindow memory resolve fetch ziccif) pc count)
    (compressed : Bool) (config : Config) (tail : BitVec 32 → SailM instruction) :
    AtWords (fun address => decodeReads compressed ziccif (bits memory config) resolve tail address =
      decodeAt compressed fetch tail address) pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih => exact ⟨decode_eq mapped.1 compressed config tail, ih mapped.2⟩

theorem linked {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes) :
    ScheduledResult bits mappedWindow compressed pc bytes (fun regs => invoke regs count 10 source) :=
  linked_schedule (reader := bits) (window := mappedWindow) ⟨0, fun _ _ => (0, .CanSplit)⟩
    (fun _ _ => ⟨_, upperMap, fun ziccif => AtWords.all (fun start =>
      ⟨⟨(upper_coherent _).window ziccif start, upper_ordinary start ziccif⟩,
        upper_aligned start ziccif⟩) _ _⟩) reads proof ok ending mapped

theorem bits_denied (memory : Physical) (config : Config) (addr : BitVec 34) (width : Nat)
    (denied : plannedRead memory config.hart addr width (config.attributes addr width).1
      (config.attributes addr width).2 = throw Sail.Error.Exit) : bits memory config addr width = none := by
  unfold bits
  simp only [denied]
  rfl

private def shiftedReturn : Physical := fun address =>
  match address.toNat with
  | 0x20002 => some 0x67
  | 0x20003 => some 0x80
  | 0x20004 | 0x20005 => some 0
  | _ => none

theorem shifted_return (tail : BitVec 32 → SailM instruction) :
    let resolve : Resolve := fun pc => if pc = 0 then 0x20002 else 0x20004
    let fetch := image 0 [0x67, 0x80, 0, 0]
    let config : Config := ⟨0, fun _ _ => (0, .CanSplit)⟩
    RoutedWindow shiftedReturn resolve fetch true 0 ∧
    ¬ mappedWindow shiftedReturn resolve fetch true 0 ∧
    decodeReads false false (bits shiftedReturn config) resolve tail 0 = pure (.JALR (0, index 1, index 0)) ∧
    decodeReads false true (bits shiftedReturn config) resolve tail 0 = throw Sail.Error.Exit := by
  intro resolve fetch config
  have backing : ∀ ziccif, Window shiftedReturn resolve fetch ziccif 0 := by
    intro ziccif _
    cases ziccif <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have halves : mappedWindow shiftedReturn resolve fetch false 0 :=
    ⟨⟨backing false, by simp only [OrdinaryWindow, Ordinary, Bool.false_eq_true, and_false, ite_false]; decide +kernel⟩,
      fun _ => by decide +kernel⟩
  refine ⟨⟨backing true, by simp only [OrdinaryWindow, Ordinary, and_true]; decide +kernel⟩, ?_, ?_, ?_⟩
  · intro mapped
    exact (by decide : (0x20002#34).toNat % 4 ≠ 0) (mapped.2 rfl)
  · rw [decode_eq halves]
    rfl
  · have denied : bits shiftedReturn config (resolve 0) 4 = none :=
      bits_denied _ _ _ _ (split_denied shiftedReturn 0).2.2
    simp only [decodeReads, denied]
    rfl

end LeanNative.RV32Sail.Split
