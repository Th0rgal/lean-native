import RamFetch

set_option autoImplicit false

namespace LeanNative.RV32Sail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions

def clintQuery (address : BitVec 34) (width : Nat) : SailM Bool := do
  if BitVec.toNatInt (← readReg Register.mhartid) ≥b 4095 then pure false
  else
    let start := BitVec.toNatInt address
    pure ((33554432 ≤b start) && (start + width ≤b 33603584))

def routeQuery (address : BitVec 34) (width : Nat) : SailM Bool := do
  let clint ← clintQuery address width
  let start := BitVec.toNatInt address
  let signature := (201326592 ≤b start) && (start + width ≤b 201326624)
  pure (clint || (signature || ((← within_htif_readable (.Physaddr address) width) && (1 ≤b width))))

def routeAnswer (hart : BitVec 32) (htif : Option (BitVec 34)) (query : SailM Bool) : Option Bool :=
  match query with
  | .impure (.inl (.ok (.regRead .mhartid none))) next =>
    match next hart with
    | .impure (.inl (.ok (.regRead .htif_tohost_base none))) finish =>
      match finish htif with
      | .pure result => some result
      | _ => none
    | _ => none
  | _ => none

theorem route_ram (address : BitVec 34) (width : Nat) (hart : BitVec 32)
    (clint : address.toNat < 33554432 ∨ 33603584 < address.toNat + width)
    (signature : address.toNat < 201326592 ∨ 201326624 < address.toNat + width) :
    routeAnswer hart none (routeQuery address width) = some false := by
  have convert : BitVec.toNatInt address = (address.toNat : Int) := rfl
  unfold routeQuery clintQuery
  have outside (base limit : Int) (miss : (address.toNat : Int) < base ∨ limit < address.toNat + (width : Int)) :
      ((base ≤b BitVec.toNatInt address) && (BitVec.toNatInt address + width ≤b limit)) = false := by
    rw [convert]
    rcases miss with before | after
    · rw [decide_eq_false (Int.not_le.mpr before), Bool.false_and]
    · rw [decide_eq_false (Int.not_le.mpr after), Bool.and_false]
  simp only [outside 33554432 33603584 (by omega), outside 201326592 201326624 (by omega), ite_self]
  rfl

theorem route_devices :
    routeAnswer 0 none (routeQuery 33554432 4) = some true ∧
    routeAnswer 4095 none (routeQuery 33554432 4) = some false ∧
    routeAnswer 0 none (routeQuery 201326592 2) = some true ∧
    routeAnswer 0 (some 0x20000) (routeQuery 0x20000 4) = some true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def routedRead (memory : Physical) (hart : BitVec 32) (htif : Option (BitVec 34))
    (address : BitVec 34) (width : Nat) : RamEffect.Output width :=
  match routeAnswer hart htif (routeQuery address width) with
  | some false => readFetch memory address width
  | _ => throw Sail.Error.Exit

theorem routed_response (memory : Physical) (hart : BitVec 32) (address : BitVec 34) {width : Nat}
    (valid : width = 2 ∨ width = 4)
    (clint : address.toNat < 33554432 ∨ 33603584 < address.toNat + width)
    (signature : address.toNat < 201326592 ∨ 201326624 < address.toNat + width) :
    routedRead memory hart none address width = match answer memory (RamEffect.request address width) with
      | .ok (value, _) => pure (value, ())
      | .error () => throw Sail.Error.Exit := by
  unfold routedRead
  rw [route_ram address width hart clint signature]
  exact read_response memory address valid

theorem htif_denied (memory : Physical) :
    routedRead memory 0 (some 0x20000) 0x20000 4 = throw Sail.Error.Exit := by rfl

def routedBits (memory : Physical) (hart : BitVec 32) (htif : Option (BitVec 34)) : ReadBits :=
  fun address width => match routedRead memory hart htif address width with
  | .pure (value, ()) => some value
  | _ => none

def Ordinary (address : BitVec 34) (width : Nat) : Prop :=
  address.toNat + width ≤ 2^34 ∧
  (address.toNat + width ≤ 33554432 ∨ 33603584 ≤ address.toNat) ∧
  (address.toNat + width ≤ 201326592 ∨ 201326624 ≤ address.toNat)

theorem ordinary_bits (memory : Physical) (hart : BitVec 32) {address : BitVec 34} {width : Nat}
    (positive : 0 < width) (ordinary : Ordinary address width) :
    routedBits memory hart none address width = readBits memory address width := by
  unfold Ordinary at ordinary
  unfold routedBits routedRead
  rw [route_ram address width hart (by omega) (by omega)]
  rfl

def OrdinaryWindow (resolve : Resolve) (ziccif : Bool) (pc : UInt32) : Prop :=
  if pc.toNat % 4 = 0 ∧ ziccif = true then Ordinary (resolve pc) 4
  else Ordinary (resolve pc) 2 ∧ Ordinary (resolve (pc + 2)) 2

open RV32Leaf

theorem routed_decode {memory : Physical} {resolve : Resolve} {fetch : Fetch}
    (compressed ziccif : Bool) (hart : BitVec 32) (tail : BitVec 32 → SailM instruction) (pc : UInt32)
    (mapped : Window memory resolve fetch ziccif pc) (ordinary : OrdinaryWindow resolve ziccif pc) :
    decodeReads compressed ziccif (routedBits memory hart none) resolve tail pc =
      decodeAt compressed fetch tail pc := by
  rw [← window_decode_eq compressed ziccif tail pc mapped]
  unfold OrdinaryWindow at ordinary
  split at ordinary
  · rename_i full
    simp only [ramDecodeAt, decodeReads, ite_eq_left full, ordinary_bits memory hart (by decide) ordinary]
  · rename_i splitRead
    simp only [ramDecodeAt, decodeReads, splitRead, ite_false, ordinary_bits memory hart (by decide) ordinary.1,
      ordinary_bits memory hart (by decide) ordinary.2]

def upperMap (pc : UInt32) : BitVec 34 := pc.toBitVec.setWidth 34 + 4294967296

theorem upper_address (address : UInt32) : (upperMap address).toNat = address.toNat + 4294967296 := by
  have bound := address.toBitVec.isLt
  change _ = address.toBitVec.toNat + 4294967296
  rw [upperMap, BitVec.toNat_add, BitVec.toNat_setWidth,
    show (4294967296 : BitVec 34).toNat = 4294967296 by rfl,
    Nat.mod_eq_of_lt (show address.toBitVec.toNat < 2^34 by omega), Nat.mod_eq_of_lt (by omega)]

theorem upper_ordinary (pc : UInt32) (ziccif : Bool) : OrdinaryWindow upperMap ziccif pc := by
  have fits (address : UInt32) (width : Nat) (small : width ≤ 4) : Ordinary (upperMap address) width := by
    have bound : address.toNat < 2^32 := address.toBitVec.isLt
    unfold Ordinary
    rw [upper_address]
    exact ⟨by omega, .inr (by omega), .inr (by omega)⟩
  unfold OrdinaryWindow
  split
  · exact fits _ _ (by decide)
  · exact ⟨fits _ _ (by decide), fits _ _ (by decide)⟩

theorem upper_coherent (fetch : Fetch) :
    Coherent (fun address => fetch (UInt32.ofBitVec (address.setWidth 32))) upperMap fetch := by
  intro pc _
  simp only [upperMap, BitVec.setWidth_add _ _ (by decide : 32 ≤ 34),
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 34), BitVec.setWidth_eq,
    show (4294967296 : BitVec 34).setWidth 32 = 0#32 by rfl, BitVec.add_zero]
  exact ⟨trivial, rfl, fun _ => ⟨rfl, rfl⟩⟩

open RV32Block RV32Scalar RV32Words

def RoutedWindow (memory : Physical) (resolve : Resolve) (fetch : Fetch) (ziccif : Bool) (pc : UInt32) : Prop :=
  Window memory resolve fetch ziccif pc ∧ OrdinaryWindow resolve ziccif pc

theorem routed_reads {memory : Physical} {resolve : Resolve} {fetch : Fetch} {ziccif : Bool}
    {pc : UInt32} {count : Nat} (mapped : AtWords (RoutedWindow memory resolve fetch ziccif) pc count)
    (compressed : Bool) (hart : BitVec 32) (tail : BitVec 32 → SailM instruction) :
    AtWords (fun address => decodeReads compressed ziccif (routedBits memory hart none) resolve tail address =
      decodeAt compressed fetch tail address) pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih => exact ⟨routed_decode compressed ziccif hart tail pc mapped.1.1 mapped.1.2, ih mapped.2⟩

abbrev ReadWindow := Physical → Resolve → Fetch → Bool → UInt32 → Prop

def ScheduledResult {Config : Type} (reader : Physical → Config → ReadBits) (window : ReadWindow)
    (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  Nonempty Config ∧
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧ Matches block bytes ∧
    (∃ memory resolve fetch, Loaded fetch pc bytes ∧
      ∀ ziccif, AtWords (window memory resolve fetch ziccif) pc (block.length + 1)) ∧
    ∀ memory resolve fetch ziccif, Loaded fetch pc bytes →
      AtWords (window memory resolve fetch ziccif) pc (block.length + 1) →
      ∀ (regs : Reg → UInt32) pending, aligned compressed (regs 1 &&& 0xfffffffe) → ∃ out,
        let target := regs 1 &&& 0xfffffffe
        (∀ config tail, ClockRuns (drive compressed (readCurrent
          (decodeReads compressed ziccif (reader memory config) resolve tail)) (block.length + 1))
          ⟨⟨pc, regs⟩, pending⟩ (List.replicate (block.length + 1) RETIRE_SUCCESS) ⟨⟨target, out⟩, target⟩) ∧
        out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
        ∀ allowed data, RV32Memory.run fetch allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
          some ⟨⟨target, out⟩, data⟩

theorem linked_schedule {Config : Type} {reader : Physical → Config → ReadBits} {window : ReadWindow}
    {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    (exampleConfig : Config)
    (witness : ∀ block, Matches block bytes → ∃ memory resolve, ∀ ziccif,
      AtWords (window memory resolve (image pc bytes) ziccif) pc (block.length + 1))
    (reads : ∀ {memory resolve fetch ziccif start length}, AtWords (window memory resolve fetch ziccif) start length →
      ∀ compressed config tail, AtWords (fun address =>
        decodeReads compressed ziccif (reader memory config) resolve tail address =
        decodeAt compressed fetch tail address) start length)
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes) :
    ScheduledResult reader window compressed pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨block, found, matched, runs⟩ := linked_driven proof ok ending mapped
  obtain ⟨backing, translate, windows⟩ := witness block matched
  refine ⟨⟨exampleConfig⟩, block, found, matched, ⟨backing, translate, _, proof.witness, windows⟩, ?_⟩
  intro memory resolve fetch ziccif loaded windows regs pending valid
  obtain ⟨out, clock, value, frame, localRun⟩ := runs fetch loaded regs pending valid
  refine ⟨out, ?_, value, frame, localRun⟩
  intro config tail
  exact clock tail _ (reads windows compressed config tail)

def RoutedResult := ScheduledResult (fun memory hart => routedBits memory hart none) RoutedWindow

theorem linked_routed {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes) :
    RoutedResult compressed pc bytes (fun regs => invoke regs count 10 source) :=
  linked_schedule (reader := fun memory hart => routedBits memory hart none) (window := RoutedWindow)
    (0 : BitVec 32) (fun _ _ => ⟨_, upperMap, fun ziccif => AtWords.all (fun start =>
      ⟨(upper_coherent _).window ziccif start, upper_ordinary start ziccif⟩) _ _⟩) routed_reads proof ok ending mapped

end LeanNative.RV32Sail
