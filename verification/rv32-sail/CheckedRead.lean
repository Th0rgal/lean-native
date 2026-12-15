import ChunkRead

set_option autoImplicit false

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions.SingleChunk

namespace LeanNative.RV32Sail.Checked

def permissions {α : Type} (state : Protected.Snapshot) (action : SailM α) : SailM α :=
  match action with
  | .impure (.inl (.ok (.regRead .pmpcfg_n none))) first =>
    match first state.cfg with
    | .impure (.inl (.ok (.regRead .pmpcfg_n none))) second =>
      match second state.cfg with
      | .impure (.inl (.ok (.regRead .pmpaddr_n none))) finish => finish state.addresses
      | _ => throw Sail.Error.Exit
    | _ => throw Sail.Error.Exit
  | _ => throw Sail.Error.Exit

open LeanRV32D.Functions.StrictPmp in
theorem permissions_bind {α : Type} (state : Protected.Snapshot) (action : Functions.StrictPmp.Check)
    (reply : Option ExceptionType) (next : Option ExceptionType → SailM α)
    (trace : FirstEntry state.cfg state.addresses reply action) :
    permissions state (action >>= next) = next reply := by
  obtain ⟨first, rfl, more⟩ := ReadThen.expose trace
  obtain ⟨second, again, last⟩ := ReadThen.expose more
  obtain ⟨finish, address, result⟩ := ReadThen.expose last
  simp only [permissions, bind, FreeM.bind, again, address, result]

def routing {α : Type} (hart : BitVec 32) (action : SailM α) : SailM α :=
  match action with
  | .impure (.inl (.ok (.regRead .mhartid none))) next =>
    match next hart with
    | .impure (.inl (.ok (.regRead .htif_tohost_base none))) finish => finish none
    | _ => throw Sail.Error.Exit
  | _ => throw Sail.Error.Exit

theorem routing_bind {α : Type} (hart : BitVec 32) (action : SailM Bool) (next : Bool → SailM α)
    (ordinary : routeAnswer hart none action = some false) :
    routing hart (action >>= next) = next false := by
  unfold routeAnswer at ordinary
  iterate 3 (split at ordinary; case h_2 => contradiction)
  cases ordinary
  rename_i again _ reply
  simp only [routing, bind, FreeM.bind, again, reply]

def attributes {α : Type} (regions : List PMA_Region) (action : SailM α) : SailM α :=
  match action with
  | .impure (.inl (.ok (.regRead .pma_regions none))) next => next regions
  | _ => throw Sail.Error.Exit

def regionIssued {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat) :=
  attributes (state.region :: state.tail)
    (checked device (.InstructionFetch ()) .PBMT_PMA state.protection.privilege (.Physaddr addr)
      width false false false false)

def issued (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat) :=
  regionIssued device state addr width

theorem region_issued_eq {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot addr width)
    (aligned : addr.toNat % width = 0) :
    regionIssued device state addr width = oneRead Functions.StrictPmp.pmpCheck route device Functions.read_ram
      (.InstructionFetch ()) state.protection.privilege (.Physaddr addr) width := by
  let loop := tailRead Functions.StrictPmp.pmpCheck route device Functions.read_ram (.InstructionFetch ())
    state.protection.privilege (.Physaddr addr) width false false false false
  obtain ⟨next, action, result⟩ := enter state.protection.privilege addr width _ loop
    (Functions.StrictPma.segmentPermit pmaBase pmaSize state.attrs state.tail addr width state.bound size
      (Nat.le_trans state.pmaCovers.1 contained.1) (Nat.le_trans contained.2 state.pmaCovers.2)
      state.execute aligned)
  change attributes _ (prefixRead _ _ (Attributes.priority _ _ _) loop) = _
  rw [action]
  exact result.trans (singleRead _ _ _ _ _ _ _ _ size)

theorem issued_eq (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    issued device state addr width = oneRead Functions.StrictPmp.pmpCheck route device Functions.read_ram
      (.InstructionFetch ()) state.protection.privilege (.Physaddr addr) width :=
  region_issued_eq device state addr width size contained aligned

theorem revoked (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    permissions (Protected.withoutExecute state.protection.toSnapshot) (issued device state addr width) =
      .pure (.Err (.Physaddr addr, .E_Fetch_Access_Fault ())) := by
  let disabled := Protected.withoutExecute state.protection.toSnapshot
  have locked : disabled.cfg[0]! = 0x98#8 := by
    simp [disabled, Protected.withoutExecute, getElem!_pos]
  have hit := Functions.StrictPmp.deny state.protection.privilege disabled.cfg state.protection.addresses
    addr width locked size (state.protection.encoding.symm ▸ contained.1) (state.protection.encoding.symm ▸ contained.2)
  rw [issued_eq _ _ _ _ size contained aligned, oneRead, permissions_bind disabled _ _ _ hit]
  rfl

def regionBus {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat) :=
  routing state.protection.split.hart (permissions state.protection.toSnapshot (regionIssued device state addr width))

def bus (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat) :=
  regionBus device state addr width

theorem region_bus_eq {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot addr width)
    (aligned : addr.toNat % width = 0) :
    regionBus device state addr width = (do
      let (value, _) ← RamEffect.instructionRead addr width
      pure (.Ok (value, ()))) := by
  have hit := Functions.StrictPmp.allow state.protection.privilege state.protection.cfg
    state.protection.addresses addr width state.protection.locked size
    (state.protection.encoding.symm ▸ contained.1) (state.protection.encoding.symm ▸ contained.2)
  have high : addr.toNat + width ≤ 33554432 := Nat.le_trans contained.2 state.belowClint
  have ordinary : routeAnswer state.protection.split.hart none (route (.Physaddr addr) width) = some false :=
    route_ram addr width _ (by omega) (by omega)
  unfold regionBus
  rw [region_issued_eq _ _ _ _ size contained aligned, oneRead, permissions_bind _ _ _ _ hit]
  dsimp only
  rw [routing_bind _ _ _ ordinary, RamEffect.flaggedRead]
  rfl

theorem bus_eq (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    bus device state addr width = (do
      let (value, _) ← RamEffect.instructionRead addr width
      pure (.Ok (value, ()))) :=
  region_bus_eq device state addr width size contained aligned

def regionBits {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead) (memory : Physical)
    (state : Attributes.RegionState napot pmaBase pmaSize) : ReadBits := fun addr width =>
  match serve memory (regionBus device state addr width) with
  | .pure (.Ok (value, ())) => some value
  | _ => none

def bits (device : IORead) (memory : Physical) (state : Attributes.State) : ReadBits :=
  regionBits device memory state

theorem region_bits_eq {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead) (memory : Physical)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot addr width)
    (aligned : addr.toNat % width = 0) :
    regionBits device memory state addr width = readBits memory addr width := by
  unfold regionBits readBits readFetch
  rw [region_bus_eq _ _ _ _ size contained aligned, RamEffect.flaggedRead, RamEffect.rawRead]
  simp only [bind, FreeM.bind, serve]
  cases RamEffect.resumeRead (width := width) (answer memory (RamEffect.request addr width)) with
  | pure pair => cases pair; rfl
  | impure => rfl

theorem bits_eq (device : IORead) (memory : Physical) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) : bits device memory state addr width = readBits memory addr width :=
  region_bits_eq device memory state addr width size contained aligned

theorem missing_high (device : IORead) (memory : Physical) (state : Attributes.State)
    (missing : memory (0x20000#34 + 3) = none) : bits device memory state 0x20000#34 4 = none := by
  rw [bits_eq _ _ _ _ _ (.inr rfl) (by exact ⟨by decide, by decide⟩) (by decide), read_word]
  simp only [missing]

open RV32Leaf RV32Scalar RV32Block RV32Words

def RegionReader (entry : BitVec 32) (reader : ReadBits) (memory : Physical) : Prop :=
  ∀ addr width, (width = 2 ∨ width = 4) → Protected.Inside entry addr width →
    addr.toNat % width = 0 → reader addr width = readBits memory addr width

abbrev PageReader := RegionReader 0x81ff#32

theorem decode_eq {memory : Physical} {resolve : Resolve} {fetchBytes : Fetch} {ziccif : Bool} {pc : UInt32}
    (mapped : Protected.mappedWindow 0x81ff#32 memory resolve fetchBytes ziccif pc)
    (compressed : Bool) {reader : ReadBits} (agree : PageReader reader memory)
    (tail : BitVec 32 → SailM instruction) :
    decodeReads compressed ziccif reader resolve tail pc = decodeAt compressed fetchBytes tail pc := by
  rw [← window_decode_eq compressed ziccif tail pc mapped.1.1.1]
  unfold ramDecodeAt
  by_cases entry : pc.toNat % (if compressed then 2 else 4) = 0
  case neg => simp only [decodeReads, entry, ite_false]
  have even : pc.toNat % 2 = 0 := by cases compressed <;> simp at entry <;> omega
  have physical := mapped.1.2 even
  have inside := mapped.2
  split at physical
  · rename_i full
    rw [ite_eq_left full] at inside
    simp only [decodeReads, ite_eq_left full, agree _ _ (.inr rfl) inside physical]
  · rename_i halves
    rw [ite_eq_right halves] at inside
    simp only [decodeReads, halves, ite_false, agree _ _ (.inl rfl) inside.1 physical.1,
      agree _ _ (.inl rfl) inside.2 physical.2]

theorem reads {memory : Physical} {resolve : Resolve} {fetchBytes : Fetch} {ziccif : Bool}
    {pc : UInt32} {count : Nat}
    (mapped : AtWords (Protected.mappedWindow 0x81ff#32 memory resolve fetchBytes ziccif) pc count)
    (compressed : Bool) {reader : ReadBits} (agree : PageReader reader memory)
    (tail : BitVec 32 → SailM instruction) :
    AtWords (fun address => decodeReads compressed ziccif reader resolve tail address =
      decodeAt compressed fetchBytes tail address) pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih => exact ⟨decode_eq mapped.1 compressed agree tail, ih mapped.2⟩

theorem link_reader (reader : Physical → Attributes.State → ReadBits)
    (agree : ∀ memory state, PageReader (reader memory state) memory)
    {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes)
    (low : 0x20000 ≤ pc.toNat) (high : pc.toNat + bytes.length ≤ 0x21000) :
    ScheduledResult reader (Protected.mappedWindow 0x81ff#32) compressed pc bytes
      (fun regs => invoke regs count 10 source) := by
  let state : Attributes.State := {
    protection := ⟨⟨Vector.replicate 64 0x9c#8, Vector.replicate 64 0x81ff#32, .User,
      ⟨0, fun _ _ => (0, .CannotSplit)⟩⟩, .inl rfl, rfl⟩
    attrs := Functions.StrictPma.code true, execute := rfl, tail := [] }
  refine linked_schedule (reader := reader) (window := Protected.mappedWindow 0x81ff#32) state ?_
    (fun windows mode config tail => reads windows mode (agree _ config) tail) proof ok ending mapped
  intro block matched
  rw [Protected.byte_count matched] at high
  exact ⟨_, Protected.identityMap, fun ziccif => Protected.flat_words 0x81ff#32 _ ziccif pc _ low high (by omega)⟩

theorem linked {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes)
    (low : 0x20000 ≤ pc.toNat) (high : pc.toNat + bytes.length ≤ 0x21000) (device : IORead) :
    ScheduledResult (bits device) (Protected.mappedWindow 0x81ff#32) compressed pc bytes
      (fun regs => invoke regs count 10 source) :=
  link_reader _ (bits_eq device) proof ok ending mapped low high

end LeanNative.RV32Sail.Checked
