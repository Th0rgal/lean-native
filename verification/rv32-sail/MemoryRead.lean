import CheckedRead

set_option autoImplicit false

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions.SingleChunk

namespace LeanNative.RV32Sail.MemoryRead

abbrev Reply (width : Nat) := Result (BitVec (8 * width)) (physaddr × ExceptionType)

def plain (device : IORead) (access : Access) (pbmt : page_based_mem_type) (priv : Privilege)
    (addr : physaddr) (width : Nat) : SailM (Reply width) := do
  let answer ← (checked device access pbmt priv addr width false false false false >>= pure)
  pure (Functions.MemoryOpResult_drop_meta answer)

noncomputable def generated (access : Access) (pbmt : page_based_mem_type) (priv : Privilege)
    (addr : physaddr) (width : Nat) := Functions.mem_read access pbmt priv addr width false false false

noncomputable def originalDevice := plain Functions.mmio_read

open Lean in
run_cmd do
  let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst ``generated) (mkConst ``originalDevice)
    | throwError "plain mem_read mismatch"
  logInfo "kernel equality for generated plain mem_read"

theorem identity_bind {α : Type} (action : SailM α) : (action >>= pure) = action := by
  induction action with
  | pure => rfl
  | impure call next ih => exact congrArg (FreeM.impure call) (funext ih)

theorem plain_eq (device : IORead) (access : Access) (pbmt : page_based_mem_type) (priv : Privilege)
    (addr : physaddr) (width : Nat) :
    plain device access pbmt priv addr width =
      (checked device access pbmt priv addr width false false false false >>=
        fun result => pure (Functions.MemoryOpResult_drop_meta result)) := by
  unfold plain
  rw [identity_bind]

def post {α β : Type} (next : α → β) (action : SailM α) : SailM β := action >>= fun value => pure (next value)

theorem post_bind {α β γ : Type} (next : β → γ) (action : SailM α) (cont : α → SailM β) :
    post next (action >>= cont) = (action >>= fun value => post next (cont value)) := by
  induction action with
  | pure => rfl
  | impure call rest ih => exact congrArg (FreeM.impure call) (funext ih)

def regionIssued {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat) :=
  Checked.attributes (state.region :: state.tail)
    (plain device (.InstructionFetch ()) .PBMT_PMA state.protection.privilege (.Physaddr addr) width)

def issued (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat) :=
  regionIssued device state addr width

theorem region_issued_eq {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot addr width)
    (aligned : addr.toNat % width = 0) :
    regionIssued device state addr width = post Functions.MemoryOpResult_drop_meta
      (oneRead Functions.StrictPmp.pmpCheck route device Functions.read_ram
        (.InstructionFetch ()) state.protection.privilege (.Physaddr addr) width) := by
  rw [← Checked.region_issued_eq device state addr width size contained aligned]
  let loop := tailRead Functions.StrictPmp.pmpCheck route device Functions.read_ram (.InstructionFetch ())
    state.protection.privilege (.Physaddr addr) width false false false false
  obtain ⟨next, action, _⟩ := Checked.enter state.protection.privilege addr width _ loop
    (Functions.StrictPma.segmentPermit pmaBase pmaSize state.attrs state.tail addr width state.bound size
      (Nat.le_trans state.pmaCovers.1 contained.1) (Nat.le_trans contained.2 state.pmaCovers.2)
      state.execute aligned)
  unfold regionIssued Checked.regionIssued
  rw [plain_eq]
  change Checked.attributes _ (post Functions.MemoryOpResult_drop_meta
    (Checked.prefixRead _ _ (Attributes.priority _ _ _) loop)) = post _ (Checked.attributes _
      (Checked.prefixRead _ _ (Attributes.priority _ _ _) loop))
  rw [action]
  rfl

theorem issued_eq (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    issued device state addr width = post Functions.MemoryOpResult_drop_meta
      (oneRead Functions.StrictPmp.pmpCheck route device Functions.read_ram
        (.InstructionFetch ()) state.protection.privilege (.Physaddr addr) width) :=
  region_issued_eq device state addr width size contained aligned

theorem revoked (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    Checked.permissions (Protected.withoutExecute state.protection.toSnapshot) (issued device state addr width) =
      .pure (.Err (.Physaddr addr, .E_Fetch_Access_Fault ())) := by
  let disabled := Protected.withoutExecute state.protection.toSnapshot
  have locked : disabled.cfg[0]! = 0x98#8 := by
    simp [disabled, Protected.withoutExecute, getElem!_pos]
  have hit := Functions.StrictPmp.deny state.protection.privilege disabled.cfg state.protection.addresses
    addr width locked size (state.protection.encoding.symm ▸ contained.1) (state.protection.encoding.symm ▸ contained.2)
  rw [issued_eq _ _ _ _ size contained aligned, oneRead, post_bind, Checked.permissions_bind disabled _ _ _ hit]
  rfl

def regionBus {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat) :=
  Checked.routing state.protection.split.hart
    (Checked.permissions state.protection.toSnapshot (regionIssued device state addr width))

def bus (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat) :=
  regionBus device state addr width

theorem region_bus_eq {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot addr width)
    (aligned : addr.toNat % width = 0) :
    regionBus device state addr width = post Functions.MemoryOpResult_drop_meta
      (Checked.regionBus device state addr width) := by
  have hit := Functions.StrictPmp.allow state.protection.privilege state.protection.cfg
    state.protection.addresses addr width state.protection.locked size
    (state.protection.encoding.symm ▸ contained.1) (state.protection.encoding.symm ▸ contained.2)
  have high : addr.toNat + width ≤ 33554432 := Nat.le_trans contained.2 state.belowClint
  have ordinary : routeAnswer state.protection.split.hart none (route (.Physaddr addr) width) = some false :=
    route_ram addr width _ (by omega) (by omega)
  unfold regionBus Checked.regionBus
  rw [region_issued_eq _ _ _ _ size contained aligned, Checked.region_issued_eq _ _ _ _ size contained aligned,
    oneRead, post_bind, Checked.permissions_bind _ _ _ _ hit, Checked.permissions_bind _ _ _ _ hit]
  dsimp only
  rw [post_bind, Checked.routing_bind _ _ _ ordinary, Checked.routing_bind _ _ _ ordinary]

theorem bus_eq (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    bus device state addr width = post Functions.MemoryOpResult_drop_meta (Checked.bus device state addr width) :=
  region_bus_eq device state addr width size contained aligned

def regionBits {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead) (memory : Physical)
    (state : Attributes.RegionState napot pmaBase pmaSize) : ReadBits := fun addr width =>
  match serve memory (regionBus device state addr width) with
  | .pure (.Ok value) => some value
  | _ => none

def bits (device : IORead) (memory : Physical) (state : Attributes.State) : ReadBits :=
  regionBits device memory state

theorem region_bits_eq {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : IORead)
    (memory : Physical) (state : Attributes.RegionState napot pmaBase pmaSize) :
    Checked.RegionReader napot (regionBits device memory state) memory := by
  intro addr width size contained aligned
  rw [← Checked.region_bits_eq device memory state addr width size contained aligned]
  unfold regionBits Checked.regionBits
  rw [region_bus_eq _ _ _ _ size contained aligned, Checked.region_bus_eq _ _ _ _ size contained aligned,
    RamEffect.flaggedRead, RamEffect.rawRead]
  simp only [post, bind, FreeM.bind, serve]
  generalize RamEffect.resumeRead (width := width) (answer memory (RamEffect.request addr width)) = action
  cases action with
  | pure pair => cases pair; rfl
  | impure => rfl

theorem bits_eq (device : IORead) (memory : Physical) (state : Attributes.State) :
    Checked.PageReader (bits device memory state) memory :=
  region_bits_eq device memory state

end LeanNative.RV32Sail.MemoryRead
