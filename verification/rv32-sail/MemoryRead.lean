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

def issued (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat) :=
  Checked.attributes (Functions.StrictPma.page state.attrs :: state.tail)
    (plain device (.InstructionFetch ()) .PBMT_PMA state.protection.privilege (.Physaddr addr) width)

theorem issued_eq (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    issued device state addr width = post Functions.MemoryOpResult_drop_meta
      (oneRead Functions.StrictPmp.pmpCheck route device Functions.read_ram
        (.InstructionFetch ()) state.protection.privilege (.Physaddr addr) width) := by
  rw [← Checked.issued_eq device state addr width size contained aligned]
  let loop := tailRead Functions.StrictPmp.pmpCheck route device Functions.read_ram (.InstructionFetch ())
    state.protection.privilege (.Physaddr addr) width false false false false
  obtain ⟨next, action, _⟩ := Checked.enter state.protection.privilege addr width _ loop
    (Functions.StrictPma.pagePermit state.attrs state.tail addr width size contained.1 contained.2 state.execute aligned)
  unfold issued Checked.issued
  rw [plain_eq]
  change Checked.attributes _ (post Functions.MemoryOpResult_drop_meta
    (Checked.prefixRead _ _ (Attributes.priority _ _ _) loop)) = post _ (Checked.attributes _
      (Checked.prefixRead _ _ (Attributes.priority _ _ _) loop))
  rw [action]
  rfl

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

def bus (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat) :=
  Checked.routing state.protection.split.hart
    (Checked.permissions state.protection.toSnapshot (issued device state addr width))

theorem bus_eq (device : IORead) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    bus device state addr width = post Functions.MemoryOpResult_drop_meta (Checked.bus device state addr width) := by
  have hit := Functions.StrictPmp.allow state.protection.privilege state.protection.cfg
    state.protection.addresses addr width state.protection.locked size
    (state.protection.encoding.symm ▸ contained.1) (state.protection.encoding.symm ▸ contained.2)
  have high : addr.toNat + width ≤ 0x21000 := contained.2
  have ordinary : routeAnswer state.protection.split.hart none (route (.Physaddr addr) width) = some false :=
    route_ram addr width _ (by omega) (by omega)
  unfold bus Checked.bus
  rw [issued_eq _ _ _ _ size contained aligned, Checked.issued_eq _ _ _ _ size contained aligned,
    oneRead, post_bind, Checked.permissions_bind _ _ _ _ hit, Checked.permissions_bind _ _ _ _ hit]
  dsimp only
  rw [post_bind, Checked.routing_bind _ _ _ ordinary, Checked.routing_bind _ _ _ ordinary]

def bits (device : IORead) (memory : Physical) (state : Attributes.State) : ReadBits := fun addr width =>
  match serve memory (bus device state addr width) with
  | .pure (.Ok value) => some value
  | _ => none

theorem bits_eq (device : IORead) (memory : Physical) (state : Attributes.State) :
    Checked.PageReader (bits device memory state) memory := by
  intro addr width size contained aligned
  rw [← Checked.bits_eq device memory state addr width size contained aligned]
  unfold bits Checked.bits
  rw [bus_eq _ _ _ _ size contained aligned, Checked.bus_eq _ _ _ _ size contained aligned,
    RamEffect.flaggedRead, RamEffect.rawRead]
  simp only [post, bind, FreeM.bind, serve]
  generalize RamEffect.resumeRead (width := width) (answer memory (RamEffect.request addr width)) = action
  cases action with
  | pure pair => cases pair; rfl
  | impure => rfl

end LeanNative.RV32Sail.MemoryRead
