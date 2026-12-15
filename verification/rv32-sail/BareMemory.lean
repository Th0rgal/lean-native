import BareRead
import MemoryRead

set_option autoImplicit false

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions.BareFetch

namespace LeanNative.RV32Sail.Bare

abbrev Device := Functions.SingleChunk.IORead

def reader (device : Device) : Reader := fun access pbmt priv addr width aq rl res =>
  if aq || rl || res then throw Sail.Error.Exit else MemoryRead.plain device access pbmt priv addr width

noncomputable def original := fetch_bytes Functions.translate_stage Functions.translate_g_stage
  Functions.build_exception_context (reader Functions.mmio_read)

open Lean in
run_cmd do
  let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst ``original) (mkConst ``fetchOriginal)
    | throwError "plain reader changes fetch_bytes"
  logInfo "kernel equality for fetch_bytes with constructive memory reader"

theorem append {α : Type} {before after : List Response} {start mid finish : SailM α}
    (first : Reads before start mid) (second : Reads after mid finish) :
    Reads (before ++ after) start finish := by
  induction first with
  | done => exact second
  | step _ ih => exact Reads.step (ih second)

theorem through {α β : Type} {responses : List Response} {start finish : SailM α}
    (trace : Reads responses start finish) (next : α → SailME β β) :
    Reads responses (SailME.run (FreeM.bind (liftM start) next))
      (SailME.run (FreeM.bind (liftM finish) next)) := by
  induction trace with
  | done => exact Reads.done
  | step _ ih => exact Reads.step ih

theorem route_reads {α : Type} (hart : BitVec 32) (action : SailM Bool) (next : Bool → SailM α)
    (ordinary : routeAnswer hart none action = some false) :
    Reads [⟨.mhartid, hart⟩, ⟨.htif_tohost_base, none⟩] (action >>= next)
      (Checked.routing hart (action >>= next)) := by
  unfold routeAnswer at ordinary
  iterate 3 (split at ordinary; case h_2 => contradiction)
  cases ordinary
  rename_i again _ reply
  simp only [Checked.routing, bind, FreeM.bind, again, reply]
  apply Reads.step
  rw [again]
  apply Reads.step
  rw [reply]
  exact Reads.done

def regionMemoryReads {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (state : Attributes.RegionState napot pmaBase pmaSize) : List Response :=
  [⟨.pma_regions, state.region :: state.tail⟩,
   ⟨.pmpcfg_n, state.protection.cfg⟩, ⟨.pmpcfg_n, state.protection.cfg⟩,
   ⟨.pmpaddr_n, state.protection.addresses⟩, ⟨.mhartid, state.protection.split.hart⟩,
   ⟨.htif_tohost_base, none⟩]

def memoryReads (state : Attributes.State) : List Response := regionMemoryReads state

theorem regionMemory {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : Device)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot addr width)
    (aligned : addr.toNat % width = 0) :
    Reads (regionMemoryReads state)
      (MemoryRead.plain device (.InstructionFetch ()) .PBMT_PMA state.protection.privilege (.Physaddr addr) width)
      (MemoryRead.regionBus device state addr width) := by
  have hit := Functions.StrictPmp.allow state.protection.privilege state.protection.cfg
    state.protection.addresses addr width state.protection.locked size
    (state.protection.encoding.symm ▸ contained.1) (state.protection.encoding.symm ▸ contained.2)
  obtain ⟨first, start, more⟩ := Functions.StrictPmp.ReadThen.expose hit
  obtain ⟨second, again, last⟩ := Functions.StrictPmp.ReadThen.expose more
  obtain ⟨finish, address, reply⟩ := Functions.StrictPmp.ReadThen.expose last
  unfold regionMemoryReads
  apply Reads.step
  change Reads _ (MemoryRead.regionIssued device state addr width) _
  unfold MemoryRead.regionBus
  rw [MemoryRead.region_issued_eq _ _ _ _ size contained aligned, Functions.SingleChunk.oneRead,
    MemoryRead.post_bind, start]
  apply Reads.step
  rw [again]
  apply Reads.step
  rw [address]
  apply Reads.step
  rw [reply]
  simp only [Checked.permissions, bind, FreeM.bind, again, address, reply]
  have high : addr.toNat + width ≤ 33554432 := Nat.le_trans contained.2 state.belowClint
  have ordinary : routeAnswer state.protection.split.hart none (Functions.SingleChunk.route (.Physaddr addr) width) = some false :=
    route_ram addr width _ (by omega) (by omega)
  erw [MemoryRead.post_bind]
  exact route_reads _ _ _ ordinary

theorem memory (device : Device) (state : Attributes.State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    Reads (memoryReads state)
      (MemoryRead.plain device (.InstructionFetch ()) .PBMT_PMA state.protection.privilege (.Physaddr addr) width)
      (MemoryRead.bus device state addr width) :=
  regionMemory device state addr width size contained aligned

theorem done_of_eq {α : Type} {left right : SailM α} (eq : left = right) : Reads [] left right :=
  eq ▸ Reads.done

def request (addr : BitVec 34) (width : Nat) : SailM (FetchBytes_Result width) :=
  .impure (.inl (.ok (.memRead (RamEffect.request addr width))))
    (fun reply : RamEffect.Reply width => match reply with
      | .ok (value, _) => .pure (.FetchBytes_Success value)
      | .error () => .impure (.inl (.error .Exit)) Empty.elim)

theorem regionTail {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (device : Device)
    (state : Attributes.RegionState napot pmaBase pmaSize) (addr : BitVec 32) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot (addr.zeroExtend 34) width)
    (aligned : addr.toNat % width = 0) :
    Reads (regionMemoryReads state)
      (SailME.run (tailFetch (reader device) addr width (.InstructionFetch ()) state.protection.privilege
        (.Physaddr (addr.zeroExtend 34)) .PBMT_PMA)) (request (addr.zeroExtend 34) width) := by
  have physical : (addr.zeroExtend 34).toNat % width = 0 := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
    exact aligned
  have trace := regionMemory device state _ _ size contained physical
  rw [MemoryRead.region_bus_eq _ _ _ _ size contained physical,
    Checked.region_bus_eq _ _ _ _ size contained physical,
    RamEffect.flaggedRead, RamEffect.fetchRead _ (.inr size)] at trace
  unfold tailFetch
  refine append (after := []) (through trace _) ?_
  apply done_of_eq
  apply congrArg (fun next : RamEffect.Reply width → SailM (FetchBytes_Result width) =>
    (FreeM.impure (.inl (.ok (.memRead (RamEffect.request (addr.zeroExtend 34) width)))) next :
      SailM (FetchBytes_Result width)))
  funext reply
  match reply with
  | .ok (_, _) => rfl
  | .error () =>
    apply congrArg (fun next : Empty → SailM (FetchBytes_Result width) =>
      (FreeM.impure (.inl (.error .Exit)) next : SailM (FetchBytes_Result width)))
    funext impossible
    exact nomatch impossible

theorem tail (device : Device) (state : Attributes.State) (addr : BitVec 32) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 (addr.zeroExtend 34) width)
    (aligned : addr.toNat % width = 0) :
    Reads (memoryReads state)
      (SailME.run (tailFetch (reader device) addr width (.InstructionFetch ()) state.protection.privilege
        (.Physaddr (addr.zeroExtend 34)) .PBMT_PMA)) (request (addr.zeroExtend 34) width) :=
  regionTail device state addr width size contained aligned

end LeanNative.RV32Sail.Bare
