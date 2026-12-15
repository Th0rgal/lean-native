import RamSplit
import PmpFetch

set_option autoImplicit false

namespace LeanNative.RV32Sail.Protected

open LeanRV32D LeanRV32D.Functions.StrictPmp RV32Leaf RV32Scalar RV32Block RV32Words

structure Snapshot where
  cfg : Config
  addresses : Addresses
  privilege : Privilege
  split : Split.Config

def checked (memory : Physical) (state : Snapshot) (addr : BitVec 34) (width : Nat) : RamEffect.Output width :=
  let (granule, policy) := state.split.attributes addr width
  Split.onSingle addr width granule policy
    (if permits state.cfg state.addresses (pmpCheck (.Physaddr addr) width (.InstructionFetch ()) state.privilege)
     then routedRead memory state.split.hart none addr width else throw Sail.Error.Exit)

theorem no_execute (memory : Physical) (state : Snapshot) (addr : BitVec 34) (width : Nat)
    (locked : state.cfg[0]! = 0x98#8) (size : width = 2 ∨ width = 4) (aligned : addr.toNat % width = 0)
    (low : lower state.addresses[0]! ≤ addr.toNat) (high : addr.toNat + width ≤ upper state.addresses[0]!) :
    checked memory state addr width = throw Sail.Error.Exit := by
  have refused := response (deny state.privilege state.cfg state.addresses addr width locked size low high)
  simp only [checked, Split.onSingle_eq addr width _ _ _ aligned, refused]
  rfl

structure Executable (entry : BitVec 32) extends Snapshot where
  locked : cfg[0]! = 0x9c#8 ∨ cfg[0]! = 0x9d#8
  encoding : addresses[0]! = entry

def readBits (memory : Physical) (state : Snapshot) : ReadBits := fun addr width =>
  match checked memory state addr width with
  | .pure (value, ()) => some value
  | _ => none

def bits {entry : BitVec 32} (memory : Physical) (state : Executable entry) : ReadBits :=
  readBits memory state.toSnapshot

def Inside (entry : BitVec 32) (addr : BitVec 34) (width : Nat) : Prop :=
  lower entry ≤ addr.toNat ∧ addr.toNat + width ≤ upper entry

theorem bits_eq {entry : BitVec 32} (memory : Physical) (state : Executable entry)
    (addr : BitVec 34) (width : Nat) (size : width = 2 ∨ width = 4) (contained : Inside entry addr width) :
    bits memory state addr width = Split.bits memory state.split addr width := by
  have hit := allow state.privilege state.cfg state.addresses addr width state.locked size
    (state.encoding.symm ▸ contained.1) (state.encoding.symm ▸ contained.2)
  simp only [bits, readBits, checked, response hit]
  rfl

def mappedWindow (entry : BitVec 32) : ReadWindow := fun memory resolve fetch ziccif pc =>
  Split.mappedWindow memory resolve fetch ziccif pc ∧
    if pc.toNat % 4 = 0 ∧ ziccif = true then Inside entry (resolve pc) 4
    else Inside entry (resolve pc) 2 ∧ Inside entry (resolve (pc + 2)) 2

theorem decode_eq {entry : BitVec 32} {memory : Physical} {resolve : Resolve} {fetch : Fetch}
    {ziccif : Bool} {pc : UInt32} (mapped : mappedWindow entry memory resolve fetch ziccif pc)
    (compressed : Bool) (state : Executable entry) (tail : BitVec 32 → SailM instruction) :
    decodeReads compressed ziccif (bits memory state) resolve tail pc = decodeAt compressed fetch tail pc := by
  rw [← Split.decode_eq mapped.1 compressed state.split tail]
  have contained := mapped.2
  split at contained
  · rename_i full
    simp only [decodeReads, ite_eq_left full, bits_eq memory state _ _ (.inr rfl) contained]
  · rename_i halves
    simp only [decodeReads, halves, ite_false, bits_eq memory state _ _ (.inl rfl) contained.1,
      bits_eq memory state _ _ (.inl rfl) contained.2]

theorem reads {entry : BitVec 32} {memory : Physical} {resolve : Resolve} {fetch : Fetch} {ziccif : Bool}
    {pc : UInt32} {count : Nat} (mapped : AtWords (mappedWindow entry memory resolve fetch ziccif) pc count)
    (compressed : Bool) (state : Executable entry) (tail : BitVec 32 → SailM instruction) :
    AtWords (fun address => decodeReads compressed ziccif (bits memory state) resolve tail address =
      decodeAt compressed fetch tail address) pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih => exact ⟨decode_eq mapped.1 compressed state tail, ih mapped.2⟩

def identityMap (pc : UInt32) : BitVec 34 := pc.toBitVec.setWidth 34

theorem identity_address (pc : UInt32) : (identityMap pc).toNat = pc.toNat := by
  have limit := pc.toBitVec.isLt
  rw [identityMap, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rfl

theorem flat_window (entry : BitVec 32) (fetch : Fetch) (ziccif : Bool) (pc : UInt32)
    (low : lower entry ≤ pc.toNat) (high : pc.toNat + 4 ≤ upper entry) (ram : pc.toNat + 4 ≤ 33554432) :
    mappedWindow entry (fun addr => fetch (UInt32.ofBitVec (addr.setWidth 32))) identityMap fetch ziccif pc := by
  have backing : Coherent (fun addr => fetch (UInt32.ofBitVec (addr.setWidth 32))) identityMap fetch := by
    intro start _
    simp only [identityMap, BitVec.setWidth_add _ _ (by decide : 32 ≤ 34),
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 34), BitVec.setWidth_eq]
    exact ⟨trivial, rfl, fun _ => ⟨rfl, rfl⟩⟩
  have next : (pc + 2).toNat = pc.toNat + 2 := by
    rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 by rfl, Nat.mod_eq_of_lt (by omega)]
  have plain (addr : UInt32) (width : Nat) (fits : addr.toNat + width ≤ 33554432) :
      Ordinary (identityMap addr) width := by
    unfold Ordinary
    rw [identity_address]
    exact ⟨by omega, .inl fits, .inl (by omega)⟩
  refine ⟨⟨⟨backing.window ziccif pc, ?_⟩, ?_⟩, ?_⟩
  · unfold OrdinaryWindow
    split
    · exact plain _ _ ram
    · exact ⟨plain _ _ (by omega), plain _ _ (by omega)⟩
  · intro even
    split
    · rw [identity_address]; omega
    · rw [identity_address, identity_address, next]; constructor <;> omega
  · simp only [Inside, identity_address, next]
    split
    · exact ⟨low, high⟩
    · exact ⟨⟨low, by omega⟩, ⟨by omega, by omega⟩⟩

theorem flat_words (entry : BitVec 32) (fetch : Fetch) (ziccif : Bool) (pc : UInt32) (count : Nat)
    (low : lower entry ≤ pc.toNat) (high : pc.toNat + 4 * count ≤ upper entry)
    (ram : pc.toNat + 4 * count ≤ 33554432) :
    AtWords (mappedWindow entry (fun addr => fetch (UInt32.ofBitVec (addr.setWidth 32))) identityMap fetch ziccif)
      pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih =>
    have next : (pc + 4).toNat = pc.toNat + 4 := by
      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 by rfl, Nat.mod_eq_of_lt (by omega)]
    exact ⟨flat_window entry fetch ziccif pc low (by omega) (by omega), ih _ (by omega) (by omega) (by omega)⟩

theorem byte_count {block : List Assignment} {bytes : List UInt8} (matched : Matches block bytes) :
    bytes.length = 4 * (block.length + 1) := by
  induction block generalizing bytes with
  | nil => unfold Matches at matched; split at matched <;> first | contradiction | rfl
  | cons head rest ih =>
    iterate 4 (cases bytes <;> try contradiction
               rename_i _ bytes)
    rw [Matches] at matched
    have size := ih matched.2.2
    simp only [List.length_cons]; omega

theorem linked (entry : BitVec 32) {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes)
    (low : lower entry ≤ pc.toNat) (high : pc.toNat + bytes.length ≤ upper entry)
    (ram : pc.toNat + bytes.length ≤ 33554432) :
    ScheduledResult (bits (entry := entry)) (mappedWindow entry) compressed pc bytes
      (fun regs => invoke regs count 10 source) := by
  let state : Executable entry := ⟨⟨Vector.replicate 64 0x9c#8, Vector.replicate 64 entry, .User,
    ⟨0, fun _ _ => (0, .CanSplit)⟩⟩, .inl rfl, rfl⟩
  refine linked_schedule (reader := bits (entry := entry)) (window := mappedWindow entry) state ?_
    reads proof ok ending mapped
  intro block matched
  rw [byte_count matched] at high ram
  exact ⟨_, identityMap, fun ziccif => flat_words entry _ ziccif pc _ low high ram⟩

def withoutExecute (state : Snapshot) : Snapshot :=
  { state with cfg := state.cfg.set 0 0x98#8 }

theorem revoked_read (memory : Physical) (state : Snapshot) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (aligned : addr.toNat % width = 0)
    (contained : Inside state.addresses[0]! addr width) :
    readBits memory (withoutExecute state) addr width = none := by
  have locked : (withoutExecute state).cfg[0]! = 0x98#8 := by
    simp [withoutExecute, getElem!_pos]
  unfold readBits
  rw [no_execute memory _ addr width locked size aligned contained.1 contained.2]
  rfl

theorem revoked_fetch (memory : Physical) (state : Executable 0x81ff#32) (ziccif : Bool)
    (tail : BitVec 32 → SailM instruction) :
    decodeReads false ziccif (readBits memory (withoutExecute state.toSnapshot)) identityMap tail 0x20000 =
      throw Sail.Error.Exit := by
  have miss (width : Nat) (size : width = 2 ∨ width = 4) :
      readBits memory (withoutExecute state.toSnapshot) (identityMap 0x20000) width = none := by
    apply revoked_read _ _ _ _ size
    · rcases size with rfl | rfl <;> decide +kernel
    · rw [state.encoding]
      unfold Inside
      rcases size with rfl | rfl <;> decide +kernel
  cases ziccif <;> simp only [decodeReads, miss 2 (.inl rfl), miss 4 (.inr rfl)] <;> rfl

end LeanNative.RV32Sail.Protected
