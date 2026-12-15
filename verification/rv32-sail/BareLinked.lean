import BareMemory

set_option autoImplicit false

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions.BareFetch

namespace LeanNative.RV32Sail.Bare

def consume {α : Type} : List Response → SailM α → SailM α
  | [], action => action
  | ⟨reg, value⟩ :: rest, .impure (.inl (.ok (.regRead actual none))) next =>
    if same : reg = actual then consume rest (next (same ▸ value)) else throw Sail.Error.Exit
  | _ :: _, _ => throw Sail.Error.Exit

theorem consume_reads {α : Type} {responses : List Response} {start finish : SailM α}
    (trace : Reads responses start finish) : consume responses start = finish := by
  induction trace with
  | done => rfl
  | step _ ih => simp only [consume]; exact ih

theorem missing_misa (walk : Walk) (guest : Guest) (fault : Fault) (device : Device)
    (start addr : BitVec 32) (width : Nat) (status : BitVec 64) (rest : List Response) :
    consume (⟨.mstatus, status⟩ :: ⟨.cur_privilege, .Machine⟩ :: ⟨.cur_privilege, .Machine⟩ :: rest)
      (fetch_bytes walk guest fault (reader device) start addr width) = throw Sail.Error.Exit := by
  rfl

structure RegionConfig (napot : BitVec 32) (pmaBase pmaSize : BitVec 64) where
  state : Attributes.RegionState napot pmaBase pmaSize
  status : BitVec 64
  isa : BitVec 32
  senv : BitVec 64
  menv : BitVec 64
  mode : state.protection.privilege = .Machine ∨
    ((state.protection.privilege = .Supervisor ∨ state.protection.privilege = .User) ∧ isa = 0x4014112d#32)

abbrev Config := RegionConfig 0x81ff#32 0x20000#64 0x1000#64

def regionResponses {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) : List Response :=
  let priv := config.state.protection.privilege
  ⟨.mstatus, config.status⟩ :: ⟨.cur_privilege, priv⟩ ::
    (if priv == .Machine then machineReads config.isa config.senv config.menv
     else lowerReads priv config.senv config.menv) ++ regionMemoryReads config.state

def responses (config : Config) : List Response := regionResponses config

theorem regionTransaction {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (walk : Walk) (guest : Guest)
    (fault : Fault) (device : Device) (config : RegionConfig napot pmaBase pmaSize)
    (start addr : BitVec 32) (width : Nat) (size : width = 2 ∨ width = 4)
    (contained : Protected.Inside napot (addr.zeroExtend 34) width) (aligned : addr.toNat % width = 0) :
    Reads (regionResponses config) (fetch_bytes walk guest fault (reader device) start addr width)
      (request (addr.zeroExtend 34) width) := by
  have suffix := regionTail device config.state addr width size contained aligned
  unfold regionResponses
  dsimp only
  rcases config.mode with machine | ⟨lower, _⟩
  · rw [machine]
    rw [machine] at suffix
    exact append (machineFetch _ _ _ _ _ _ _ _ _ _ _) suffix
  · have notMachine : (config.state.protection.privilege == .Machine) = false := by
      rcases lower with eq | eq <;> rw [eq] <;> rfl
    simp only [notMachine, Bool.false_eq_true, ite_false]
    exact append (lowerFetch _ _ _ _ _ _ _ _ _ _ _ lower) suffix

theorem transaction (walk : Walk) (guest : Guest) (fault : Fault) (device : Device) (config : Config)
    (start addr : BitVec 32) (width : Nat) (size : width = 2 ∨ width = 4)
    (contained : Protected.Inside 0x81ff#32 (addr.zeroExtend 34) width) (aligned : addr.toNat % width = 0) :
    Reads (responses config) (fetch_bytes walk guest fault (reader device) start addr width)
      (request (addr.zeroExtend 34) width) :=
  regionTransaction walk guest fault device config start addr width size contained aligned

def regionBits {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (walk : Walk) (guest : Guest)
    (fault : Fault) (device : Device) (start : BitVec 32 → BitVec 32)
    (memory : Physical) (config : RegionConfig napot pmaBase pmaSize) : ReadBits := fun addr width =>
  let virtual := addr.setWidth 32
  let action := fetch_bytes walk guest fault (reader device) (start virtual) virtual width
  match serve memory (consume (regionResponses config) action) with
  | .pure (.FetchBytes_Success value) => some value
  | _ => none

def bits (walk : Walk) (guest : Guest) (fault : Fault) (device : Device) (start : BitVec 32 → BitVec 32)
    (memory : Physical) (config : Config) : ReadBits :=
  regionBits walk guest fault device start memory config

theorem region_bits_eq {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (walk : Walk) (guest : Guest)
    (fault : Fault) (device : Device) (start : BitVec 32 → BitVec 32)
    (memory : Physical) (config : RegionConfig napot pmaBase pmaSize) :
    Checked.RegionReader napot (regionBits walk guest fault device start memory config) memory := by
  intro addr width size contained aligned
  have high : addr.toNat + width ≤ 33554432 := Nat.le_trans contained.2 config.state.belowClint
  have narrow : (addr.setWidth 32).toNat = addr.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have widen : (addr.setWidth 32).zeroExtend 34 = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide), narrow]
  have trace := regionTransaction walk guest fault device config (start (addr.setWidth 32))
    (addr.setWidth 32) width size (by rw [widen]; exact contained) (by rw [narrow]; exact aligned)
  simp only [regionBits, consume_reads trace, widen, readBits, read_response memory addr size]
  simp only [request, serve]
  cases answer memory (RamEffect.request addr width) with
  | ok pair => cases pair; rcases size with rfl | rfl <;> rfl
  | error failure => cases failure; rfl

theorem bits_eq (walk : Walk) (guest : Guest) (fault : Fault) (device : Device) (start : BitVec 32 → BitVec 32)
    (memory : Physical) (config : Config) : Checked.PageReader (bits walk guest fault device start memory config) memory :=
  region_bits_eq walk guest fault device start memory config

open RV32Leaf RV32Scalar RV32Block RV32Words

def window : ReadWindow := fun memory resolve fetch ziccif pc =>
  resolve = Protected.identityMap ∧ Protected.mappedWindow 0x81ff#32 memory resolve fetch ziccif pc

theorem windows {memory : Physical} {resolve : Resolve} {fetch : Fetch} {ziccif : Bool}
    {pc : UInt32} {count : Nat} (mapped : AtWords (window memory resolve fetch ziccif) pc count) :
    AtWords (Protected.mappedWindow 0x81ff#32 memory resolve fetch ziccif) pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih => exact ⟨mapped.1.2, ih mapped.2⟩

theorem flat {memory : Physical} {fetch : Fetch} {ziccif : Bool} {pc : UInt32} {count : Nat}
    (mapped : AtWords (Protected.mappedWindow 0x81ff#32 memory Protected.identityMap fetch ziccif) pc count) :
    AtWords (window memory Protected.identityMap fetch ziccif) pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih => exact ⟨⟨rfl, mapped.1⟩, ih mapped.2⟩

theorem linked {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes)
    (low : 0x20000 ≤ pc.toNat) (high : pc.toNat + bytes.length ≤ 0x21000)
    (walk : Walk) (guest : Guest) (fault : Fault) (device : Device) (start : BitVec 32 → BitVec 32) :
    ScheduledResult (bits walk guest fault device start) window compressed pc bytes
      (fun regs => invoke regs count 10 source) := by
  let state : Attributes.State := {
    protection := ⟨⟨Vector.replicate 64 0x9c#8, Vector.replicate 64 0x81ff#32, .Machine,
      ⟨0, fun _ _ => (0, .CannotSplit)⟩⟩, .inl rfl, rfl⟩
    attrs := Functions.StrictPma.code true, execute := rfl, tail := [] }
  let config : Config := ⟨state, 0, 0x4014112d, 0, 0, .inl rfl⟩
  refine linked_schedule (reader := bits walk guest fault device start) (window := window) config ?_
    (fun mappedWords mode snapshot tail => Checked.reads (windows mappedWords) mode
      (bits_eq walk guest fault device start _ snapshot) tail) proof ok ending mapped
  intro block matched
  rw [Protected.byte_count matched] at high
  exact ⟨_, Protected.identityMap, fun ziccif => flat (Protected.flat_words 0x81ff#32 _ ziccif pc _ low high (by omega))⟩

end LeanNative.RV32Sail.Bare
