import BareLinked
import SchedulerTrace

set_option autoImplicit false

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions.BareFetch LeanRV32D.Functions.Scheduler

namespace LeanNative.RV32Sail.Bare

def replyOf (response : Response) : Reply := reg response.1 response.2

theorem resume {α : Type} {initial : List Response} {suffix : List Reply}
    {start rest : SailM α} {result : α} (before : Reads initial start rest)
    (after : Functions.Scheduler.Runs suffix rest result) :
    Functions.Scheduler.Runs (initial.map replyOf ++ suffix) start result := by
  induction before with
  | done => exact after
  | step _ ih => exact .step (ih after)

def busReply (memory : Physical) (addr : BitVec 34) (width : Nat) : Reply :=
  ⟨.inl (.ok (.memRead (RamEffect.request addr width))), answer memory (RamEffect.request addr width)⟩

def dataTrace {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (memory : Physical)
    (config : RegionConfig napot pmaBase pmaSize) (addr : BitVec 32) (width : Nat) : List Reply :=
  (regionResponses config).map replyOf ++ [busReply memory (addr.zeroExtend 34) width]

theorem granule (walk : Walk) (guest : Guest) (fault : Functions.BareFetch.Fault) (device : Device)
    {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (config : RegionConfig napot pmaBase pmaSize)
    (memory : Physical) (start addr : BitVec 32) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot (addr.zeroExtend 34) width)
    (aligned : addr.toNat % width = 0) {value : BitVec (8 * width)}
    (bytes : readBits memory (addr.zeroExtend 34) width = some value) :
    Functions.Scheduler.Runs (dataTrace memory config addr width) (fetch_bytes walk guest fault (reader device) start addr width)
      (.FetchBytes_Success value) := by
  apply resume (regionTransaction walk guest fault device config start addr width size contained aligned)
  unfold readBits at bytes
  rw [read_response memory _ size] at bytes
  unfold busReply
  cases reply : answer memory (RamEffect.request (addr.zeroExtend 34) width) with
  | error failure => rw [reply] at bytes; contradiction
  | ok pair =>
    cases pair
    rw [reply] at bytes
    change some _ = some value at bytes
    cases Option.some.inj bytes
    exact .step .done

def profile {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) : Bool :=
  (Functions._get_Misa_C config.isa).toNat == 1

def header {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) (pc : BitVec 32) : List Reply :=
  headReads pc [reg .misa config.isa] [] ++ [reg .PC pc, reg .PC pc]

abbrev scheduled (walk : Walk) (guest : Guest) (fault : Functions.BareFetch.Fault) (device : Device)
    (exception : Functions.Scheduler.Fault) (external : External) :=
  Functions.Scheduler.fetch (fetch_bytes walk guest fault (reader device)) zcaModel ziccifModel exception external ()

theorem zcaEnabled {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    {config : RegionConfig napot pmaBase pmaSize} (cOn : profile config = true) :
    Functions.Scheduler.Runs [reg .misa config.isa] zcaModel true := by
  have eq1 : (Functions._get_Misa_C config.isa).toNat = 1 := Nat.eq_of_beq_eq_true cOn
  have bit : Functions._get_Misa_C config.isa = 1#1 := BitVec.eq_of_toNat_eq eq1
  have run := zcaRead config.isa
  rw [bit] at run
  exact run

theorem wideTrace (walk : Walk) (guest : Guest) (fault : Functions.BareFetch.Fault) (device : Device)
    (exception : Functions.Scheduler.Fault) (external : External)
    {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (config : RegionConfig napot pmaBase pmaSize)
    (memory : Physical) (pc word : BitVec 32) (contained : Protected.Inside napot (pc.zeroExtend 34) 4)
    (aligned : pc.toNat % 4 = 0) (validPC : valid pc (profile config) = true)
    (widePC : Functions.Scheduler.is_aligned_vaddr (.Virtaddr pc) 4 = true)
    (bytes : readBits memory (pc.zeroExtend 34) 4 = some word)
    (full : base (Sail.BitVec.extractLsb word 15 0) (profile config) = true) :
    Functions.Scheduler.Runs (header config pc ++ dataTrace memory config pc 4 ++ [reg .misa config.isa])
      (scheduled walk guest fault device exception external) (.F_Base word) :=
  Functions.Scheduler.wide _ exception external pc word (zcaRead config.isa) ziccifRead validPC widePC
    (granule walk guest fault device config memory pc pc 4 (.inr rfl) contained aligned bytes) full

theorem rvcWideTrace (walk : Walk) (guest : Guest) (fault : Functions.BareFetch.Fault) (device : Device)
    (exception : Functions.Scheduler.Fault) (external : External)
    {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (config : RegionConfig napot pmaBase pmaSize)
    (memory : Physical) (pc word : BitVec 32) (cOn : profile config = true)
    (contained : Protected.Inside napot (pc.zeroExtend 34) 4)
    (aligned : pc.toNat % 4 = 0) (validPC : valid pc true = true)
    (widePC : Functions.Scheduler.is_aligned_vaddr (.Virtaddr pc) 4 = true)
    (bytes : readBits memory (pc.zeroExtend 34) 4 = some word)
    (rvc : base (Sail.BitVec.extractLsb word 15 0) true = false) :
    Functions.Scheduler.Runs (header config pc ++ dataTrace memory config pc 4 ++ [reg .misa config.isa])
      (scheduled walk guest fault device exception external) (.F_RVC (Sail.BitVec.extractLsb word 15 0)) :=
  Functions.Scheduler.rvcWide _ exception external pc word (zcaEnabled cOn) ziccifRead validPC widePC
    (granule walk guest fault device config memory pc pc 4 (.inr rfl) contained aligned bytes) rvc

theorem splitTrace (walk : Walk) (guest : Guest) (fault : Functions.BareFetch.Fault) (device : Device)
    (exception : Functions.Scheduler.Fault) (external : External)
    {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (config : RegionConfig napot pmaBase pmaSize)
    (memory : Physical) (pc : BitVec 32) (lo hi : BitVec 16) (validPC : valid pc (profile config) = true)
    (narrow : Functions.Scheduler.is_aligned_vaddr (.Virtaddr pc) 4 = false)
    (first : Protected.Inside napot (pc.zeroExtend 34) 2)
    (second : Protected.Inside napot ((BitVec.addInt pc 2).zeroExtend 34) 2)
    (even : pc.toNat % 2 = 0) (nextEven : (BitVec.addInt pc 2).toNat % 2 = 0)
    (low : readBits memory (pc.zeroExtend 34) 2 = some lo)
    (high : readBits memory ((BitVec.addInt pc 2).zeroExtend 34) 2 = some hi)
    (full : base lo (profile config) = true) :
    Functions.Scheduler.Runs (header config pc ++ dataTrace memory config pc 2 ++ [reg .misa config.isa] ++
      [reg .PC pc, reg .PC pc] ++ dataTrace memory config (BitVec.addInt pc 2) 2)
      (scheduled walk guest fault device exception external) (.F_Base (hi ++ lo)) :=
  Functions.Scheduler.split _ exception external pc lo hi (zcaRead config.isa) ziccifRead validPC
    (by rw [narrow]; rfl)
    (granule walk guest fault device config memory pc pc 2 (.inl rfl) first even low) full
    (granule walk guest fault device config memory pc _ 2 (.inl rfl) second nextEven high)

theorem rvcNarrowTrace (walk : Walk) (guest : Guest) (fault : Functions.BareFetch.Fault) (device : Device)
    (exception : Functions.Scheduler.Fault) (external : External)
    {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (config : RegionConfig napot pmaBase pmaSize)
    (memory : Physical) (pc : BitVec 32) (lo : BitVec 16) (cOn : profile config = true)
    (validPC : valid pc true = true)
    (narrow : Functions.Scheduler.is_aligned_vaddr (.Virtaddr pc) 4 = false)
    (first : Protected.Inside napot (pc.zeroExtend 34) 2) (even : pc.toNat % 2 = 0)
    (low : readBits memory (pc.zeroExtend 34) 2 = some lo)
    (rvc : base lo true = false) :
    Functions.Scheduler.Runs (header config pc ++ dataTrace memory config pc 2 ++ [reg .misa config.isa])
      (scheduled walk guest fault device exception external) (.F_RVC lo) :=
  Functions.Scheduler.rvcNarrow _ exception external pc lo (zcaEnabled cOn) ziccifRead validPC
    (by rw [narrow]; rfl)
    (granule walk guest fault device config memory pc pc 2 (.inl rfl) first even low) rvc

def fixtureConfig : Config :=
  ⟨{ protection := ⟨⟨Vector.replicate 64 0x9c#8, Vector.replicate 64 0x81ff#32, .Machine,
      ⟨0, fun _ _ => (0, .CannotSplit)⟩⟩, .inl rfl, rfl⟩
     attrs := Functions.StrictPma.code true, execute := rfl, tail := [] },
    0, 0x4014112d, 0, 0, .inl rfl⟩

def signerCodeConfig : RegionConfig 0x5fff#32 0x10000#64 0x10000#64 :=
  ⟨{ protection := ⟨⟨Vector.replicate 64 0x9c#8, Vector.replicate 64 0x5fff#32, .Machine,
      ⟨0, fun _ _ => (0, .CannotSplit)⟩⟩, .inl rfl, rfl⟩
     attrs := Functions.StrictPma.code true, execute := rfl, tail := [] },
    0, 0x4014112d, 0, 0, .inl rfl⟩

def backed (pc : UInt32) (bytes : List UInt8) : Physical :=
  fun addr => RV32Scalar.image pc bytes (UInt32.ofBitVec (addr.setWidth 32))

def WordTraces (action : SailM FetchResult) (memory : Physical) : UInt32 → List UInt8 → Prop
  | _, [] => True
  | pc, low :: second :: third :: high :: rest =>
    Functions.Scheduler.Runs (header fixtureConfig pc.toBitVec ++ dataTrace memory fixtureConfig pc.toBitVec 4 ++
      [reg .misa fixtureConfig.isa]) action
      (.F_Base (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec)) ∧
    WordTraces action memory (pc + 4) rest
  | _, _ => False

def ImageTraces (pc : UInt32) (bytes : List UInt8) : Prop :=
  bytes ≠ [] ∧ ∀ (walk : Walk) (guest : Guest) (fault : Functions.BareFetch.Fault) (device : Device)
    (exception : Functions.Scheduler.Fault) (external : External),
    WordTraces (scheduled walk guest fault device exception external) (backed pc bytes) pc bytes

theorem splitExample (walk : Walk) (guest : Guest) (fault : Functions.BareFetch.Fault) (device : Device)
    (exception : Functions.Scheduler.Fault) (external : External) :
    let memory := backed 0x20002 [0x33, 0x45, 0xb5, 0x00]
    Functions.Scheduler.Runs (header fixtureConfig 0x20002 ++ dataTrace memory fixtureConfig 0x20002 2 ++
      [reg .misa fixtureConfig.isa] ++ [reg .PC 0x20002, reg .PC 0x20002] ++ dataTrace memory fixtureConfig 0x20004 2)
      (scheduled walk guest fault device exception external) (.F_Base 0x00b54533) := by
  intro memory
  exact splitTrace walk guest fault device exception external fixtureConfig memory 0x20002 0x4533 0x00b5
    rfl rfl (by unfold Protected.Inside; decide +kernel) (by unfold Protected.Inside; decide +kernel)
    rfl rfl (by rw [read_half]; rfl) (by rw [read_half]; rfl) rfl

end LeanNative.RV32Sail.Bare
