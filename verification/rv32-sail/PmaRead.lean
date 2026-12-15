import PmaFetch
import PmpRead

set_option autoImplicit false

namespace LeanNative.RV32Sail.Attributes

open LeanRV32D LeanRV32D.Functions.StrictPma RV32Leaf RV32Scalar RV32Block RV32Words

def priority (priv : Privilege) (addr : BitVec 34) (width : Nat) :=
  check_pma_with_pmp_priority (.InstructionFetch ()) .PBMT_PMA priv (.Physaddr addr) width false

def result (regions : List PMA_Region) (action : SailM Status) : Option Phys_Mem_Access_Info :=
  match action with
  | .impure (.inl (.ok (.regRead .pma_regions none))) next =>
    match next regions with
    | .pure (.Ok info) => some info
    | _ => none
  | _ => none

theorem result_iff (regions : List PMA_Region) (action : SailM Status) (info : Phys_Mem_Access_Info) :
    result regions action = some info ↔ ReadsRegions regions (.Ok info) action := by
  constructor
  · unfold result
    iterate 2 (split; case h_2 => exact fun impossible => nomatch impossible)
    intro eq
    cases eq
    apply ReadsRegions.step
    assumption
  · intro trace
    cases trace with | step done => simp only [result, done]

def after (priv : Privilege) (addr : BitVec 34) (width : Nat) (status : Status) : SailM Status := do
  match status with
  | .Ok info => pure (.Ok info)
  | .Err pma =>
    match ← Functions.StrictPmp.pmpCheck (.Physaddr addr) width (.InstructionFetch ()) priv with
    | some pmp => pure (.Err pmp)
    | none => pure (.Err pma)

theorem dispatch (priv : Privilege) (addr : BitVec 34) (width : Nat) :
    priority priv addr width = (fetch addr width >>= after priv addr width) := rfl

theorem respond (priv : Privilege) (addr : BitVec 34) (width : Nat) (regions : List PMA_Region)
    (status : Status) (trace : ReadsRegions regions status (fetch addr width)) :
    ∃ next : List PMA_Region → SailM Status,
      priority priv addr width = .impure (.inl (.ok (.regRead .pma_regions none))) next ∧
      next regions = after priv addr width status := by
  rw [dispatch]
  generalize fetch addr width = action at *
  cases trace with
  | step done =>
    refine ⟨_, rfl, ?_⟩
    rw [done]
    rfl

open LeanRV32D.Functions.StrictPmp in
theorem fault_priority (priv : Privilege) (addr : BitVec 34) (width : Nat) (regions : List PMA_Region)
    (pma : ExceptionType) (pmp : Option ExceptionType) (cfg : Config) (addresses : Addresses)
    (trace : ReadsRegions regions (.Err pma) (fetch addr width))
    (check : FirstEntry cfg addresses pmp (pmpCheck (.Physaddr addr) width (.InstructionFetch ()) priv)) :
    ∃ (next : List PMA_Region → SailM Status) (first second : Config → SailM Status)
      (finish : Addresses → SailM Status),
      priority priv addr width = .impure (.inl (.ok (.regRead .pma_regions none))) next ∧
      next regions = .impure (.inl (.ok (.regRead .pmpcfg_n none))) first ∧
      first cfg = .impure (.inl (.ok (.regRead .pmpcfg_n none))) second ∧
      second cfg = .impure (.inl (.ok (.regRead .pmpaddr_n none))) finish ∧
      finish addresses = .pure (.Err (pmp.getD pma)) := by
  obtain ⟨next, action, done⟩ := respond priv addr width _ _ trace
  obtain ⟨first, start, more⟩ := ReadThen.expose check
  obtain ⟨second, again, last⟩ := ReadThen.expose more
  obtain ⟨finish, address, reply⟩ := ReadThen.expose last
  let answer : Option ExceptionType → SailM Status := fun result => match result with
    | some err => pure (.Err err)
    | none => pure (.Err pma)
  refine ⟨next, fun value => first value >>= answer, fun value => second value >>= answer,
    fun value => finish value >>= answer, action, ?_, ?_, ?_, ?_⟩
  · rw [done, after, start]
    rfl
  · dsimp only
    rw [again]
    rfl
  · dsimp only
    rw [address]
    rfl
  · dsimp only
    rw [reply]
    cases pmp <;> rfl

structure RegionState (napot : BitVec 32) (pmaBase pmaSize : BitVec 64) where
  protection : Protected.Executable napot
  attrs : PMA
  execute : attrs.executable = true
  tail : List PMA_Region
  bound : pmaBase.toNat + pmaSize.toNat < 2^64 := by decide
  pmaCovers : pmaBase.toNat ≤ Functions.StrictPmp.lower napot ∧
    Functions.StrictPmp.upper napot ≤ pmaBase.toNat + pmaSize.toNat := by decide
  belowClint : Functions.StrictPmp.upper napot ≤ 33554432 := by decide

abbrev State := RegionState 0x81ff#32 0x20000#64 0x1000#64

def RegionState.region {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (state : RegionState napot pmaBase pmaSize) : PMA_Region :=
  segment pmaBase pmaSize state.attrs

def read (memory : Physical) (state : Protected.Snapshot) (regions : List PMA_Region) : ReadBits :=
  fun addr width =>
    match result regions (priority state.privilege addr width) with
    | none => none
    | some info => Protected.readBits memory { state with split :=
        ⟨state.split.hart, fun _ _ => (info.granule_size_exp, info.splittable)⟩ } addr width

def regionBits {napot : BitVec 32} {pmaBase pmaSize : BitVec 64} (memory : Physical)
    (state : RegionState napot pmaBase pmaSize) : ReadBits :=
  read memory state.protection.toSnapshot (state.region :: state.tail)

def bits (memory : Physical) (state : State) : ReadBits := regionBits memory state

theorem denied (memory : Physical) (state : Protected.Snapshot) (regions : List PMA_Region)
    (addr : BitVec 34) (width : Nat) (err : ExceptionType)
    (trace : ReadsRegions regions (.Err err) (fetch addr width)) :
    read memory state regions addr width = none := by
  obtain ⟨next, action, done⟩ := respond state.privilege addr width _ _ trace
  simp only [read, action, result, done]
  unfold after
  cases Functions.StrictPmp.pmpCheck (.Physaddr addr) width (.InstructionFetch ()) state.privilege with
  | pure reply => cases reply <;> rfl
  | impure => rfl

theorem revoked (memory : Physical) (state : State) (width : Nat) (size : width = 2 ∨ width = 4) :
    read memory state.protection.toSnapshot (page { state.attrs with executable := false } :: state.tail)
      0x20000#34 width = none := by
  apply denied _ _ _ _ _ _ (pageDeny _ _ _ _ size (by decide) _ rfl)
  rcases size with rfl | rfl <;> decide

theorem region_bits_eq {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (memory : Physical) (state : RegionState napot pmaBase pmaSize) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside napot addr width)
    (aligned : addr.toNat % width = 0) :
    regionBits memory state addr width = Protected.bits memory state.protection addr width := by
  obtain ⟨next, action, done⟩ := respond state.protection.privilege addr width _ _
    (segmentPermit pmaBase pmaSize state.attrs state.tail addr width state.bound size
      (Nat.le_trans state.pmaCovers.1 contained.1) (Nat.le_trans contained.2 state.pmaCovers.2)
      state.execute aligned)
  have ok : result (state.region :: state.tail) (priority state.protection.privilege addr width) =
      some ⟨.CannotSplit, 0⟩ := by
    apply (result_iff ..).mpr
    rw [action]
    exact ReadsRegions.step done
  simp only [regionBits, read, ok, Protected.bits, Protected.readBits, Protected.checked,
    Split.onSingle_eq addr width _ _ _ aligned]

theorem bits_eq (memory : Physical) (state : State) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (contained : Protected.Inside 0x81ff#32 addr width)
    (aligned : addr.toNat % width = 0) :
    bits memory state addr width = Protected.bits memory state.protection addr width :=
  region_bits_eq memory state addr width size contained aligned

theorem decode_eq {memory : Physical} {resolve : Resolve} {fetchBytes : Fetch} {ziccif : Bool} {pc : UInt32}
    (mapped : Protected.mappedWindow 0x81ff#32 memory resolve fetchBytes ziccif pc)
    (compressed : Bool) (state : State) (tail : BitVec 32 → SailM instruction) :
    decodeReads compressed ziccif (bits memory state) resolve tail pc = decodeAt compressed fetchBytes tail pc := by
  rw [← Protected.decode_eq mapped compressed state.protection tail]
  by_cases entry : pc.toNat % (if compressed then 2 else 4) = 0
  case neg => simp only [decodeReads, entry, ite_false]
  have even : pc.toNat % 2 = 0 := by cases compressed <;> simp at entry <;> omega
  have physical := mapped.1.2 even
  have inside := mapped.2
  split at physical
  · rename_i full
    rw [ite_eq_left full] at inside
    simp only [decodeReads, ite_eq_left full, bits_eq memory state _ _ (.inr rfl) inside physical]
  · rename_i halves
    rw [ite_eq_right halves] at inside
    simp only [decodeReads, halves, ite_false, bits_eq memory state _ _ (.inl rfl) inside.1 physical.1,
      bits_eq memory state _ _ (.inl rfl) inside.2 physical.2]

theorem reads {memory : Physical} {resolve : Resolve} {fetchBytes : Fetch} {ziccif : Bool}
    {pc : UInt32} {count : Nat}
    (mapped : AtWords (Protected.mappedWindow 0x81ff#32 memory resolve fetchBytes ziccif) pc count)
    (compressed : Bool) (state : State) (tail : BitVec 32 → SailM instruction) :
    AtWords (fun address => decodeReads compressed ziccif (bits memory state) resolve tail address =
      decodeAt compressed fetchBytes tail address) pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih => exact ⟨decode_eq mapped.1 compressed state tail, ih mapped.2⟩

theorem linked {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes)
    (low : 0x20000 ≤ pc.toNat) (high : pc.toNat + bytes.length ≤ 0x21000) :
    ScheduledResult bits (Protected.mappedWindow 0x81ff#32) compressed pc bytes
      (fun regs => invoke regs count 10 source) := by
  let state : State := {
    protection := ⟨⟨Vector.replicate 64 0x9c#8, Vector.replicate 64 0x81ff#32, .User,
      ⟨0, fun _ _ => (0, .CannotSplit)⟩⟩, .inl rfl, rfl⟩
    attrs := code true, execute := rfl, tail := [] }
  refine linked_schedule (reader := bits) (window := Protected.mappedWindow 0x81ff#32) state ?_
    reads proof ok ending mapped
  intro block matched
  rw [Protected.byte_count matched] at high
  exact ⟨_, Protected.identityMap, fun ziccif => Protected.flat_words 0x81ff#32 _ ziccif pc _ low high (by omega)⟩

end LeanNative.RV32Sail.Attributes
