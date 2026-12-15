import Decode
import LeanNative.Semantics.RV32MemoryLocality
import LeanNative.Semantics.RV32ScalarLoaded

set_option autoImplicit false

namespace LeanNative.RV32Sail

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Scalar RV32Block RV32Words Sail.ArchSem

def FullWord (low second : UInt8) : Prop :=
  ∀ compressed, rvcProfile (profile compressed) (second.toBitVec ++ low.toBitVec) = pure false

def Matches : List Assignment → List UInt8 → Prop
  | [], [low, second, third, high] => FullWord low second ∧ ∀ tail, decodePrefix decodeProfile tail
      (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) = pure (.JALR (0, index 1, index 0))
  | head :: rest, low :: second :: third :: high :: bytes =>
    FullWord low second ∧ (∀ tail, decodePrefix decodeProfile tail
      (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) = pure (expected head)) ∧
    Matches rest bytes
  | _, _ => False

def MappedWords (pc : UInt32) (bytes : List UInt8) : Prop :=
  match scan (image pc bytes) pc bytes.length with
  | some block => Matches block bytes
  | none => False

noncomputable def decodeAt (compressed : Bool) (fetch : Fetch) (tail : BitVec 32 → SailM instruction)
    (pc : UInt32) : SailM instruction :=
  match fetch (pc + 3), fetch (pc + 2), fetch (pc + 1), fetch pc with
  | some high, some third, some second, some low =>
    let word := high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec
    if pc.toNat % (if compressed then 2 else 4) = 0 then do
      if ← rvcProfile (profile compressed) (second.toBitVec ++ low.toBitVec) then
        throw Sail.Error.Exit
      else decodePrefix decodeProfile (tail word) word
    else throw Sail.Error.Exit
  | _, _, _, _ => throw Sail.Error.Exit

noncomputable def fetchOne (compressed : Bool) (fetch : Fetch) (tail : BitVec 32 → SailM instruction) : SailM instruction := do
  decodeAt compressed fetch tail (UInt32.ofBitVec (← readReg Register.PC))

noncomputable def drive (compressed : Bool) (next : SailM instruction) : Nat → SailM (List ExecutionResult)
  | 0 => pure []
  | fuel + 1 => do
    let inst ← next
    prepareWord
    let status ← executeDecoded compressed inst
    tick_pc ()
    let results ← drive compressed next fuel
    pure (status :: results)

noncomputable def fetched (compressed : Bool) (fetch : Fetch) (tail : BitVec 32 → SailM instruction) :=
  drive compressed (fetchOne compressed fetch tail)

variable {fetch : Fetch} {pc : UInt32} {bytes : List UInt8} {compressed : Bool}

def AtWords (test : UInt32 → Prop) : UInt32 → Nat → Prop
  | _, 0 => True
  | start, count + 1 => test start ∧ AtWords test (start + 4) count

theorem AtWords.all {test : UInt32 → Prop} (every : ∀ address, test address) (start : UInt32) (count : Nat) :
    AtWords test start count := by
  induction count generalizing start with
  | zero => trivial
  | succ count ih => exact ⟨every start, ih _⟩

noncomputable def readCurrent (reader : UInt32 → SailM instruction) : SailM instruction := do
  reader (UInt32.ofBitVec (← readReg Register.PC))

theorem fetch_one {low second third high : UInt8} {inst : instruction}
    (entry : aligned compressed pc) (width : FullWord low second)
    (loaded : Loaded fetch pc (low :: second :: third :: high :: bytes))
    (decoded : ∀ tail, decodePrefix decodeProfile tail
      (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) = pure inst)
    (regs : Reg → UInt32) (pending : UInt32) (tail : BitVec 32 → SailM instruction)
    {reader : UInt32 → SailM instruction} (same : reader pc = decodeAt compressed fetch tail pc) :
    ClockRuns (readCurrent reader) ⟨⟨pc, regs⟩, pending⟩ inst ⟨⟨pc, regs⟩, pending⟩ ∧
      Loaded fetch (pc + 4) bytes := by
  simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
  refine ⟨?_, loaded.2.2.2.2⟩
  unfold readCurrent
  have readPC : ClockRuns (readReg Register.PC) ⟨⟨pc, regs⟩, pending⟩ pc.toBitVec ⟨⟨pc, regs⟩, pending⟩ :=
    .read Cell.pc ⟨.PC, rfl⟩ rfl (fun value => pure value) .done
  apply Effects.bind readPC
  unfold aligned at entry
  simp only [same, decodeAt, UInt32.ofBitVec_toBitVec, loaded.1, loaded.2.1, loaded.2.2.1, loaded.2.2.2.1,
    entry, ite_true, width compressed, decoded]
  exact .done

theorem compressed_rejected (tail : BitVec 32 → SailM instruction) :
    decodeAt true (image 0 [1, 0, 0x67, 0x80]) tail 0 = throw Sail.Error.Exit := by rfl

theorem misaligned_word (tail : BitVec 32 → SailM instruction) :
    decodeAt false (image 2 [0x67, 0x80, 0, 0]) tail 2 = throw Sail.Error.Exit ∧
    decodeAt true (image 2 [0x67, 0x80, 0, 0]) tail 2 = pure (.JALR (0, index 1, index 0)) := by
  exact ⟨rfl, rfl⟩

theorem fetched_run (block : List Assignment) (entry : aligned compressed pc) (loaded : Loaded fetch pc bytes)
    (matched : Matches block bytes) (ok : block.all (fun assign => supported assign.action) = true)
    (regs : Reg → UInt32) (pending : UInt32) (tail : BitVec 32 → SailM instruction)
    (valid : aligned compressed (block.foldl (update (fun _ => 0)) regs 1 &&& 0xfffffffe))
    (reader : UInt32 → SailM instruction)
    (sameAt : AtWords (fun address => reader address = decodeAt compressed fetch tail address) pc (block.length + 1)) :
    let out := block.foldl (update (fun _ => 0)) regs
    let target := out 1 &&& 0xfffffffe
    ClockRuns (drive compressed (readCurrent reader) (block.length + 1)) ⟨⟨pc, regs⟩, pending⟩
      (List.replicate (block.length + 1) RETIRE_SUCCESS) ⟨⟨target, out⟩, target⟩ := by
  induction block generalizing pc regs pending bytes with
  | nil =>
    unfold Matches at matched
    split at matched <;> try contradiction
    obtain ⟨readInst, _⟩ := fetch_one entry matched.1 loaded matched.2 regs pending tail (reader := reader) sameAt.1
    rw [List.length_nil, drive]
    apply Effects.bind readInst
    apply Effects.bind (prepare _ _)
    apply Effects.bind (return_correct ⟨pc, regs⟩ _ valid)
    apply Effects.bind (commitPC _ _)
    exact .done
  | cons head rest ih =>
    unfold Matches at matched
    split at matched <;> try contradiction
    rename_i same
    cases same
    obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨readInst, mapped⟩ := fetch_one entry matched.1 loaded matched.2.1 regs pending tail (reader := reader) sameAt.1
    rw [List.length_cons, drive, List.replicate_succ]
    apply Effects.bind readInst
    apply Effects.bind (prepare _ _)
    rw [execute_expected compressed head first]
    apply Effects.bind ((dispatch_correct pc regs head first).liftClock (pc + 4))
    apply Effects.bind (commitPC _ _)
    have next : aligned compressed (pc + 4) := by
      cases compressed <;> simp [aligned, UInt32.toNat_add] at entry ⊢ <;> omega
    apply Effects.bind (ih next mapped matched.2.2 others _ _ valid sameAt.2)
    exact .done

def FetchedResult (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧ Matches block bytes ∧
    ∀ fetch, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) pending,
      aligned compressed (regs 1 &&& 0xfffffffe) → ∃ out,
        let target := regs 1 &&& 0xfffffffe
        (∀ tail, ClockRuns (fetched compressed fetch tail (block.length + 1)) ⟨⟨pc, regs⟩, pending⟩
          (List.replicate (block.length + 1) RETIRE_SUCCESS) ⟨⟨target, out⟩, target⟩) ∧
        out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
        ∀ allowed data, RV32Memory.run fetch allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
          some ⟨⟨target, out⟩, data⟩

def DrivenResult (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧ Matches block bytes ∧
    ∀ fetch, Loaded fetch pc bytes → ∀ (regs : Reg → UInt32) pending,
      aligned compressed (regs 1 &&& 0xfffffffe) → ∃ out,
        let target := regs 1 &&& 0xfffffffe
        (∀ tail reader, AtWords (fun address => reader address = decodeAt compressed fetch tail address)
          pc (block.length + 1) → ClockRuns (drive compressed (readCurrent reader) (block.length + 1))
          ⟨⟨pc, regs⟩, pending⟩ (List.replicate (block.length + 1) RETIRE_SUCCESS) ⟨⟨target, out⟩, target⟩) ∧
        out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
        ∀ allowed data, RV32Memory.run fetch allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
          some ⟨⟨target, out⟩, data⟩

theorem linked_driven {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes) :
    DrivenResult compressed pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨block, found, _, runs⟩ := linked_return proof ok ending
  simp only [MappedWords, covers, found] at mapped ok
  refine ⟨block, found, mapped, ?_⟩
  intro code loaded regs pending valid
  obtain ⟨out, _, result, frame, localRun⟩ := runs regs pending valid
  refine ⟨out, ?_, result, frame, localRun code loaded⟩
  intro tail
  have body := clocked_correct pc pending regs block ok
  have link := frame 1 (by decide)
  have same : out = block.foldl (update (fun _ => 0)) regs := by
    obtain ⟨other, again, earlier⟩ := linked_clock proof (by simp only [covers, found, ok])
    rw [found] at again
    cases again
    obtain ⟨before, clock, steps, _⟩ := earlier regs pending (fun _ => false) (fun _ => 0)
    have eq := congrArg (fun state => state.cpu.regs) (Effects.deterministic clock body).2
    have full := localRun code loaded (fun _ => false) (fun _ => 0)
    rw [RV32Memory.run_append (run_loaded loaded steps (fun _ => false))] at full
    have retInst := fetch_loaded loaded (show fetchInst (image pc bytes) (finish pc block) =
      some (.jalr 0 1 0) by simpa [endsRet, found] using ending)
    simp [RV32Memory.run, RV32Memory.step, RV32Leaf.step, retInst, execute, State.write] at full
    exact full.2.symm.trans eq
  rw [← link, same]
  rw [← link, same] at valid
  exact fetched_run block proof.entry loaded mapped ok regs pending tail valid

theorem linked_fetched {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes) :
    FetchedResult compressed pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨block, found, matched, runs⟩ := linked_driven proof ok ending mapped
  refine ⟨block, found, matched, ?_⟩
  intro code loaded regs pending valid
  obtain ⟨out, clock, value, frame, localRun⟩ := runs code loaded regs pending valid
  refine ⟨out, ?_, value, frame, localRun⟩
  intro tail
  exact clock tail (decodeAt compressed code tail) (AtWords.all (fun _ => rfl) _ _)

theorem FetchedResult.agree {left right : (Reg → UInt32) → UInt32}
    (first : FetchedResult compressed pc bytes left) (second : FetchedResult compressed pc bytes right)
    (loaded : Loaded fetch pc bytes) (regs : Reg → UInt32)
    (valid : aligned compressed (regs 1 &&& 0xfffffffe)) : left regs = right regs := by
  obtain ⟨block, found, _, runs⟩ := first
  obtain ⟨other, scanned, _, replay⟩ := second
  rw [found] at scanned
  cases scanned
  obtain ⟨_, ran, lhs, _⟩ := runs fetch loaded regs 0 valid
  obtain ⟨_, again, rhs, _⟩ := replay fetch loaded regs 0 valid
  let reject : BitVec 32 → SailM instruction := fun _ => throw Sail.Error.Exit
  have same := (Effects.deterministic (ran reject) (again reject)).2
  exact lhs.symm.trans ((congrArg (fun state => state.cpu.regs 10) same).trans rhs)

theorem missing_byte (start final : Machine) (tail : BitVec 32 → SailM instruction)
    (missing : fetch start.cpu.pc = none ∨ fetch (start.cpu.pc + 1) = none ∨
      fetch (start.cpu.pc + 2) = none ∨ fetch (start.cpu.pc + 3) = none) (inst : instruction) :
    ¬ ClockRuns (fetchOne compressed fetch tail) start inst final := by
  intro claimed
  generalize eq : fetchOne compressed fetch tail = action at claimed
  cases claimed with
  | read cell slot mapped next rest =>
    change cell.port = some slot at mapped
    cases slot
    cases eq
    have same : cell = Cell.pc := Cell.unique _ _ (by rw [mapped]; rfl)
    subst cell
    cases mapped
    change ClockRuns (decodeAt compressed fetch tail start.cpu.pc) start inst final at rest
    unfold decodeAt at rest
    split at rest
    · rename_i high third second low highEq thirdEq secondEq lowEq
      simp [highEq, thirdEq, secondEq, lowEq] at missing
    · cases rest
  | done => cases eq
  | write => cases eq

theorem missing_high_byte (start final : Machine) (tail : BitVec 32 → SailM instruction)
    (missing : fetch (start.cpu.pc + 3) = none) (inst : instruction) :
    ¬ ClockRuns (fetchOne compressed fetch tail) start inst final :=
  missing_byte start final tail (.inr (.inr (.inr missing))) inst

open RV32Memory in
theorem loaded_view (executable allowed : Writable) (data : Bytes) :
    Loaded (executableView executable allowed data) pc bytes ↔
      ∀ index byte, bytes[index]? = some byte →
        let address := pc + UInt32.ofNat index
        executable address = true ∧ allowed address = false ∧ data address = byte := by
  rw [loaded_iff_bytes]
  simp [executableView, and_assoc]

def Backing (pc : UInt32) (bytes : List UInt8) (executable allowed : RV32Memory.Writable)
    (data : RV32Memory.Bytes) : Prop :=
  ∀ index byte, bytes[index]? = some byte →
    let address := pc + UInt32.ofNat index
    executable address = true ∧ allowed address = false ∧ data address = byte

def LiveResult (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  (∃ executable allowed data, Backing pc bytes executable allowed data) ∧
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧ Matches block bytes ∧
    ∀ (executable allowed : RV32Memory.Writable) (data : RV32Memory.Bytes),
      Backing pc bytes executable allowed data →
      ∀ (regs : Reg → UInt32) pending, aligned compressed (regs 1 &&& 0xfffffffe) → ∃ out,
        let target := regs 1 &&& 0xfffffffe
        (∀ tail, ClockRuns (fetched compressed (RV32Memory.executableView executable allowed data) tail
          (block.length + 1)) ⟨⟨pc, regs⟩, pending⟩ (List.replicate (block.length + 1) RETIRE_SUCCESS)
          ⟨⟨target, out⟩, target⟩) ∧ out 10 = result regs ∧
        (∀ reg, temporary reg = false → out reg = regs reg) ∧
        ∀ rom, RV32Memory.liveRun executable rom allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
          some ⟨⟨target, out⟩, data⟩

theorem FetchedResult.live {result : (Reg → UInt32) → UInt32}
    (proof : FetchedResult compressed pc bytes result) (loaded : Loaded (image pc bytes) pc bytes) :
    LiveResult compressed pc bytes result := by
  constructor
  · refine ⟨fun address => (image pc bytes address).isSome, fun address => (image pc bytes address).isNone,
      fun address => (image pc bytes address).getD 0, ?_⟩
    intro index byte found
    simp [loaded_iff_bytes.mp loaded index byte found]
  obtain ⟨block, found, matched, runs⟩ := proof
  refine ⟨block, found, matched, ?_⟩
  intro executable allowed data backing regs pending valid
  obtain ⟨out, clock, value, frame, localRun⟩ := runs _ ((loaded_view executable allowed data).mpr backing)
    regs pending valid
  refine ⟨out, clock, value, frame, ?_⟩
  intro rom
  rw [RV32Memory.liveRun_eq]
  exact RV32Memory.lift_mapped (localRun allowed data) rom

theorem writable_byte (start final : Machine) (tail : BitVec 32 → SailM instruction)
    (executable allowed : RV32Memory.Writable) (data : RV32Memory.Bytes)
    (writable : allowed start.cpu.pc = true ∨ allowed (start.cpu.pc + 1) = true ∨
      allowed (start.cpu.pc + 2) = true ∨ allowed (start.cpu.pc + 3) = true) (inst : instruction) :
    ¬ ClockRuns (fetchOne compressed (RV32Memory.executableView executable allowed data) tail) start inst final := by
  apply missing_byte
  rcases writable with access | access | access | access <;> simp [RV32Memory.executableView, access]

theorem writable_high_byte (start final : Machine) (tail : BitVec 32 → SailM instruction)
    (executable allowed : RV32Memory.Writable) (data : RV32Memory.Bytes)
    (writable : allowed (start.cpu.pc + 3) = true) (inst : instruction) :
    ¬ ClockRuns (fetchOne compressed (RV32Memory.executableView executable allowed data) tail) start inst final :=
  writable_byte start final tail executable allowed data (.inr (.inr (.inr writable))) inst

end LeanNative.RV32Sail
