import RamEffect
import Fetch

set_option autoImplicit false

namespace LeanNative.RV32Sail

open LeanRV32D LeanRV32D.Functions LeanRV32D.RamEffect Sail.ArchSem RV32Leaf

abbrev Physical := BitVec 34 → Option UInt8

def answer (memory : Physical) (req : MemRequest) :
    Except Unit (BitVec (8 * req.size) × BitVec req.numTag) :=
  match req with
  | ⟨.AK_Read (.Read_plain, .InstructionFetch ()), address, (), 4, 0⟩ =>
    match memory (address + 3), memory (address + 2), memory (address + 1), memory address with
    | some high, some third, some second, some low =>
      .ok (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec, 0#0)
    | _, _, _, _ => .error ()
  | ⟨.AK_Read (.Read_plain, .InstructionFetch ()), address, (), 2, 0⟩ =>
    match memory (address + 1), memory address with
    | some second, some low => .ok (second.toBitVec ++ low.toBitVec, 0#0)
    | _, _ => .error ()
  | _ => .error ()

def serve {α : Type} (memory : Physical) (action : SailM α) : SailM α :=
  match action with
  | .impure (.inl (.ok (.memRead req))) next => next (answer memory req)
  | _ => throw Sail.Error.Exit

def readFetch (memory : Physical) (address : BitVec 34) (width : Nat) : Output width :=
  serve memory (instructionRead address width)

theorem read_response (memory : Physical) (address : BitVec 34) {width : Nat}
    (valid : width = 2 ∨ width = 4) :
    readFetch memory address width = match answer memory (request address width) with
      | .ok (value, _) => pure (value, ())
      | .error () => throw Sail.Error.Exit := by
  unfold readFetch
  rw [flaggedRead, rawRead]
  change resumeRead (width := width) (answer memory (request address width)) = _
  split <;> rename_i eq <;> rw [eq]
  · exact success (.inr valid) _ _
  · rfl

def readBits (memory : Physical) (address : BitVec 34) (width : Nat) : Option (BitVec (8 * width)) :=
  match readFetch memory address width with
  | .pure (value, ()) => some value
  | _ => none

theorem read_half (memory : Physical) (address : BitVec 34) :
    readBits memory address 2 = match memory (address + 1), memory address with
      | some second, some low => some (second.toBitVec ++ low.toBitVec)
      | _, _ => none := by
  unfold readBits
  rw [read_response memory address (.inl rfl)]
  simp only [answer, request]
  cases memory (address + 1) <;> cases memory address <;> rfl

theorem read_word (memory : Physical) (address : BitVec 34) :
    readBits memory address 4 =
      match memory (address + 3), memory (address + 2), memory (address + 1), memory address with
      | some high, some third, some second, some low =>
        some (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec)
      | _, _, _, _ => none := by
  unfold readBits
  rw [read_response memory address (.inr rfl)]
  simp only [answer, request]
  cases memory (address + 3) <;> cases memory (address + 2) <;>
    cases memory (address + 1) <;> cases memory address <;> rfl

theorem denied_high (memory : Physical) (address : BitVec 34) (missing : memory (address + 3) = none) :
    readFetch memory address 4 = throw Sail.Error.Exit := by
  rw [read_response memory address (.inr rfl)]
  simp only [request, answer, missing]

theorem wrong_kind (memory : Physical) (address : BitVec 34) :
    answer memory { request address 4 with accessKind := .AK_Read (.Read_RISCV_reserved, .InstructionFetch ()) } =
      .error () := by rfl

theorem reserved_denied (memory : Physical) (address : BitVec 34) :
    serve memory (do
      let kind ← read_kind_of_flags false false true
      read_ram kind (.InstructionFetch ()) (.Physaddr address) 4 false) =
      throw Sail.Error.Exit := by rfl

abbrev Resolve := UInt32 → BitVec 34

def Coherent (memory : Physical) (resolve : Resolve) (fetch : Fetch) : Prop :=
  ∀ pc : UInt32, pc.toNat % 2 = 0 →
    memory (resolve pc) = fetch pc ∧ memory (resolve pc + 1) = fetch (pc + 1) ∧
    (pc.toNat % 4 = 0 → memory (resolve pc + 2) = fetch (pc + 2) ∧ memory (resolve pc + 3) = fetch (pc + 3))

theorem coherent_witness (fetch : Fetch) : ∃ memory resolve, Coherent memory resolve fetch := by
  refine ⟨fun address => fetch (UInt32.ofBitVec (address.setWidth 32)),
    fun pc => pc.toBitVec.setWidth 34, ?_⟩
  intro pc _
  simp only [BitVec.setWidth_add _ _ (by decide : 32 ≤ 34),
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 34), BitVec.setWidth_eq]
  exact ⟨trivial, rfl, fun _ => ⟨rfl, rfl⟩⟩

abbrev ReadBits := BitVec 34 → (width : Nat) → Option (BitVec (8 * width))

noncomputable def decodeReads (compressed ziccif : Bool) (readBytes : ReadBits) (resolve : Resolve)
    (tail : BitVec 32 → SailM instruction) (pc : UInt32) : SailM instruction := do
  if pc.toNat % (if compressed then 2 else 4) = 0 then
    if pc.toNat % 4 = 0 ∧ ziccif = true then
      let some word := readBytes (resolve pc) 4 | throw Sail.Error.Exit
      if ← rvcProfile (profile compressed) (Sail.BitVec.extractLsb word 15 0) then
        throw Sail.Error.Exit
      else decodePrefix decodeProfile (tail word) word
    else
      let some low := readBytes (resolve pc) 2 | throw Sail.Error.Exit
      if ← rvcProfile (profile compressed) low then throw Sail.Error.Exit
      else
        let some high := readBytes (resolve (pc + 2)) 2 | throw Sail.Error.Exit
        let word := high ++ low
        decodePrefix decodeProfile (tail word) word
  else throw Sail.Error.Exit

noncomputable def ramDecodeAt (compressed ziccif : Bool) (memory : Physical) :=
  decodeReads compressed ziccif (readBits memory)

private theorem lower (high third second low : UInt8) :
    Sail.BitVec.extractLsb (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) 15 0 =
      second.toBitVec ++ low.toBitVec := by
  rw [BitVec.append_assoc (x₁ := high.toBitVec ++ third.toBitVec)]
  change BitVec.extractLsb' 0 16 ((high.toBitVec ++ third.toBitVec) ++ (second.toBitVec ++ low.toBitVec)) = _
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  simp

private theorem join_halves (high third second low : UInt8) :
    (high.toBitVec ++ third.toBitVec) ++ (second.toBitVec ++ low.toBitVec) =
      high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec := by
  rw [BitVec.append_assoc (x₁ := high.toBitVec ++ third.toBitVec)]
  rfl

def Window (memory : Physical) (resolve : Resolve) (fetch : Fetch) (ziccif : Bool) (pc : UInt32) : Prop :=
  pc.toNat % 2 = 0 →
    let upper := if pc.toNat % 4 = 0 ∧ ziccif = true then resolve pc + 2 else resolve (pc + 2)
    memory (resolve pc) = fetch pc ∧ memory (resolve pc + 1) = fetch (pc + 1) ∧
    memory upper = fetch (pc + 2) ∧ memory (upper + 1) = fetch (pc + 3)

theorem Coherent.window {memory : Physical} {resolve : Resolve} {fetch : Fetch}
    (mapped : Coherent memory resolve fetch) (ziccif : Bool) (pc : UInt32) :
    Window memory resolve fetch ziccif pc := by
  intro even
  obtain ⟨first, second, wide⟩ := mapped pc even
  refine ⟨first, second, ?_⟩
  split
  · rename_i full
    rw [BitVec.add_assoc, show (2 : BitVec 34) + 1 = 3 by rfl]
    exact wide full.1
  · have next : (pc + 2).toNat % 2 = 0 := by simp [UInt32.toNat_add]; omega
    obtain ⟨upper, last, _⟩ := mapped (pc + 2) next
    rw [UInt32.add_assoc, show (2 : UInt32) + 1 = 3 by rfl] at last
    exact ⟨upper, last⟩

theorem window_decode_eq {memory : Physical} {resolve : Resolve} {fetch : Fetch}
    (compressed ziccif : Bool)
    (tail : BitVec 32 → SailM instruction) (pc : UInt32) (mapped : Window memory resolve fetch ziccif pc) :
    ramDecodeAt compressed ziccif memory resolve tail pc = decodeAt compressed fetch tail pc := by
  by_cases entry : pc.toNat % (if compressed then 2 else 4) = 0
  case neg =>
    simp only [ramDecodeAt, decodeReads, decodeAt, entry, ite_false]
    split <;> rfl
  have even : pc.toNat % 2 = 0 := by cases compressed <;> simp at entry <;> omega
  obtain ⟨first, second, third, fourth⟩ := mapped even
  by_cases full : pc.toNat % 4 = 0 ∧ ziccif = true
  · simp only [ite_eq_left full, BitVec.add_assoc, show (2 : BitVec 34) + 1 = 3 by rfl] at third fourth
    simp only [ramDecodeAt, decodeReads, entry, ite_eq_left full, ite_true, read_word, first, second, third, fourth, decodeAt]
    cases fetch pc <;> cases fetch (pc + 1) <;> cases fetch (pc + 2) <;> cases fetch (pc + 3) <;>
      simp only [lower] <;> rfl
  · simp only [full, ite_false] at third fourth
    simp only [ramDecodeAt, decodeReads, entry, full, ite_true, ite_false, read_half, third, fourth, first, second, decodeAt]
    cases fetch pc <;> cases fetch (pc + 1) <;> cases fetch (pc + 2) <;> cases fetch (pc + 3) <;>
      simp only [join_halves, ite_self] <;> rfl

theorem ram_decode_eq {memory : Physical} {resolve : Resolve} {fetch : Fetch}
    (mapped : Coherent memory resolve fetch) (compressed ziccif : Bool)
    (tail : BitVec 32 → SailM instruction) (pc : UInt32) :
    ramDecodeAt compressed ziccif memory resolve tail pc = decodeAt compressed fetch tail pc := by
  exact window_decode_eq compressed ziccif tail pc (mapped.window ziccif pc)

private def splitMemory (address : BitVec 34) : Option UInt8 :=
  match address.toNat with
  | 0 => some 0x67
  | 1 => some 0x80
  | 8 | 9 => some 0
  | _ => none

theorem split_return (tail : BitVec 32 → SailM instruction) :
    ramDecodeAt true true splitMemory (fun pc => if pc = 4094 then 0 else 8) tail 4094 =
      pure (.JALR (0, index 1, index 0)) ∧
    ramDecodeAt true true splitMemory (fun pc => if pc = 4094 then 0 else 2) tail 4094 =
      throw Sail.Error.Exit := by
  simp only [ramDecodeAt, decodeReads, read_half]
  exact ⟨rfl, rfl⟩

theorem divergent_reads (tail : BitVec 32 → SailM instruction) :
    let resolve : Resolve := fun pc => if pc = 0 then 0 else 8
    ramDecodeAt false false splitMemory resolve tail 0 = pure (.JALR (0, index 1, index 0)) ∧
    ramDecodeAt false true splitMemory resolve tail 0 = throw Sail.Error.Exit ∧
    ¬ ∃ fetch, Coherent splitMemory resolve fetch := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [ramDecodeAt, decodeReads, read_half]; rfl
  · simp only [ramDecodeAt, decodeReads, read_word]; rfl
  · rintro ⟨fetch, mapped⟩
    have word := (mapped 0 rfl).2.2 rfl
    have half := (mapped 2 rfl).1
    have conflict := word.1.trans half.symm
    change (none : Option UInt8) = some 0 at conflict
    cases conflict

theorem split_window :
    let resolve : Resolve := fun pc => if pc = 0 then 0 else 8
    let fetch := RV32Scalar.image 0 [0x67, 0x80, 0, 0]
    AtWords (Window splitMemory resolve fetch false) 0 1 ∧
    ¬ AtWords (Window splitMemory resolve fetch true) 0 1 := by
  refine ⟨⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, trivial⟩, ?_⟩
  intro mapped
  have conflict := (mapped.1 rfl).2.2.1
  change (none : Option UInt8) = some 0 at conflict
  cases conflict

noncomputable def ramFetched (compressed ziccif : Bool) (memory : Physical) (resolve : Resolve)
    (tail : BitVec 32 → SailM instruction) :=
  drive compressed (do ramDecodeAt compressed ziccif memory resolve tail (UInt32.ofBitVec (← readReg Register.PC)))

theorem ram_fetched_eq {memory : Physical} {resolve : Resolve} {fetch : Fetch}
    (mapped : Coherent memory resolve fetch) (compressed ziccif : Bool) (tail : BitVec 32 → SailM instruction) :
    ramFetched compressed ziccif memory resolve tail = fetched compressed fetch tail := by
  have same := funext (ram_decode_eq mapped compressed ziccif tail)
  unfold ramFetched
  rw [same]
  rfl

open RV32Block RV32Scalar RV32Words

def RamResult (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  (∃ memory resolve fetch, Coherent memory resolve fetch ∧ Loaded fetch pc bytes) ∧
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧ Matches block bytes ∧
    ∀ memory resolve fetch, Coherent memory resolve fetch → Loaded fetch pc bytes →
      ∀ (regs : Reg → UInt32) pending, aligned compressed (regs 1 &&& 0xfffffffe) → ∃ out,
        let target := regs 1 &&& 0xfffffffe
        (∀ ziccif tail, ClockRuns (ramFetched compressed ziccif memory resolve tail (block.length + 1))
          ⟨⟨pc, regs⟩, pending⟩ (List.replicate (block.length + 1) RETIRE_SUCCESS) ⟨⟨target, out⟩, target⟩) ∧
        out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
        ∀ allowed data, RV32Memory.run fetch allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
          some ⟨⟨target, out⟩, data⟩

theorem FetchedResult.ram {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {result : (Reg → UInt32) → UInt32} (proof : FetchedResult compressed pc bytes result)
    (loaded : Loaded (image pc bytes) pc bytes) : RamResult compressed pc bytes result := by
  obtain ⟨memory, resolve, coherent⟩ := coherent_witness (image pc bytes)
  obtain ⟨block, found, matched, runs⟩ := proof
  refine ⟨⟨memory, resolve, _, coherent, loaded⟩, block, found, matched, ?_⟩
  intro physical translate fetch mapped backing regs pending valid
  obtain ⟨out, clock, value, frame, localRun⟩ := runs fetch backing regs pending valid
  refine ⟨out, ?_, value, frame, localRun⟩
  intro ziccif tail
  rw [ram_fetched_eq mapped]
  exact clock tail

theorem window_reads {memory : Physical} {resolve : Resolve} {fetch : Fetch} {ziccif : Bool}
    {pc : UInt32} {count : Nat} (mapped : AtWords (Window memory resolve fetch ziccif) pc count)
    (compressed : Bool) (tail : BitVec 32 → SailM instruction) :
    AtWords (fun address => ramDecodeAt compressed ziccif memory resolve tail address =
      decodeAt compressed fetch tail address) pc count := by
  induction count generalizing pc with
  | zero => trivial
  | succ count ih => exact ⟨window_decode_eq compressed ziccif tail pc mapped.1, ih mapped.2⟩

def LocalRamResult (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧ Matches block bytes ∧
    (∃ memory resolve fetch, Loaded fetch pc bytes ∧
      ∀ ziccif, AtWords (Window memory resolve fetch ziccif) pc (block.length + 1)) ∧
    ∀ memory resolve fetch ziccif, Loaded fetch pc bytes →
      AtWords (Window memory resolve fetch ziccif) pc (block.length + 1) →
      ∀ (regs : Reg → UInt32) pending, aligned compressed (regs 1 &&& 0xfffffffe) → ∃ out,
        let target := regs 1 &&& 0xfffffffe
        (∀ tail, ClockRuns (ramFetched compressed ziccif memory resolve tail (block.length + 1))
          ⟨⟨pc, regs⟩, pending⟩ (List.replicate (block.length + 1) RETIRE_SUCCESS) ⟨⟨target, out⟩, target⟩) ∧
        out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
        ∀ allowed data, RV32Memory.run fetch allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
          some ⟨⟨target, out⟩, data⟩

theorem linked_local_ram {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes) :
    LocalRamResult compressed pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨block, found, matched, runs⟩ := linked_driven proof ok ending mapped
  obtain ⟨memory, resolve, coherent⟩ := coherent_witness (image pc bytes)
  refine ⟨block, found, matched, ⟨memory, resolve, _, proof.witness,
    fun ziccif => AtWords.all (coherent.window ziccif) _ _⟩, ?_⟩
  intro physical translate fetch ziccif loaded windows regs pending valid
  obtain ⟨out, clock, value, frame, localRun⟩ := runs fetch loaded regs pending valid
  refine ⟨out, ?_, value, frame, localRun⟩
  intro tail
  exact clock tail (ramDecodeAt compressed ziccif physical translate tail) (window_reads windows compressed tail)

end LeanNative.RV32Sail
