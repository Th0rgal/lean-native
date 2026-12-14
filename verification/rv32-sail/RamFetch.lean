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
  serve memory (read_ram .Read_plain (.InstructionFetch ()) (.Physaddr address) width false)

theorem read_response (memory : Physical) (address : BitVec 34) {width : Nat}
    (valid : width = 2 ∨ width = 4) :
    readFetch memory address width = match answer memory (request address width) with
      | .ok (value, _) => pure (value, ())
      | .error () => throw Sail.Error.Exit := by
  unfold readFetch
  rw [rawRead]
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

noncomputable def ramDecodeAt (compressed ziccif : Bool) (memory : Physical) (resolve : Resolve)
    (tail : BitVec 32 → SailM instruction) (pc : UInt32) : SailM instruction := do
  if pc.toNat % (if compressed then 2 else 4) = 0 then
    if pc.toNat % 4 = 0 ∧ ziccif = true then
      let some word := readBits memory (resolve pc) 4 | throw Sail.Error.Exit
      if ← rvcProfile (profile compressed) (Sail.BitVec.extractLsb word 15 0) then
        throw Sail.Error.Exit
      else decodePrefix decodeProfile (tail word) word
    else
      let some low := readBits memory (resolve pc) 2 | throw Sail.Error.Exit
      if ← rvcProfile (profile compressed) low then throw Sail.Error.Exit
      else
        let some high := readBits memory (resolve (pc + 2)) 2 | throw Sail.Error.Exit
        let word := high ++ low
        decodePrefix decodeProfile (tail word) word
  else throw Sail.Error.Exit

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

theorem ram_decode_eq {memory : Physical} {resolve : Resolve} {fetch : Fetch}
    (mapped : Coherent memory resolve fetch) (compressed ziccif : Bool)
    (tail : BitVec 32 → SailM instruction) (pc : UInt32) :
    ramDecodeAt compressed ziccif memory resolve tail pc = decodeAt compressed fetch tail pc := by
  by_cases entry : pc.toNat % (if compressed then 2 else 4) = 0
  case neg =>
    simp only [ramDecodeAt, decodeAt, entry, ite_false]
    split <;> rfl
  have even : pc.toNat % 2 = 0 := by cases compressed <;> simp at entry <;> omega
  have next : (pc + 2).toNat % 2 = 0 := by simp [UInt32.toNat_add]; omega
  obtain ⟨first, second, wide⟩ := mapped pc even
  obtain ⟨upper, last, _⟩ := mapped (pc + 2) next
  rw [UInt32.add_assoc, show (2 : UInt32) + 1 = 3 by rfl] at last
  by_cases full : pc.toNat % 4 = 0 ∧ ziccif = true
  · obtain ⟨third, fourth⟩ := wide full.1
    simp only [ramDecodeAt, entry, full, ite_true, read_word, first, second, third, fourth, decodeAt]
    cases fetch pc <;> cases fetch (pc + 1) <;> cases fetch (pc + 2) <;> cases fetch (pc + 3) <;>
      simp only [lower] <;> rfl
  · simp only [ramDecodeAt, entry, full, ite_true, ite_false, read_half, upper, last, first, second, decodeAt]
    cases fetch pc <;> cases fetch (pc + 1) <;> cases fetch (pc + 2) <;> cases fetch (pc + 3) <;>
      simp only [join_halves, ite_self] <;> rfl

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
  simp only [ramDecodeAt, read_half]
  exact ⟨rfl, rfl⟩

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

end LeanNative.RV32Sail
