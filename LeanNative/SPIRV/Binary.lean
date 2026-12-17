import LeanNative.SPIRV.Syntax

/-!
# `LeanNative.SPIRV.Binary` - Direct SPIR-V word-stream codec and SSA validator

Encodes `SPIRVModule` as a raw Khronos SPIR-V 1.5 word stream (header: `magic`, `version`,
`generator`, `bound`, `schema`; then `(wordCount <<< 16) ||| opcode` instructions) and decodes
the word stream back. `checkSPIRVModule` is the separate SSA ID uniqueness and `bound` validator.
-/

namespace LeanNative.SPIRV

/-! ## 1. Header word codec -/

/-- Encode a header as the five-word SPIR-V preamble. -/
def encodeHeader (h : SPIRVHeader) : List UInt32 :=
  [ h.magic, h.version, h.generator, UInt32.ofNat h.bound, h.schema ]

/-- Decode the five-word preamble; `none` when the word list is shorter than five words. -/
def decodeHeader : List UInt32 → Option (SPIRVHeader × List UInt32)
  | magic :: version :: generator :: bound :: schema :: rest =>
      some ({ magic := magic, version := version, generator := generator
            , bound := bound.toNat, schema := schema }, rest)
  | _ => none

theorem decodeHeader_encodeHeader (h : SPIRVHeader) (hb : h.bound < 2 ^ 32) :
    decodeHeader (encodeHeader h) = some (h, []) := by
  unfold decodeHeader encodeHeader
  have hbn : (UInt32.ofNat h.bound).toNat = h.bound := UInt32.toNat_ofNat_of_lt hb
  simp [hbn]

/-! ## 2. Instruction word codec -/

/-- Pack an instruction header word `(wordCount <<< 16) ||| opcode`. -/
def instrHeaderWord (wordCount : Nat) (opcode : UInt32) : UInt32 :=
  (UInt32.ofNat wordCount <<< 16) ||| opcode

/-- Encode one instruction as its full word list (header word followed by operand words). -/
def encodeInstr (i : SPIRVInstr) : List UInt32 :=
  instrHeaderWord (i.words.length + 1) i.op.word :: i.words

/-- `(UInt32.ofNat a <<< 16).toNat = (a % 2^16) * 2^16`: the shift keeps only the low 16 bits. -/
theorem UInt32_shiftLeft16 (a : Nat) : ((UInt32.ofNat a <<< 16).toNat) = (a % 2 ^ 16) * 2 ^ 16 := by
  rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat]
  show (a % 2 ^ 32) <<< ((16 : UInt32).toNat % 32) % 2 ^ 32 = _
  rw [show ((16 : UInt32).toNat % 32) = 16 from rfl, Nat.shiftLeft_eq]
  have hpow : 2 ^ 32 = 2 ^ 16 * 2 ^ 16 := by decide
  have hm := Nat.mod_add_div (a % 2 ^ 32) (2 ^ 16)
  have hmod : a % 2 ^ 32 % 2 ^ 16 = a % 2 ^ 16 :=
    Nat.mod_mul_right_mod a (2 ^ 16) (2 ^ 16)
  rw [hmod] at hm
  rw [← hm, Nat.add_mul]
  have h2 : 2 ^ 16 * (a % 2 ^ 32 / 2 ^ 16) * 2 ^ 16 = (a % 2 ^ 32 / 2 ^ 16) * 2 ^ 32 := by
    rw [Nat.mul_comm (2 ^ 16), Nat.mul_assoc, hpow]
  rw [h2, Nat.add_mul_mod_self_right, hpow]
  exact Nat.mod_eq_of_lt (by
    have h16 : a % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    calc a % 2 ^ 16 * 2 ^ 16 < 2 ^ 16 * 2 ^ 16 := Nat.mul_lt_mul_of_pos_right h16 (by decide))

theorem uint32_0xffff_toNat : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide

/-- For 16-bit inputs the header word is `(UInt32.ofNat wc <<< 16) + op` with no carries. -/
theorem instrHeaderWord_eq_add (wc : Nat) (op : UInt32) (hop : op.toNat < 2 ^ 16) :
    instrHeaderWord wc op = (UInt32.ofNat wc <<< 16) + op := by
  apply UInt32.toNat_inj.mp
  unfold instrHeaderWord
  rw [UInt32.toNat_or, UInt32.toNat_add, UInt32_shiftLeft16]
  show (wc % 2 ^ 16) * 2 ^ 16 ||| op.toNat = ((wc % 2 ^ 16) * 2 ^ 16 + op.toNat) % 2 ^ 32
  have hA : (wc % 2 ^ 16) * 2 ^ 16 ||| op.toNat = (wc % 2 ^ 16) * 2 ^ 16 + op.toNat := by
    rw [← Nat.shiftLeft_eq]
    exact (Nat.shiftLeft_add_eq_or_of_lt (i := 16) (b := op.toNat) hop (wc % 2 ^ 16)).symm
  rw [hA]
  have hlt : (wc % 2 ^ 16) * 2 ^ 16 + op.toNat < 2 ^ 32 := by
    have h1 : wc % 2 ^ 16 ≤ 2 ^ 16 - 1 := by omega
    have h2 : (wc % 2 ^ 16) * 2 ^ 16 ≤ (2 ^ 16 - 1) * 2 ^ 16 := Nat.mul_le_mul_right _ h1
    have h3 : (2 ^ 16 - 1) * 2 ^ 16 + (2 ^ 16 - 1) = 2 ^ 32 - 1 := by decide
    omega
  exact (Nat.mod_eq_of_lt hlt).symm

/-- High 16 bits of an instruction header word recover the word count, for word counts `< 2^16`. -/
theorem instrHeaderWord_high (wc : Nat) (op : UInt32) (hwc : wc < 2 ^ 16) (hop : op.toNat < 2 ^ 16) :
    (instrHeaderWord wc op >>> 16).toNat = wc := by
  have hlt : (wc % 2 ^ 16) * 2 ^ 16 + op.toNat < 2 ^ 32 := by
    have h1 : wc % 2 ^ 16 ≤ 2 ^ 16 - 1 := by omega
    have h2 : (wc % 2 ^ 16) * 2 ^ 16 ≤ (2 ^ 16 - 1) * 2 ^ 16 := Nat.mul_le_mul_right _ h1
    have h3 : (2 ^ 16 - 1) * 2 ^ 16 + (2 ^ 16 - 1) = 2 ^ 32 - 1 := by decide
    omega
  have hdiv : (wc % 2 ^ 16) * 2 ^ 16 + op.toNat = wc * 2 ^ 16 + op.toNat := by
    rw [Nat.mod_eq_of_lt hwc]
  rw [instrHeaderWord_eq_add wc op hop, UInt32.toNat_shiftRight, UInt32.toNat_add,
      UInt32_shiftLeft16]
  show (((wc % 2 ^ 16) * 2 ^ 16 + op.toNat) % 2 ^ 32) >>> (16 % 32) = wc
  rw [Nat.mod_eq_of_lt hlt, show (16 % 32 : Nat) = 16 from rfl, hdiv]
  rw [Nat.shiftRight_eq_div_pow, Nat.add_div (by decide : 0 < 2 ^ 16)]
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 16), Nat.mul_mod_left, Nat.div_eq_of_lt hop,
      Nat.mod_eq_of_lt hop]
  have h2 : ¬ (2 ^ 16 ≤ 0 + op.toNat) := by omega
  rw [ite_eq_right (by simpa using h2)]
  rw [Nat.add_zero]

/-- Low 16 bits of an instruction header word recover the opcode when the opcode fits. -/
theorem instrHeaderWord_low (wc : Nat) (op : UInt32) (_hwc : wc < 2 ^ 16) (hop : op.toNat < 2 ^ 16) :
    instrHeaderWord wc op &&& 0xFFFF = op := by
  have hlt : (wc % 2 ^ 16) * 2 ^ 16 + op.toNat < 2 ^ 32 := by
    have h1 : wc % 2 ^ 16 ≤ 2 ^ 16 - 1 := by omega
    have h2 : (wc % 2 ^ 16) * 2 ^ 16 ≤ (2 ^ 16 - 1) * 2 ^ 16 := Nat.mul_le_mul_right _ h1
    have h3 : (2 ^ 16 - 1) * 2 ^ 16 + (2 ^ 16 - 1) = 2 ^ 32 - 1 := by decide
    omega
  apply UInt32.toNat_inj.mp
  rw [instrHeaderWord_eq_add wc op hop, UInt32.toNat_and, UInt32.toNat_add, UInt32_shiftLeft16,
      UInt32.toNat_ofNat]
  show (((wc % 2 ^ 16) * 2 ^ 16 + op.toNat) % 2 ^ 32 &&& (0xFFFF : UInt32).toNat) = op.toNat
  rw [uint32_0xffff_toNat, Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hop

/-- Decode one instruction from a non-empty word stream. Defined as an explicit pattern match so
    the reduction rules are available to proofs. -/
def decodeInstrNonEmpty (w : UInt32) (rest : List UInt32) : Option (SPIRVInstr × List UInt32) :=
  match SPIRVOpcode.ofWord? (w &&& 0xFFFF) with
  | none => none
  | some op =>
    if ((w >>> 16).toNat == 0) = true then none
    else if ((w >>> 16).toNat == 1) = true then some ({ op := op, words := [] }, rest)
    else if decide (rest.length < (w >>> 16).toNat - 1) = true then none
    else if ((rest.take ((w >>> 16).toNat - 1)).length == (w >>> 16).toNat - 1) = true then
      some ({ op := op, words := rest.take ((w >>> 16).toNat - 1) },
            rest.drop ((w >>> 16).toNat - 1))
    else none

/-- Decode one instruction from a word stream (`none` on an empty stream or malformed word). -/
def decodeInstr : List UInt32 → Option (SPIRVInstr × List UInt32)
  | [] => none
  | w :: rest => decodeInstrNonEmpty w rest

@[simp] theorem decodeInstr_nil : decodeInstr [] = none := rfl

@[simp] theorem decodeInstr_cons (w : UInt32) (rest : List UInt32) :
    decodeInstr (w :: rest) = decodeInstrNonEmpty w rest := rfl

/-- `encodeInstr` followed by `decodeInstr` returns the instruction (for word counts and
    opcodes that fit the 16-bit header fields and when the opcode lookup finds it). -/
theorem decodeInstr_encodeInstr (i : SPIRVInstr)
    (hlen : i.words.length + 1 < 2 ^ 16) (hop : i.op.word.toNat < 2 ^ 16)
    (hfind : SPIRVOpcode.ofWord? i.op.word = some i.op) :
    decodeInstr (encodeInstr i) = some (i, []) := by
  obtain ⟨op, words⟩ := i
  unfold encodeInstr
  rw [decodeInstr_cons]
  unfold decodeInstrNonEmpty
  have hhi := instrHeaderWord_high (words.length + 1) op.word hlen hop
  have hlo := instrHeaderWord_low (words.length + 1) op.word hlen hop
  dsimp only
  rw [hhi, hlo, hfind]
  dsimp only
  by_cases hempty : words = []
  · subst hempty
    simp
  · have hne0 : (words.length + 1 == 0) = false := by simp
    have hne1 : (words.length + 1 == 1) = false := by
      have hne : words.length + 1 ≠ 1 := by
        have hlen0 : words.length ≠ 0 := by
          intro h
          exact hempty (List.eq_nil_of_length_eq_zero h)
        omega
      exact beq_false_of_ne hne
    have hsub : words.length + 1 - 1 = words.length := by omega
    have hdec : decide (words.length < words.length + 1 - 1) = false := by
      rw [hsub]; simp
    have htk : ((words.take (words.length + 1 - 1)).length == words.length + 1 - 1) = true := by
      rw [hsub]; simp
    simp only [hne0, hne1, hdec, htk, Bool.false_eq_true, ite_false, ite_true]
    have htake' : words.take (words.length + 1 - 1) = words := by
      rw [hsub]
      exact List.take_of_length_le (Nat.le_refl _)
    have hdrop' : words.drop (words.length + 1 - 1) = [] := by
      rw [hsub]
      exact List.drop_eq_nil_of_le (Nat.le_refl _)
    rw [htake', hdrop']

/-- Encode a list of instructions as concatenated word lists. -/
def encodeInstrs (is : List SPIRVInstr) : List UInt32 :=
  is.flatMap encodeInstr

/-- Decode a word stream into instructions until exhausted; `none` if any instruction is malformed
    or trailing words remain after decoding. Every successful step consumes the non-empty header
    word of the decoded instruction (`rest` is strictly shorter than `ws`). -/
def decodeInstrs (fuel : Nat) (ws : List UInt32) : Option (List SPIRVInstr) :=
  match fuel, ws with
  | 0, _ => if ws = [] then some [] else none
  | _ + 1, [] => some []
  | fuel + 1, ws =>
    match decodeInstr ws with
    | none => none
    | some (i, rest) =>
      match decodeInstrs fuel rest with
      | none => none
      | some is => some (i :: is)

/-- Decode an instruction list from a word stream with the fuel equal to the stream length. -/
def decodeInstrsAll (ws : List UInt32) : Option (List SPIRVInstr) :=
  decodeInstrs ws.length ws

/-- Encode a module as a raw SPIR-V word stream: header, then instructions. `entryName` and
    entry-point metadata are not emitted into the word stream (they are decoder-visible only via
    the instruction list). -/
def encodeSPV (m : SPIRVModule) : Array UInt32 :=
  (encodeHeader m.header ++ encodeInstrs m.instrs).toArray

/-- Decode a raw SPIR-V word stream back into a module when the header and every instruction are
    well-formed. -/
def decodeSPV (ws : Array UInt32) : Option SPIRVModule :=
  match decodeHeader ws.toList with
  | none => none
  | some (h, rest) =>
    match decodeInstrsAll rest with
    | none => none
    | some is => some { header := h, entryName := "", instrs := is }

/-! ## 3. Decoder rejection lemmas -/

/-- `decodeInstr` rejects a `wordCount = 0` instruction header word. -/
theorem decodeInstr_zeroWordCount_rejected (w : UInt32) (rest : List UInt32)
    (hw : (w >>> 16).toNat = 0) :
    decodeInstr (w :: rest) = none := by
  rw [decodeInstr_cons]
  unfold decodeInstrNonEmpty
  cases SPIRVOpcode.ofWord? (w &&& 0xFFFF) with
  | none => rfl
  | some op =>
    dsimp only
    rw [hw]
    rfl

/-! ## 4. SSA ID uniqueness and `bound` validator -/

/-- Result-producing id positions for each modelled instruction, if any: the second operand word
    (`ty, id, ...`) for value-producing instructions; the first word for type declarations and
    `OpLabel`; `none` for instructions with no result id. -/
def SPIRVOpcode.resultIdPos? : SPIRVOpcode → Option Nat
  | .opTypeVoid => some 0
  | .opTypeBool => some 0
  | .opTypeInt => some 0
  | .opTypeVector => some 0
  | .opTypeRuntimeArray => some 0
  | .opTypeStruct => some 0
  | .opTypePointer => some 0
  | .opTypeFunction => some 0
  | .opConstant => some 1
  | .opConstantComposite => some 1
  | .opConstantNull => some 1
  | .opVariable => some 1
  | .opFunction => some 1
  | .opFunctionParameter => some 1
  | .opLabel => some 0
  | .opAccessChain => some 1
  | .opCompositeExtract => some 1
  | .opCompositeConstruct => some 1
  | .opLoad => some 1
  | .opIAdd => some 1
  | .opISub => some 1
  | .opIMul => some 1
  | .opBitwiseAnd => some 1
  | .opBitwiseOr => some 1
  | .opBitwiseXor => some 1
  | .opULessThan => some 1
  | _ => none

/-- The SSA result id of an instruction, when it produces one. -/
def SPIRVInstr.resultId? (i : SPIRVInstr) : Option SPIRVId :=
  match i.op.resultIdPos? with
  | some k => i.words[k]?
  | none => none

/-- Result ids produced by a list of instructions. -/
def instrResultIds (is : List SPIRVInstr) : List SPIRVId :=
  is.filterMap SPIRVInstr.resultId?

/-- True when every produced result id is non-zero and strictly below the header bound. -/
def resultIdsInBound (bound : Nat) (is : List SPIRVInstr) : Bool :=
  (instrResultIds is).all (fun id => id != 0 && id.toNat < bound)

/-- True when all produced result ids are pairwise distinct. -/
def resultIdsUnique (is : List SPIRVInstr) : Bool :=
  let ids := instrResultIds is
  ids.eraseDups.length == ids.length

/-- True when the header is a well-formed SPIR-V 1.5 preamble. -/
def checkSPIRVHeader (h : SPIRVHeader) : Bool :=
  h.magic == spvMagic && h.version == spvVersion && h.schema == 0 && h.bound != 0

/-- Allow header-only instructions such as OpReturn. Check that all
    result ids are non-zero and below `bound`, and result ids are pairwise distinct. -/
def checkSPIRVModule (m : SPIRVModule) : Bool :=
  checkSPIRVHeader m.header &&
  m.instrs.all (fun i => (encodeInstr i).length ≥ 1 && (encodeInstr i).length < 2 ^ 16) &&
  resultIdsInBound m.header.bound m.instrs &&
  resultIdsUnique m.instrs

/-! ## 5. Negative mutants (refuted by `checkSPIRVModule` / `decodeSPV`) -/

/-- Mutant 1: header magic replaced by a non-SPIR-V magic number. -/
def badMagicModule (m : SPIRVModule) : SPIRVModule :=
  { m with header := { m.header with magic := 0xDEADBEEF } }

theorem badMagic_refuted (m : SPIRVModule) :
    checkSPIRVModule (badMagicModule m) = false := by
  unfold checkSPIRVModule checkSPIRVHeader badMagicModule
  have h1 : ((0xDEADBEEF : UInt32) == spvMagic) = false := by decide
  simp [h1]

/-- Mutant 2: valid OpReturn opcode with just the word count corrupted. -/
def zeroWordCountWords : List UInt32 := [0x000000FD]

theorem zeroWordCount_refuted :
    decodeInstr zeroWordCountWords = none := by
  decide

/-- The validator rejects a module whose instruction list starts with the zero-word-count word
    once it reaches the decoder. -/
theorem zeroWordCountModule_decode_none :
    decodeSPV (encodeSPV ⟨{}, "", []⟩ ++ zeroWordCountWords.toArray) = none := by
  unfold decodeSPV encodeSPV zeroWordCountWords encodeHeader encodeInstrs
  decide

/-- Mutant 3: two `OpLabel`s reusing the same SSA result id (`7`). -/
def duplicateResultIdInstrs : List SPIRVInstr :=
  [instrLabel 7, instrLabel 7]

theorem duplicateResultId_refuted :
    resultIdsUnique duplicateResultIdInstrs = false := by
  decide

/-- The validator rejects every module whose instruction list produces duplicate ids. -/
theorem duplicateResultId_rejected (m : SPIRVModule) (is : List SPIRVInstr)
    (hdup : resultIdsUnique is = false) :
    checkSPIRVModule { m with instrs := is } = false := by
  simp [checkSPIRVModule, hdup]

/-! ## 6. Codec roundtrip theorems -/

/-- A concrete compute module: `OpCapability Shader`, `OpMemoryModel Logical GLSL450`,
    `OpTypeInt 32 0`, `OpConstant %int 42`, `OpReturn`, `OpFunctionEnd`. -/
def exampleModule : SPIRVModule :=
  { header := { bound := 16 }
  , entryName := "main"
  , instrs :=
      computePrologue ++
      [ instrTypeInt 4 32 false
      , instrConstant 4 5 42
      , instrTypeVoid 6
      , instrFunction 6 7 .none 8
      , instrLabel 9
      , instrReturn
      , instrFunctionEnd ] }

/-- Decoding the encoded example yields the example's header and instructions (with the empty
    decoded entry name, since the word stream carries no entry-point name). -/
theorem decodeSPV_encodeSPV_example :
    decodeSPV (encodeSPV exampleModule) =
      some { exampleModule with entryName := "" } := by
  unfold decodeSPV encodeSPV exampleModule computePrologue encodeHeader encodeInstrs
    encodeInstr instrHeaderWord instrCapability instrMemoryModel instrTypeInt instrConstant
    instrTypeVoid instrFunction instrLabel instrReturn instrFunctionEnd
  decide

end LeanNative.SPIRV
