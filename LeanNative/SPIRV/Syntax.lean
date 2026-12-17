/-!
# `LeanNative.SPIRV.Syntax` - Direct binary SPIR-V 1.5 compute ISA

Typed SPIR-V 1.5 (`magic = 0x07230203`, `version = 0x00010500`) compute AST plus the
Khronos `spirv.core.grammar.json` opcode and enum tables (`SPIRV-Headers`
`ce4f29cd5a7b810166292fcf2bb0f7fb9918c60e`, MIT) that the binary codec in
`LeanNative.SPIRV.Binary` encodes into a word stream.

Every opcode and enum value here is cross-checked against the pinned grammar by
`scripts/check_spirv_grammar_sync.py`.
-/

namespace LeanNative.SPIRV

/-! ## 1. Header and enum constants (Khronos `spirv.core.grammar.json`) -/

def spvMagic : UInt32 := 0x07230203

def spvVersion : UInt32 := 0x00010500

/-- Default generator magic word (`0` = "Khronos-Assembler, no tool id"). -/
def spvGenerator : UInt32 := 0

/-- SPIR-V module header: five 32-bit words. `schema` is `0` for the binary word stream. -/
structure SPIRVHeader where
  magic : UInt32 := spvMagic
  version : UInt32 := spvVersion
  generator : UInt32 := spvGenerator
  bound : Nat := 0
  schema : UInt32 := 0
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Addressing models (`AddressingModel` operand kind). -/
inductive AddressingModel where
  | logical
  | physical32
  | physical64
  deriving Repr, DecidableEq, Inhabited, BEq

def AddressingModel.code : AddressingModel → UInt32
  | .logical => 0
  | .physical32 => 1
  | .physical64 => 2

/-- Memory models (`MemoryModel` operand kind). -/
inductive MemoryModel where
  | simple
  | glsl450
  | openCl
  | vulkan
  deriving Repr, DecidableEq, Inhabited, BEq

def MemoryModel.code : MemoryModel → UInt32
  | .simple => 0
  | .glsl450 => 1
  | .openCl => 2
  | .vulkan => 3

/-- Execution models (`ExecutionModel` operand kind). -/
inductive ExecutionModel where
  | glCompute
  | kernel
  deriving Repr, DecidableEq, Inhabited, BEq

def ExecutionModel.code : ExecutionModel → UInt32
  | .glCompute => 5
  | .kernel => 6

/-- Execution modes (`ExecutionMode` operand kind). -/
inductive ExecutionMode where
  | localSize (x y z : Nat)
  deriving Repr, DecidableEq, Inhabited, BEq

def ExecutionMode.code : ExecutionMode → UInt32
  | .localSize _ _ _ => 17

/-- Entry-point built-ins (`BuiltIn` operand kind). -/
inductive BuiltIn where
  | numWorkgroups
  | workgroupId
  | localInvocationId
  | globalInvocationId
  deriving Repr, DecidableEq, Inhabited, BEq

def BuiltIn.code : BuiltIn → UInt32
  | .numWorkgroups => 24
  | .workgroupId => 26
  | .localInvocationId => 27
  | .globalInvocationId => 28

/-- Storage classes (`StorageClass` operand kind). -/
inductive StorageClass where
  | uniform
  | workgroup
  | private_
  | function
  | storageBuffer
  | input
  deriving Repr, DecidableEq, Inhabited, BEq

def StorageClass.code : StorageClass → UInt32
  | .uniform => 2
  | .workgroup => 4
  | .private_ => 6
  | .function => 7
  | .storageBuffer => 12
  | .input => 1

/-- Capabilities (`Capability` operand kind). -/
inductive Capability where
  | shader
  | kernel
  | int8
  | int16
  | int64
  deriving Repr, DecidableEq, Inhabited, BEq

def Capability.code : Capability → UInt32
  | .shader => 1
  | .kernel => 6
  | .int8 => 39
  | .int16 => 22
  | .int64 => 11

/-- Decorations (`Decoration` operand kind). -/
inductive Decoration where
  | block
  | builtIn : BuiltIn → Decoration
  deriving Repr, DecidableEq, Inhabited, BEq

def Decoration.code : Decoration → UInt32
  | .block => 2
  | .builtIn _ => 11

/-- Function control bits (`FunctionControlMask`). -/
inductive FunctionControl where
  | none
  | inline
  | dontInline
  deriving Repr, DecidableEq, Inhabited, BEq

def FunctionControl.code : FunctionControl → UInt32
  | .none => 0
  | .inline => 1
  | .dontInline => 2

/-- Memory semantics flags (`MemorySemantics`). -/
inductive MemorySemantics where
  | relaxed
  | acquire
  | release
  | acquireRelease
  deriving Repr, DecidableEq, Inhabited, BEq

def MemorySemantics.code : MemorySemantics → UInt32
  | .relaxed => 0
  | .acquire => 2
  | .release => 4
  | .acquireRelease => 8

/-- Memory access bits (`MemoryAccess`). -/
inductive MemoryAccess where
  | none
  | aligned
  | volatile
  deriving Repr, DecidableEq, Inhabited, BEq

def MemoryAccess.code : MemoryAccess → UInt32
  | .none => 0
  | .aligned => 2
  | .volatile => 1

/-! ## 2. Opcodes (Khronos `spirv.core.grammar.json` instruction table) -/

inductive SPIRVOpcode where
  | opCapability
  | opExtension
  | opExtInstImport
  | opMemoryModel
  | opEntryPoint
  | opExecutionMode
  | opDecorate
  | opTypeVoid
  | opTypeBool
  | opTypeInt
  | opTypeVector
  | opTypeRuntimeArray
  | opTypeStruct
  | opTypePointer
  | opTypeFunction
  | opConstant
  | opConstantComposite
  | opConstantNull
  | opVariable
  | opFunction
  | opFunctionParameter
  | opLabel
  | opAccessChain
  | opCompositeExtract
  | opCompositeConstruct
  | opLoad
  | opStore
  | opIAdd
  | opISub
  | opIMul
  | opBitwiseAnd
  | opBitwiseOr
  | opBitwiseXor
  | opULessThan
  | opControlBarrier
  | opBranch
  | opBranchConditional
  | opSelectionMerge
  | opReturn
  | opFunctionEnd
  deriving Repr, DecidableEq, Inhabited, BEq

/-! ## 2. Opcodes (Khronos `spirv.core.grammar.json` instruction table) -/

/-- Complete opcode list, in declaration order. -/
def SPIRVOpcode.all : List SPIRVOpcode :=
  [ .opCapability, .opExtension, .opExtInstImport, .opMemoryModel, .opEntryPoint
  , .opExecutionMode, .opDecorate, .opTypeVoid, .opTypeBool, .opTypeInt, .opTypeVector
  , .opTypeRuntimeArray, .opTypeStruct, .opTypePointer, .opTypeFunction, .opConstant
  , .opConstantComposite, .opConstantNull, .opVariable, .opFunction, .opFunctionParameter
  , .opLabel, .opAccessChain, .opCompositeExtract, .opCompositeConstruct, .opLoad, .opStore
  , .opIAdd, .opISub, .opIMul, .opBitwiseAnd, .opBitwiseOr, .opBitwiseXor, .opULessThan
  , .opControlBarrier, .opBranch, .opBranchConditional, .opSelectionMerge, .opReturn
  , .opFunctionEnd ]

/-- The canonical opcode word for each instruction constructor. -/
def SPIRVOpcode.word : SPIRVOpcode → UInt32
  | .opCapability => 17
  | .opExtension => 10
  | .opExtInstImport => 11
  | .opMemoryModel => 14
  | .opEntryPoint => 15
  | .opExecutionMode => 16
  | .opDecorate => 71
  | .opTypeVoid => 19
  | .opTypeBool => 20
  | .opTypeInt => 21
  | .opTypeVector => 23
  | .opTypeRuntimeArray => 29
  | .opTypeStruct => 30
  | .opTypePointer => 32
  | .opTypeFunction => 33
  | .opConstant => 43
  | .opConstantComposite => 44
  | .opConstantNull => 46
  | .opVariable => 59
  | .opFunction => 54
  | .opFunctionParameter => 55
  | .opLabel => 248
  | .opAccessChain => 65
  | .opCompositeExtract => 81
  | .opCompositeConstruct => 80
  | .opLoad => 61
  | .opStore => 62
  | .opIAdd => 128
  | .opISub => 130
  | .opIMul => 132
  | .opBitwiseAnd => 199
  | .opBitwiseOr => 197
  | .opBitwiseXor => 198
  | .opULessThan => 176
  | .opControlBarrier => 224
  | .opBranch => 249
  | .opBranchConditional => 250
  | .opSelectionMerge => 247
  | .opReturn => 253
  | .opFunctionEnd => 56

/-- Decode an opcode word back to its constructor, if it is one of the instructions
    this ISA models. -/
def SPIRVOpcode.ofWord? (w : UInt32) : Option SPIRVOpcode :=
  SPIRVOpcode.all.find? (fun o => o.word == w)

theorem opFunctionEnd_code_eq : SPIRVOpcode.word .opFunctionEnd = 56 := rfl

theorem opTypeVoid_code_eq : SPIRVOpcode.word .opTypeVoid = 19 := rfl

theorem opTypeInt_code_eq : SPIRVOpcode.word .opTypeInt = 21 := rfl

theorem opTypeVector_code_eq : SPIRVOpcode.word .opTypeVector = 23 := rfl

theorem opTypeRuntimeArray_code_eq : SPIRVOpcode.word .opTypeRuntimeArray = 29 := rfl

theorem opTypePointer_code_eq : SPIRVOpcode.word .opTypePointer = 32 := rfl

theorem opTypeFunction_code_eq : SPIRVOpcode.word .opTypeFunction = 33 := rfl

theorem opConstant_code_eq : SPIRVOpcode.word .opConstant = 43 := rfl

theorem opVariable_code_eq : SPIRVOpcode.word .opVariable = 59 := rfl

theorem opFunction_code_eq : SPIRVOpcode.word .opFunction = 54 := rfl

theorem opLabel_code_eq : SPIRVOpcode.word .opLabel = 248 := rfl

theorem opIAdd_code_eq : SPIRVOpcode.word .opIAdd = 128 := rfl

theorem opISub_code_eq : SPIRVOpcode.word .opISub = 130 := rfl

theorem opIMul_code_eq : SPIRVOpcode.word .opIMul = 132 := rfl

theorem opBitwiseAnd_code_eq : SPIRVOpcode.word .opBitwiseAnd = 199 := rfl

theorem opBitwiseOr_code_eq : SPIRVOpcode.word .opBitwiseOr = 197 := rfl

theorem opBitwiseXor_code_eq : SPIRVOpcode.word .opBitwiseXor = 198 := rfl

theorem opULessThan_code_eq : SPIRVOpcode.word .opULessThan = 176 := rfl

theorem opControlBarrier_code_eq : SPIRVOpcode.word .opControlBarrier = 224 := rfl

theorem opBranch_code_eq : SPIRVOpcode.word .opBranch = 249 := rfl

theorem opBranchConditional_code_eq : SPIRVOpcode.word .opBranchConditional = 250 := rfl

theorem opSelectionMerge_code_eq : SPIRVOpcode.word .opSelectionMerge = 247 := rfl

theorem opReturn_code_eq : SPIRVOpcode.word .opReturn = 253 := rfl

theorem opMemoryModel_code_eq : SPIRVOpcode.word .opMemoryModel = 14 := rfl

theorem opEntryPoint_code_eq : SPIRVOpcode.word .opEntryPoint = 15 := rfl

theorem opExecutionMode_code_eq : SPIRVOpcode.word .opExecutionMode = 16 := rfl

theorem opDecorate_code_eq : SPIRVOpcode.word .opDecorate = 71 := rfl

theorem opExtension_code_eq : SPIRVOpcode.word .opExtension = 10 := rfl

theorem opExtInstImport_code_eq : SPIRVOpcode.word .opExtInstImport = 11 := rfl

/-! ## 3. Header and module AST -/

/-- SPIR-V identifier (`IdRef`, `IdResult`), a 32-bit word with `0` reserved for "no id". -/
abbrev SPIRVId := UInt32

/-- A single SPIR-V instruction: an opcode plus its 32-bit operand word list (opcode word
    excluded; the codec prepends `(wordCount <<< 16) ||| opcode`). -/
structure SPIRVInstr where
  op : SPIRVOpcode
  words : List UInt32 := []
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Pack a string into 32-bit little-endian words, NUL-terminated and NUL-padded to a word. -/
def stringWords (s : String) : List UInt32 :=
  let bytes := s.toList.map (fun c => c.toNat % 256)
  let rec go (bs : List Nat) (acc : List UInt32) (shift : Nat) (cur : UInt32) : List UInt32 :=
    match bs with
    | [] =>
      if shift == 0 then acc.reverse
      else ((cur ||| (UInt32.ofNat 0 <<< (UInt32.ofNat (shift * 8)))) :: acc).reverse
    | b :: rest =>
      if shift == 3 then
        go rest ((cur ||| (UInt32.ofNat b <<< (24 : UInt32))) :: acc) 0 0
      else
        go rest acc (shift + 1) (cur ||| (UInt32.ofNat b <<< (UInt32.ofNat (shift * 8))))
  -- bytes always has the trailing NUL, so the first word is always emitted
  go (bytes ++ [0]) [] 0 0

/-- A SPIR-V module: header, entry-point metadata, and the ordered instruction stream. -/
structure SPIRVModule where
  header : SPIRVHeader := {}
  entryName : String := ""
  instrs : List SPIRVInstr := []
  deriving Repr, DecidableEq, Inhabited, BEq

/-! ## 4. Instruction constructors -/

def SPIRVInstr.mkInstr (op : SPIRVOpcode) (words : List UInt32) : SPIRVInstr :=
  { op := op, words := words }

/-- `OpCapability` with a capability word. -/
def instrCapability (c : Capability) : SPIRVInstr :=
  { op := .opCapability, words := [c.code] }

/-- `OpMemoryModel` with addressing and memory model words. -/
def instrMemoryModel (am : AddressingModel) (mm : MemoryModel) : SPIRVInstr :=
  { op := .opMemoryModel, words := [am.code, mm.code] }

/-- `OpEntryPoint`: execution model, function id, NUL-terminated name words, interface ids. -/
def instrEntryPoint (em : ExecutionModel) (fnId : SPIRVId) (name : String)
    (interfaceIds : List SPIRVId) : SPIRVInstr :=
  { op := .opEntryPoint
  , words := em.code :: fnId :: (stringWords name ++ interfaceIds) }

/-- `OpExecutionMode` with an execution mode word and its operands. -/
def instrExecutionMode (fnId : SPIRVId) (mode : ExecutionMode) : SPIRVInstr :=
  match mode with
  | .localSize x y z =>
    { op := .opExecutionMode, words := [fnId, mode.code, UInt32.ofNat x, UInt32.ofNat y, UInt32.ofNat z] }

/-- `OpDecorate` naming a target id and a decoration (plus operands). -/
def instrDecorate (target : SPIRVId) (d : Decoration) : SPIRVInstr :=
  match d with
  | .block => { op := .opDecorate, words := [target, d.code] }
  | .builtIn b => { op := .opDecorate, words := [target, d.code, b.code] }

/-- `OpTypeVoid` producing a type id. -/
def instrTypeVoid (id : SPIRVId) : SPIRVInstr :=
  { op := .opTypeVoid, words := [id] }

/-- `OpTypeBool` producing a type id. -/
def instrTypeBool (id : SPIRVId) : SPIRVInstr :=
  { op := .opTypeBool, words := [id] }

/-- `OpTypeInt` with width and signedness. -/
def instrTypeInt (id : SPIRVId) (width : Nat) (signed : Bool) : SPIRVInstr :=
  { op := .opTypeInt
  , words := [id, UInt32.ofNat width, if signed then 1 else 0] }

/-- `OpTypeVector` with component type and count. -/
def instrTypeVector (id : SPIRVId) (elemTy : SPIRVId) (count : Nat) : SPIRVInstr :=
  { op := .opTypeVector, words := [id, elemTy, UInt32.ofNat count] }

/-- `OpTypeRuntimeArray` with element type. -/
def instrTypeRuntimeArray (id : SPIRVId) (elemTy : SPIRVId) : SPIRVInstr :=
  { op := .opTypeRuntimeArray, words := [id, elemTy] }

/-- `OpTypeStruct` with member type ids. -/
def instrTypeStruct (id : SPIRVId) (members : List SPIRVId) : SPIRVInstr :=
  { op := .opTypeStruct, words := id :: members }

/-- `OpTypePointer` with storage class and pointee type. -/
def instrTypePointer (id : SPIRVId) (sc : StorageClass) (pointee : SPIRVId) : SPIRVInstr :=
  { op := .opTypePointer, words := [id, sc.code, pointee] }

/-- `OpTypeFunction` with return type and parameter type ids. -/
def instrTypeFunction (id : SPIRVId) (retTy : SPIRVId) (params : List SPIRVId) : SPIRVInstr :=
  { op := .opTypeFunction, words := id :: retTy :: params }

/-- `OpConstant` of a 32-bit type with a 32-bit literal value. -/
def instrConstant (ty : SPIRVId) (id : SPIRVId) (value : UInt32) : SPIRVInstr :=
  { op := .opConstant, words := [ty, id, value] }

/-- `OpConstantComposite` of a composite type from constituent ids. -/
def instrConstantComposite (ty : SPIRVId) (id : SPIRVId) (constituents : List SPIRVId) : SPIRVInstr :=
  { op := .opConstantComposite, words := ty :: id :: constituents }

/-- `OpConstantNull` of a type. -/
def instrConstantNull (ty : SPIRVId) (id : SPIRVId) : SPIRVInstr :=
  { op := .opConstantNull, words := [ty, id] }

/-- `OpVariable` in a storage class, optionally with an initializer id. -/
def instrVariable (ty : SPIRVId) (id : SPIRVId) (sc : StorageClass)
    (init : Option SPIRVId := none) : SPIRVInstr :=
  { op := .opVariable
  , words := [ty, id, sc.code] ++ (match init with | some i => [i] | none => []) }

/-- `OpFunction` with result type, id, control mask, and function type id. -/
def instrFunction (retTy : SPIRVId) (id : SPIRVId) (fc : FunctionControl) (fnTy : SPIRVId) : SPIRVInstr :=
  { op := .opFunction, words := [retTy, id, fc.code, fnTy] }

/-- `OpFunctionParameter` with type and id. -/
def instrFunctionParameter (ty : SPIRVId) (id : SPIRVId) : SPIRVInstr :=
  { op := .opFunctionParameter, words := [ty, id] }

/-- `OpLabel` with a result id. -/
def instrLabel (id : SPIRVId) : SPIRVInstr :=
  { op := .opLabel, words := [id] }

/-- `OpAccessChain` with result type, result id, base id, and index ids. -/
def instrAccessChain (ty : SPIRVId) (id : SPIRVId) (base : SPIRVId) (indices : List SPIRVId) : SPIRVInstr :=
  { op := .opAccessChain, words := ty :: id :: base :: indices }

/-- `OpCompositeExtract` with result type, result id, composite id, and literal indices. -/
def instrCompositeExtract (ty : SPIRVId) (id : SPIRVId) (composite : SPIRVId) (indices : List Nat) : SPIRVInstr :=
  { op := .opCompositeExtract, words := ty :: id :: composite :: indices.map UInt32.ofNat }

/-- `OpCompositeConstruct` with result type, result id, and constituent ids. -/
def instrCompositeConstruct (ty : SPIRVId) (id : SPIRVId) (constituents : List SPIRVId) : SPIRVInstr :=
  { op := .opCompositeConstruct, words := ty :: id :: constituents }

/-- `OpLoad` with result type, result id, pointer id, and optional memory access. -/
def instrLoad (ty : SPIRVId) (id : SPIRVId) (ptr : SPIRVId) (ma : MemoryAccess := .none) : SPIRVInstr :=
  { op := .opLoad
  , words := [ty, id, ptr] ++ (if ma == .none then [] else [ma.code]) }

/-- `OpStore` of a value to a pointer, with optional memory access. -/
def instrStore (ptr value : SPIRVId) (ma : MemoryAccess := .none) : SPIRVInstr :=
  { op := .opStore
  , words := [ptr, value] ++ (if ma == .none then [] else [ma.code]) }

/-- `OpIAdd` with result type, result id, and two operand ids. -/
def instrIAdd (ty : SPIRVId) (id : SPIRVId) (a b : SPIRVId) : SPIRVInstr :=
  { op := .opIAdd, words := [ty, id, a, b] }

def instrISub (ty : SPIRVId) (id : SPIRVId) (a b : SPIRVId) : SPIRVInstr :=
  { op := .opISub, words := [ty, id, a, b] }

def instrIMul (ty : SPIRVId) (id : SPIRVId) (a b : SPIRVId) : SPIRVInstr :=
  { op := .opIMul, words := [ty, id, a, b] }

def instrBitwiseAnd (ty : SPIRVId) (id : SPIRVId) (a b : SPIRVId) : SPIRVInstr :=
  { op := .opBitwiseAnd, words := [ty, id, a, b] }

def instrBitwiseOr (ty : SPIRVId) (id : SPIRVId) (a b : SPIRVId) : SPIRVInstr :=
  { op := .opBitwiseOr, words := [ty, id, a, b] }

def instrBitwiseXor (ty : SPIRVId) (id : SPIRVId) (a b : SPIRVId) : SPIRVInstr :=
  { op := .opBitwiseXor, words := [ty, id, a, b] }

/-- `OpULessThan` with result type (bool), result id, and two operand ids. -/
def instrULessThan (ty : SPIRVId) (id : SPIRVId) (a b : SPIRVId) : SPIRVInstr :=
  { op := .opULessThan, words := [ty, id, a, b] }

/-- `OpControlBarrier` with three scope/semantics ids. -/
def instrControlBarrier (execScope memScope semantics : SPIRVId) : SPIRVInstr :=
  { op := .opControlBarrier, words := [execScope, memScope, semantics] }

/-- `OpBranch` to a target label id. -/
def instrBranch (target : SPIRVId) : SPIRVInstr :=
  { op := .opBranch, words := [target] }

/-- `OpBranchConditional` with condition, true label, false label, and literal weights. -/
def instrBranchConditional (cond trueLbl falseLbl : SPIRVId) (weights : List Nat := []) : SPIRVInstr :=
  { op := .opBranchConditional, words := [cond, trueLbl, falseLbl] ++ weights.map UInt32.ofNat }

/-- `OpSelectionMerge` with merge label id and selection control mask. -/
def instrSelectionMerge (mergeLbl mask : SPIRVId := 0) : SPIRVInstr :=
  { op := .opSelectionMerge, words := [mergeLbl, mask] }

/-- `OpReturn`. -/
def instrReturn : SPIRVInstr := { op := .opReturn, words := [] }

/-- `OpFunctionEnd`. -/
def instrFunctionEnd : SPIRVInstr := { op := .opFunctionEnd, words := [] }

/-! ## 5. Standard I/O interface header thread -/

/-- Standard compute entry-point prologue instructions (`Shader` capability when requested,
    `Logical` addressing, `GLSL450` memory model). -/
def computePrologue (shader : Bool := true) (am : AddressingModel := .logical)
    (mm : MemoryModel := .glsl450) : List SPIRVInstr :=
  (if shader then [instrCapability .shader] else []) ++ [instrMemoryModel am mm]

/-- Build a compute module with header bound `bound` and entry-point name `name`. -/
def SPIRVModule.compute (name : String) (bound : Nat) (instrs : List SPIRVInstr)
    (header : SPIRVHeader := {}) : SPIRVModule :=
  { header := { header with bound := bound }, entryName := name, instrs := instrs }

end LeanNative.SPIRV
