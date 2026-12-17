import LeanNative.SPIRV.Syntax
import LeanNative.SPIRV.Binary

/-!
# `LeanNative.SPIRV.Eval` - SIMT evaluator for the modelled compute SPIR-V subset

Runs a single SPIR-V compute entry point over a grid of workgroups × local invocations with one
byte-addressed global buffer, a per-workgroup workgroup-shared buffer, and 32-bit SSA values.
Only the opcode subset carried by `LeanNative.SPIRV.Syntax` is modelled; any other instruction or
an out-of-model operand terminates the invocation with an explicit `SPIRVEvalError`.
-/

namespace LeanNative.SPIRV

/-! ## 1. Values, memory, launch geometry -/

/-- A scalar SSA value: 32-bit unsigned word (integers and pointers use the same representation;
    booleans are `0` / `1`). -/
abbrev SPIRVVal := UInt32

/-- Launch geometry: `(x, y, z)` coordinates, each at most 32 bits. -/
structure SPIRVGrid where
  nx : Nat
  ny : Nat := 1
  nz : Nat := 1
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A workgroup-local coordinate triple. -/
structure SPIRVCoord where
  x : Nat := 0
  y : Nat := 0
  z : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Bounds-checked little-endian byte-addressed buffer used for `StorageBuffer` and `Workgroup`
    memory (addresses are byte offsets into `bytes`). -/
structure SPIRVBuf where
  bytes : Array UInt8
  deriving Repr, DecidableEq, Inhabited, BEq

namespace SPIRVBuf

def zeros (n : Nat) : SPIRVBuf := { bytes := Array.replicate n 0 }

def size (b : SPIRVBuf) : Nat := b.bytes.size

def loadU32 (b : SPIRVBuf) (addr : Nat) : Option UInt32 :=
  if addr + 4 ≤ b.bytes.size then
    let b0 : Nat := b.bytes[addr]!.toNat
    let b1 : Nat := b.bytes[addr + 1]!.toNat
    let b2 : Nat := b.bytes[addr + 2]!.toNat
    let b3 : Nat := b.bytes[addr + 3]!.toNat
    some (UInt32.ofNat (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216))
  else none

def storeU32 (b : SPIRVBuf) (addr : Nat) (v : UInt32) : Option SPIRVBuf :=
  if addr + 4 ≤ b.bytes.size then
    let bs := b.bytes.setIfInBounds addr (UInt8.ofNat (v.toNat % 256))
    let bs := bs.setIfInBounds (addr + 1) (UInt8.ofNat (v.toNat / 256 % 256))
    let bs := bs.setIfInBounds (addr + 2) (UInt8.ofNat (v.toNat / 65536 % 256))
    let bs := bs.setIfInBounds (addr + 3) (UInt8.ofNat (v.toNat / 16777216 % 256))
    some { bytes := bs }
  else none

/-- Build a buffer from 32-bit words stored little-endian at consecutive 4-byte slots. -/
def ofU32Words (ws : List UInt32) : SPIRVBuf :=
  let empty := zeros (ws.length * 4)
  let rec go (b : SPIRVBuf) (addr : Nat) : List UInt32 → SPIRVBuf
    | [] => b
    | w :: rest =>
      match b.storeU32 addr w with
      | some b' => go b' (addr + 4) rest
      | none => b
  go empty 0 ws

/-- Read back the word at 4-byte slot `slot`. -/
def readU32Slot? (b : SPIRVBuf) (slot : Nat) : Option UInt32 :=
  b.loadU32 (slot * 4)

end SPIRVBuf

/-! ## 2. Evaluator state and outcomes -/

/-- Explicit operational outcome of the SPIR-V SIMT evaluator. -/
inductive SPIRVEvalError where
  | badHeader          : String → SPIRVEvalError
  | noEntryPoint       : SPIRVEvalError
  | unboundId          : SPIRVId → SPIRVEvalError
  | unsupportedInstr   : SPIRVOpcode → SPIRVEvalError
  | typeMismatch       : SPIRVId → String → SPIRVEvalError
  | outOfBoundsLoad    : StorageClass → Nat → SPIRVEvalError
  | outOfBoundsStore   : StorageClass → Nat → SPIRVEvalError
  | badAddress         : SPIRVId → SPIRVEvalError
  | badRawAccess       : String → SPIRVEvalError
  | uninitializedRead  : SPIRVId → SPIRVEvalError
  | barrierDivergence  : SPIRVEvalError
  | invalidBranch      : SPIRVId → SPIRVEvalError
  | fuelExhausted      : SPIRVEvalError
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Memory class of a pointer value: an offset into the global buffer or into the per-workgroup
    workgroup buffer. -/
inductive SPIRVAddrSpace where
  | storageBuffer
  | workgroup
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A pointer value: a base id whose `OpVariable` declared the storage class plus a byte
    offset accumulated by `OpAccessChain`. -/
structure SPIRVPtr where
  baseId : SPIRVId
  space : SPIRVAddrSpace
  offset : Nat
  deriving Repr, DecidableEq, Inhabited, BEq

/-- A per-invocation SSA value: scalar word or pointer. -/
inductive SPIRVValue where
  | scalar : UInt32 → SPIRVValue
  | pointer : SPIRVPtr → SPIRVValue
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Per-invocation execution state: program counter into the executed handler list, SSA value map
    (id → value), and the workgroup-shared buffer of this workgroup. -/
structure SPIRVThread where
  pc      : Nat := 0
  env     : List (SPIRVId × SPIRVValue) := []
  /-- The workgroup index and local invocation index this invocation runs at. -/
  wgid    : Nat := 0
  lid     : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

def SPIRVThread.lookup? (th : SPIRVThread) (id : SPIRVId) : Option SPIRVValue :=
  th.env.lookup id

def SPIRVThread.bind (th : SPIRVThread) (id : SPIRVId) (v : SPIRVValue) : SPIRVThread :=
  { th with env := (id, v) :: th.env.filter (fun p => p.1 != id) }

/-- A whole launch: grid, workgroup size, global buffer, and the per-buffer base byte offsets
    (`(variable id, byte offset)` pairs) used to bind each `StorageBuffer` `OpVariable` id. -/
structure SPIRVLaunch where
  gridDim   : SPIRVGrid
  localSize : SPIRVGrid
  global    : SPIRVBuf
  workgroupSize : Nat
  bufferOffsets : List (SPIRVId × Nat) := []
  /-- Initial scalar bindings. Module constants take precedence. -/
  scalars : List (SPIRVId × UInt32) := []
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Explicit operational outcome of the SPIR-V evaluator: either a final global buffer or an
    error from the first failing invocation/workgroup. -/
inductive SPIRVOutcome where
  | ok    : SPIRVBuf → SPIRVOutcome
  | error : SPIRVEvalError → SPIRVOutcome
  deriving Repr, DecidableEq, Inhabited, BEq

/-! ## 3. Structured control flow -/

/-- A flattened compute function body: a list of straight-line handlers ending in a terminator.
    `OpLabel`, `OpSelectionMerge` and `OpReturn` are consumed by the flattener; each handler is one
    non-structural instruction. -/
structure SPIRVHandler where
  instr : SPIRVInstr
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Drop structural marker instructions (`OpLabel`, `OpSelectionMerge`) from an instruction list. -/
def stripStructural (is : List SPIRVInstr) : List SPIRVInstr :=
  is.filter (fun i => i.op != .opLabel && i.op != .opSelectionMerge)

/-- A function body is modelled as a single straight-line handler list: the evaluator does not
    interpret back-edges (straight-line kernels only); `OpBranch`/`OpBranchConditional` are rejected
    as unsupported. -/
def SPIRVModule.handlers? (m : SPIRVModule) : Option (List SPIRVInstr) :=
  some (stripStructural m.instrs)

/-! ## 4. Byte-addressed load/store through pointer values -/

def loadPtr (gMem : SPIRVBuf) (wMem : SPIRVBuf) (p : SPIRVPtr) : Option UInt32 :=
  match p.space with
  | .storageBuffer => gMem.loadU32 p.offset
  | .workgroup => wMem.loadU32 p.offset

def storePtr (gMem : SPIRVBuf) (wMem : SPIRVBuf) (p : SPIRVPtr) (v : UInt32) :
    Option (SPIRVBuf × SPIRVBuf) :=
  match p.space with
  | .storageBuffer =>
    match gMem.storeU32 p.offset v with
    | some g' => some (g', wMem)
    | none => none
  | .workgroup =>
    match wMem.storeU32 p.offset v with
    | some w' => some (gMem, w')
    | none => none

/-! ## 5. Straight-line handler semantics -/

/-- SSA id operand at word position `k` (`none` when out of range). -/
def wordAt? (i : SPIRVInstr) (k : Nat) : Option SPIRVId := i.words[k]?

/-- Bind a computed scalar result id (word position `1`) into a thread. -/
def bindResult (th : SPIRVThread) (i : SPIRVInstr) (v : SPIRVValue) : Option SPIRVThread :=
  match wordAt? i 1 with
  | some id => some (th.bind id v)
  | none => none

/-- Evaluate a binary integer operation on two scalar operands and bind the result id. -/
def stepBinOp (th : SPIRVThread) (i : SPIRVInstr)
    (f : UInt32 → UInt32 → UInt32) : Except SPIRVEvalError SPIRVThread :=
  match wordAt? i 2, wordAt? i 3 with
  | some a, some b =>
    match th.lookup? a, th.lookup? b with
    | some (.scalar va), some (.scalar vb) => Except.ok (th.bind i.words[1]! (.scalar (f va vb)))
    | _, _ => Except.error (.typeMismatch a "binary operand")
  | _, _ => Except.error (.badRawAccess "binary operand ids")

/-- Register declarations before execution: `OpVariable` ids in this instruction list with their
    storage class (`StorageBuffer`, `Workgroup`, or `Input` invocation built-in). Workgroup
    variables start at offset 0 in `wMem`; storage buffer variables are bound at the launch's
    `bufferOffsets` base for that id (0 when absent). -/
inductive SPIRVVarKind where
  | storageBuffer
  | workgroup
  | input
  deriving Repr, DecidableEq, Inhabited, BEq

structure SPIRVDecl where
  id : SPIRVId
  kind : SPIRVVarKind
  deriving Repr, DecidableEq, Inhabited, BEq

def collectVariables (is : List SPIRVInstr) : List SPIRVDecl :=
  is.filterMap (fun i =>
    if i.op == .opVariable then
      match i.words with
      | _ty :: id :: sc :: _ =>
        if sc == StorageClass.workgroup.code then some { id := id, kind := .workgroup }
        else if sc == StorageClass.storageBuffer.code then some { id := id, kind := .storageBuffer }
        else if sc == StorageClass.input.code then some { id := id, kind := .input }
        else none
      | _ => none
    else none)

/-- The id at which a function the entry point names is declared: the second operand word of
    `OpFunction` (return type, function id, control, function type). -/
def functionIdOf (i : SPIRVInstr) : Option SPIRVId :=
  if i.op == .opFunction then wordAt? i 1 else none

/-- The entry function's instruction slice: from the `OpFunction` whose id is the entry point id
    to the matching `OpFunctionEnd`. For the single-function kernels modelled here this is every
    instruction after the first `OpFunction`. -/
def entryFunctionInstrs (fnId : SPIRVId) (is : List SPIRVInstr) : List SPIRVInstr :=
  let rec dropUntil : List SPIRVInstr → List SPIRVInstr
    | [] => []
    | i :: rest =>
      if (functionIdOf i == some fnId) then i :: rest else dropUntil rest
  let rec takeUntilEnd : List SPIRVInstr → List SPIRVInstr
    | [] => []
    | i :: rest =>
      if i.op == .opFunctionEnd then [i] else i :: takeUntilEnd rest
  takeUntilEnd (dropUntil is)

/-- Entry point id: the function id of the first `OpEntryPoint` when present, else the first
    `OpFunction`. In the modelled modules `OpEntryPoint` is optional metadata; a compute module
    with no `OpEntryPoint` entry point uses its first `OpFunction`. -/
def entryPointId? (m : SPIRVModule) : Option SPIRVId :=
  match m.instrs.find? (fun i => i.op == .opEntryPoint) with
  | some i => wordAt? i 1
  | none =>
    match m.instrs.find? (fun i => i.op == .opFunction) with
    | some i => wordAt? i 1
    | none => none

/-- Bind an invocation's `Input` built-in variable ids to the scalar global invocation index
    `gid`, and its `StorageBuffer` variable ids to pointers at their launch `bufferOffsets` base.
    `Workgroup` variables start at offset 0 in the workgroup buffer. The thread state also records
    the workgroup index `wgid` and the local invocation index `lid` of the invocation. -/
def initialThread (vars : List SPIRVDecl) (bufferOffsets : List (SPIRVId × Nat))
    (gid wgid lid : Nat) (scalars : List (SPIRVId × UInt32) := []) : SPIRVThread :=
  let bound := scalars.foldl (fun th (id, v) => th.bind id (.scalar v)) {}
  let th : SPIRVThread := vars.foldl (fun (th : SPIRVThread) d =>
    match d.kind with
    | .storageBuffer =>
      th.bind d.id (.pointer { baseId := d.id, space := .storageBuffer
                              , offset := (bufferOffsets.lookup d.id).getD 0 })
    | .workgroup => th.bind d.id (.pointer { baseId := d.id, space := .workgroup, offset := 0 })
    | .input => th.bind d.id (.scalar (UInt32.ofNat gid))) bound
  { th with wgid := wgid, lid := lid }

/-- Run one non-structural instruction over a thread. Loads/stores take and return the global and
    workgroup buffers of this workgroup; arithmetic and pointer formation leave memory unchanged. -/
def stepInstr (th : SPIRVThread) (i : SPIRVInstr) (gMem wMem : SPIRVBuf) :
    Except SPIRVEvalError (SPIRVThread × SPIRVBuf × SPIRVBuf) :=
  let vars := collectVariables [i]
  let _ := vars
  match i.op with
  | .opLabel | .opSelectionMerge => Except.ok (th, gMem, wMem)
  | .opReturn | .opFunctionEnd | .opFunction | .opFunctionParameter => Except.ok (th, gMem, wMem)
  | .opCapability | .opMemoryModel | .opEntryPoint | .opExecutionMode | .opDecorate
  | .opExtension | .opExtInstImport => Except.ok (th, gMem, wMem)
  | .opTypeVoid | .opTypeBool | .opTypeInt | .opTypeVector | .opTypeRuntimeArray
  | .opTypeStruct | .opTypePointer | .opTypeFunction => Except.ok (th, gMem, wMem)
  | .opConstant =>
    match i.words with
    | _ty :: rId :: val :: _ =>
      Except.ok (th.bind rId (.scalar val), gMem, wMem)
    | _ => Except.error (.badRawAccess "OpConstant operands")
  | .opConstantComposite | .opConstantNull => Except.ok (th, gMem, wMem)
  | .opVariable =>
    match i.words with
    | _ty :: id :: sc :: _ =>
      if (sc == StorageClass.workgroup.code || sc == StorageClass.storageBuffer.code
          || sc == StorageClass.input.code) && th.lookup? id != none then
        Except.ok (th, gMem, wMem)
      else if sc == StorageClass.workgroup.code then
        Except.ok (th.bind id (.pointer { baseId := id, space := .workgroup, offset := 0 }), gMem, wMem)
      else if sc == StorageClass.storageBuffer.code then
        Except.ok (th.bind id (.pointer { baseId := id, space := .storageBuffer, offset := 0 }), gMem, wMem)
      else if sc == StorageClass.input.code then
        Except.ok (th, gMem, wMem)
      else Except.error (.unsupportedInstr i.op)
    | _ => Except.error (.unsupportedInstr i.op)
  | .opAccessChain =>
    match i.words with
    | _ty :: rId :: base :: idx :: _ =>
      match th.lookup? base, th.lookup? idx with
      | some (.pointer p), some (.scalar off) =>
        let p' := { p with offset := p.offset + off.toNat * 4 }
        Except.ok (th.bind rId (.pointer p'), gMem, wMem)
      | _, _ => Except.error (.typeMismatch base "access chain base/index")
    | _ => Except.error (.badRawAccess "OpAccessChain operands")
  | .opLoad =>
    match i.words with
    | _ty :: rId :: ptr :: _ =>
      match th.lookup? ptr with
      | some (.pointer p) =>
        match loadPtr gMem wMem p with
        | some v => Except.ok (th.bind rId (.scalar v), gMem, wMem)
        | none =>
          match p.space with
          | .storageBuffer => Except.error (.outOfBoundsLoad .storageBuffer p.offset)
          | .workgroup => Except.error (.outOfBoundsLoad .workgroup p.offset)
      | some (.scalar gid) => Except.ok (th.bind rId (.scalar gid), gMem, wMem)
      | _ => Except.error (.typeMismatch ptr "OpLoad pointer")
    | _ => Except.error (.badRawAccess "OpLoad operands")
  | .opStore =>
    match i.words with
    | ptr :: val :: _ =>
      match th.lookup? ptr, th.lookup? val with
      | some (.pointer p), some (.scalar v) =>
        match storePtr gMem wMem p v with
        | some (g', w') => Except.ok (th, g', w')
        | none =>
          match p.space with
          | .storageBuffer => Except.error (.outOfBoundsStore .storageBuffer p.offset)
          | .workgroup => Except.error (.outOfBoundsStore .workgroup p.offset)
      | _, _ => Except.error (.typeMismatch ptr "OpStore pointer/value")
    | _ => Except.error (.badRawAccess "OpStore operands")
  | .opIAdd | .opISub | .opIMul | .opBitwiseAnd | .opBitwiseOr | .opBitwiseXor =>
    let f : UInt32 → UInt32 → UInt32 := match i.op with
      | .opIAdd => (· + ·)
      | .opISub => (· - ·)
      | .opIMul => (· * ·)
      | .opBitwiseAnd => (· &&& ·)
      | .opBitwiseOr => (· ||| ·)
      | _ => (· ^^^ ·)
    match stepBinOp th i f with
    | Except.ok th' => Except.ok (th', gMem, wMem)
    | Except.error e => Except.error e
  | .opULessThan =>
    match wordAt? i 2, wordAt? i 3 with
    | some a, some b =>
      match th.lookup? a, th.lookup? b with
      | some (.scalar va), some (.scalar vb) =>
        match wordAt? i 1 with
        | some rId =>
          Except.ok (th.bind rId (.scalar (if va < vb then 1 else 0)), gMem, wMem)
        | none => Except.error (.badRawAccess "OpULessThan result id")
      | _, _ => Except.error (.typeMismatch a "OpULessThan operands")
    | _, _ => Except.error (.badRawAccess "OpULessThan operands")
  | _ => Except.error (.unsupportedInstr i.op)

/-- Run a straight-line handler list to completion (fuel = remaining handler steps). The list is
    expected to contain only non-structural instructions; `OpReturn` / `OpFunctionEnd` terminate. -/
def runStraightLine (fuel : Nat) (handlers : List SPIRVInstr) (th : SPIRVThread)
    (gMem wMem : SPIRVBuf) :
    Except SPIRVEvalError (SPIRVThread × SPIRVBuf × SPIRVBuf) :=
  match fuel, handlers with
  | 0, _ :: _ => Except.error .fuelExhausted
  | _, [] => Except.ok (th, gMem, wMem)
  | fuel + 1, i :: rest =>
    match i.op with
    | .opReturn | .opFunctionEnd => Except.ok (th, gMem, wMem)
    | .opLabel | .opSelectionMerge => runStraightLine fuel rest th gMem wMem
    | _ =>
      match stepInstr th i gMem wMem with
      | Except.ok (th', g', w') => runStraightLine fuel rest th' g' w'
      | Except.error e => Except.error e

/-! ## 6. Grid launch -/

/-- Run one workgroup: initialize each local invocation's thread with variable declarations and
    its global invocation index `gid = wgIdx * launch.localSize.nx + lidIdx`, run the straight-line
    handler list, fold stores back into the shared global buffer sequentially across the
    workgroup's invocations. -/
def runWorkgroup (body : List SPIRVInstr) (vars : List SPIRVDecl) (bufferOffsets : List (SPIRVId × Nat))
    (localSize : SPIRVGrid) (wgIdx : Nat) (lid : List SPIRVCoord)
    (gMem : SPIRVBuf) (scalars : List (SPIRVId × UInt32) := []) : Except SPIRVEvalError SPIRVBuf :=
  let handlers := stripStructural body
  let wgBase := wgIdx * localSize.nx
  lid.foldl (fun acc l =>
    match acc with
    | Except.error e => Except.error e
    | Except.ok g =>
      let lidIdx := l.x + l.y * localSize.nx + l.z * localSize.nx * localSize.ny
      let gid := wgBase + lidIdx
      let th0 := initialThread vars bufferOffsets gid wgIdx lidIdx scalars
      match runStraightLine handlers.length handlers th0 g (SPIRVBuf.zeros 0) with
      | Except.ok (_th, g', _w') => Except.ok g'
      | Except.error e => Except.error e) (Except.ok gMem)

/-- Enumerate coordinates `0 .. n-1` for the z, y and x axes of a grid. -/
def gridCoords (g : SPIRVGrid) : List SPIRVCoord :=
  (List.range g.nz).flatMap (fun z =>
    (List.range g.ny).flatMap (fun y =>
      (List.range g.nx).map (fun x => { x := x, y := y, z := z })))

/-- Deterministically evaluate a compute module on a launch configuration. The evaluator requires
    the module header to be a well-formed SPIR-V 1.5 preamble (`checkSPIRVHeader`), an entry
    function to exist, and iterates workgroups and local invocations in lexicographic order. -/
def evalSPIRVKernel (m : SPIRVModule) (launch : SPIRVLaunch) : SPIRVOutcome :=
  if !checkSPIRVHeader m.header then
    .error (.badHeader "header is not a SPIR-V 1.5 preamble")
  else
    match entryPointId? m with
    | none => .error .noEntryPoint
    | some fnId =>
      let globals := m.instrs.takeWhile (fun i => i.op != .opFunction)
      let vars := collectVariables globals
      let body := globals.filter (fun i => i.op == .opConstant) ++ entryFunctionInstrs fnId m.instrs
      let locals := gridCoords launch.localSize
      let wgs := gridCoords launch.gridDim
      match wgs.foldl (fun acc (wgc : SPIRVCoord) =>
        match acc with
        | SPIRVOutcome.error e => SPIRVOutcome.error e
        | SPIRVOutcome.ok g =>
          let wgIdx := wgc.x + wgc.y * launch.gridDim.nx + wgc.z * launch.gridDim.nx * launch.gridDim.ny
          match runWorkgroup body vars launch.bufferOffsets launch.localSize wgIdx locals g launch.scalars with
          | Except.ok g' => SPIRVOutcome.ok g'
          | Except.error e => SPIRVOutcome.error e) (SPIRVOutcome.ok launch.global) with
      | SPIRVOutcome.ok g => SPIRVOutcome.ok g
      | SPIRVOutcome.error e => SPIRVOutcome.error e

/-! ## 7. Canonical vector-add kernel -/

/-- The vector-add compute module: three `StorageBuffer` variables `a` (id `7`), `b` (id `8`),
    `out` (id `9`), and an `Input` global-invocation-id variable (id `10`). Each invocation loads
    `gid` from the `Input` variable, forms `&a[gid]`, `&b[gid]`, `&out[gid]` with one-index
    `OpAccessChain`s, loads `a[gid]` and `b[gid]`, computes `OpIAdd`, and stores to `out[gid]`. -/
def spvVectorModule (name : String) (alpha : Option UInt32) : SPIRVModule :=
  { header := { bound := 64 }
  , entryName := name
  , instrs :=
      computePrologue ++
      [ instrEntryPoint .glCompute 6 name [7, 8, 9, 10]
      , instrExecutionMode 6 (.localSize 1 1 1)
      , instrDecorate 10 (.builtIn .globalInvocationId)
      , instrTypeVoid 5
      , instrTypeInt 1 32 true
      , instrTypePointer 2 .storageBuffer 1
      , instrTypePointer 3 .input 1
      , instrTypeFunction 4 5 [ ]
      ] ++ (match alpha with | some v => [instrConstant 1 20 v] | none => []) ++ [
        instrVariable 2 7 .storageBuffer
      , instrVariable 2 8 .storageBuffer
      , instrVariable 2 9 .storageBuffer
      , instrVariable 3 10 .input
      , instrFunction 5 6 .none 4
      , instrLabel 13
      , instrLoad 1 11 10
      , instrAccessChain 2 14 7 [11]
      , instrAccessChain 2 15 8 [11]
      , instrAccessChain 2 16 9 [11]
      , instrLoad 1 17 14
      , instrLoad 1 18 15
      ] ++ (match alpha with
        | none => [instrIAdd 1 19 17 18]
        | some _ => [instrIMul 1 21 20 17, instrIAdd 1 19 21 18]) ++
      [ instrStore 16 19
      , instrReturn
      , instrFunctionEnd ] }

/-- The number of lanes controls dispatch, independently of the fixed SSA id bound. -/
def spvVecAddModule : SPIRVModule := spvVectorModule "vec_add" none

/-- Launch `n` single-lane workgroups, with `a` at byte offset `0`, `b` at `a.length * 4`, and `out` at
    `(a.length + b.length) * 4` in the global buffer. -/
def spvVecAddLaunch (n : Nat) (a b : List UInt32) : SPIRVLaunch :=
  { gridDim := { nx := n, ny := 1, nz := 1 }
  , localSize := { nx := 1, ny := 1, nz := 1 }
  , global := SPIRVBuf.ofU32Words (a ++ b ++ List.replicate a.length 0)
  , workgroupSize := 0
  , bufferOffsets := [ (7, 0), (8, a.length * 4), (9, (a.length + b.length) * 4) ] }

end LeanNative.SPIRV
