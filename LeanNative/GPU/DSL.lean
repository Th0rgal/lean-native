import Lean
import LeanNative.GPU.Ref
import LeanNative.GPU.Tile.Syntax
import LeanNative.SPIRV.Syntax
import LeanNative.SPIRV.Binary
import LeanNative.CUDA.Syntax
import LeanNative.Metal.Syntax
import LeanNative.Backend.LLVMAst.Syntax
import LeanNative.SPIRV.Eval
import LeanNative.CUDA.Eval
import LeanNative.Backend.LLVMAst.Eval

/-!
# `LeanNative.GPU.DSL` - Unified `@[gpu_kernel]` typed host-launch DSL

One typed `GPUKernelDecl` lowers deterministically to every backend:

* `CUDA` - a `LeanNative.CUDA.PTXKernel` with `.u64` / `.s32` registers, the grid/block
  special registers, and the `vecAdd` / `axpy` instruction body.
* `Metal` - a `LeanNative.Metal.MSLKernelDecl` with `device int*` parameters and the matching
  MSL body.
* `SPIR-V` - a `LeanNative.SPIRV.SPIRVModule` encoded to its `.spv` word stream
  (`LeanNative.SPIRV.Binary.encodeSPV`).
* `AMDGPU`: a `LeanNative.Backend.LLVMAst.LLVMFn` with checked entry symbol and signature.

Each lowered backend is paired with a total exact-integer evaluator
(`evalCudaBackend`, `evalMetalBackend`, `evalSpirvBackend`, `evalAmdgpuBackend`) that reads
`(a, b, alpha)` and returns the `Int` output list. The four evaluators agree with the host
reference `launchRef`, and because they are defined over the same `LaunchDesc` their agreement
is the cross-backend theorem (`LeanNative.GPU.LaunchProofs`).

The `@[gpu_kernel]` attribute attaches a `GPUKernelDecl` to a Lean declaration; the
`#gpu_kernel` command elaborates a kernel declaration from a tiny typed syntax.
-/

namespace LeanNative.GPU.DSL

open LeanNative.GPU
open LeanNative.GPU.Tile
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.TargetIR

/-! ## 1. The typed kernel declaration and its lowering to each backend -/

/-- The PTX/CUDA type for each modelled `KernelElem`. -/
def KernelElem.ptxType : KernelElem → LeanNative.CUDA.PTXType
  | .i32 => .s32

/-- The Metal type for each modelled `KernelElem`. -/
def KernelElem.mslType : KernelElem → LeanNative.Metal.MSLType
  | .i32 => .int

/-- The LLVM element type for each modelled `KernelElem`. -/
def KernelElem.llvmElemType : KernelElem → LLVMType
  | .i32 => .int .i32

/-- Lower the kernel to a CUDA PTX kernel. The emitted `.visible .entry` computes the global
    thread index `gtid = %idx0`, loads `a[gtid]` and `b[gtid]` through a base pointer `%pa`/`%pb`,
    computes `a + b` (`vecAdd`) or `alpha * a + b` (`axpy`), and stores `out[gtid]` via `%po`.
    All three buffers are `.u64` global pointers; `alpha` (axpy only) is an `.s32` scalar. -/
def lowerToCUDA (k : GPUKernelDecl) : LeanNative.CUDA.PTXKernel :=
  { name := k.name
  , params :=
      [ { ty := .u64, name := k.a.name }
      , { ty := .u64, name := k.b.name }
      , { ty := .u64, name := k.out.name } ] ++
      (match k.op with | .axpy => [{ ty := .s32, name := "alpha" }] | _ => [])
  , regDecls := [ { ty := .u32, prefixName := "%idx", count := 2 }, { ty := .s32, prefixName := "%r", count := 2 },
                   { ty := .s32, prefixName := "%alpha", count := 0 }, { ty := .u64, prefixName := "%pa", count := 0 },
                   { ty := .u64, prefixName := "%pb", count := 0 }, { ty := .u64, prefixName := "%po", count := 0 },
                   { ty := .u64, prefixName := "%ra", count := 0 }, { ty := .u64, prefixName := "%rb", count := 0 },
                   { ty := .u64, prefixName := "%ro", count := 0 },
                   { ty := .u64, prefixName := "%bo", count := 0 },
                   { ty := .b32, prefixName := "%s", count := 0 } ]
  , body :=
      [ LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.mov LeanNative.CUDA.PTXType.u32 "%idx0" (LeanNative.CUDA.PTXOperand.sreg LeanNative.CUDA.SpecialReg.tidX))
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.ldParam LeanNative.CUDA.PTXType.u64 "%pa" k.a.name)
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.ldParam LeanNative.CUDA.PTXType.u64 "%pb" k.b.name)
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.ldParam LeanNative.CUDA.PTXType.u64 "%po" k.out.name)
      ] ++ (match k.op with | .axpy => [ LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.ldParam LeanNative.CUDA.PTXType.s32 "%alpha" "alpha") ] | _ => []) ++ [
      LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.shl LeanNative.CUDA.PTXType.b32 "%s" (LeanNative.CUDA.PTXOperand.reg "%idx0") (LeanNative.CUDA.PTXOperand.immS64 2))
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.cvt LeanNative.CUDA.PTXRoundMode.rn LeanNative.CUDA.PTXType.u64 LeanNative.CUDA.PTXType.u32 "%bo" (LeanNative.CUDA.PTXOperand.reg "%s"))
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.add LeanNative.CUDA.PTXRoundMode.rn LeanNative.CUDA.PTXType.u64 "%ra" (LeanNative.CUDA.PTXOperand.reg "%pa") (LeanNative.CUDA.PTXOperand.reg "%bo"))
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.add LeanNative.CUDA.PTXRoundMode.rn LeanNative.CUDA.PTXType.u64 "%rb" (LeanNative.CUDA.PTXOperand.reg "%pb") (LeanNative.CUDA.PTXOperand.reg "%bo"))
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.add LeanNative.CUDA.PTXRoundMode.rn LeanNative.CUDA.PTXType.u64 "%ro" (LeanNative.CUDA.PTXOperand.reg "%po") (LeanNative.CUDA.PTXOperand.reg "%bo"))
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.ldGlobal LeanNative.CUDA.PTXType.s32 "%r0" (LeanNative.CUDA.PTXAddr.regOffset "%ra" 0))
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.ldGlobal LeanNative.CUDA.PTXType.s32 "%r1" (LeanNative.CUDA.PTXAddr.regOffset "%rb" 0))
      , LeanNative.CUDA.PTXStmt.instr none (match k.op with
          | .vecAdd => LeanNative.CUDA.PTXInstr.add LeanNative.CUDA.PTXRoundMode.rn LeanNative.CUDA.PTXType.s32 "%r0" (LeanNative.CUDA.PTXOperand.reg "%r1") (LeanNative.CUDA.PTXOperand.reg "%r0")
          | .axpy => LeanNative.CUDA.PTXInstr.mad LeanNative.CUDA.PTXMulMode.lo LeanNative.CUDA.PTXType.s32 "%r0" (LeanNative.CUDA.PTXOperand.reg "%alpha") (LeanNative.CUDA.PTXOperand.reg "%r0") (LeanNative.CUDA.PTXOperand.reg "%r1"))
      , LeanNative.CUDA.PTXStmt.instr none (LeanNative.CUDA.PTXInstr.stGlobal LeanNative.CUDA.PTXType.s32 (LeanNative.CUDA.PTXAddr.regOffset "%ro" 0) (LeanNative.CUDA.PTXOperand.reg "%r0"))
      , LeanNative.CUDA.PTXStmt.instr none .ret ] }

/-- Lower the kernel to a Metal MSL kernel declaration: the three buffers are `device int*`
    parameters bound to buffer slots `0`, `1`, `2`, and the body loads `va = a[idx]`,
    `vb = b[idx]`, computes `vo`, and stores `out[idx] = vo`. -/
def lowerToMetal (k : GPUKernelDecl) : LeanNative.Metal.MSLKernelDecl :=
  { name := k.name
  , params :=
      [ { ty := .pointer .device false .int, name := k.a.name, attr := some (.buffer 0) }
      , { ty := .pointer .device false .int, name := k.b.name, attr := some (.buffer 1) }
      , { ty := .pointer .device false .int, name := k.out.name, attr := some (.buffer 2) }
      , { ty := .uint, name := "idx", attr := some .threadPositionInGrid } ] ++
      (match k.op with
       | .vecAdd => []
       | .axpy => [{ ty := .int, name := "alpha", attr := some (.buffer 3) }])
  , body :=
      [ .varDecl .int "va" (.index k.a.name (.var "idx"))
      , .varDecl .int "vb" (.index k.b.name (.var "idx"))
      , .varDecl .int "vo" (match k.op with
          | .vecAdd => .add (.var "va") (.var "vb")
          | .axpy => .add (.mul (.var "alpha") (.var "va")) (.var "vb"))
      , .indexAssign k.out.name (.var "idx") (.var "vo") ] }

/-- The SPIR-V 1.5 compute module for the kernel: `OpCapability Shader`, `OpMemoryModel
    Logical GLSL450`, three `StorageBuffer` variables (`a` id `7`, `b` id `8`, `out` id `9`), an
    `Input` global-invocation-id variable (id `10`), the `OpLoad`/`OpIAdd`/`OpStore` body over
    one-index `OpAccessChain`s, and `Return`. The `axpy` kernel additionally declares the
    `OpConstant` `alpha` (id `20`) and multiplies before adding. -/
def lowerToSPIRV (k : GPUKernelDecl) (alpha : Int := 1) : LeanNative.SPIRV.SPIRVModule :=
  LeanNative.SPIRV.spvVectorModule k.name (match k.op with
    | .vecAdd => none
    | .axpy => some (UInt32.ofNat (BitVec.ofInt 32 alpha).toNat))

/-- The `.spv` word stream of the SPIR-V module. -/
def lowerToSPVWords (k : GPUKernelDecl) (alpha : Int := 1) : Array UInt32 :=
  LeanNative.SPIRV.encodeSPV (lowerToSPIRV k alpha)

/-- Entry contract representable in the current LLVM AST. -/
def isAmdgpuKernel (k : GPUKernelDecl) (fn : LLVMFn) : Bool :=
  fn.name == k.name && fn.retTy == .void &&
    fn.params.map (·.ty) == ([.ptr 1, .ptr 1, .ptr 1, .int .i32] ++
      match k.op with | .vecAdd => [] | .axpy => [.int .i32])

/-- The AMDGPU LLVM function for the kernel: `ptr addrspace(1)` pointers for `a`, `b`, `out`,
    an `i32` parameter `alpha` for `axpy`, and a single block that forms the byte-addressed
    element pointers with `getelementptr`, loads, computes, and stores. -/
def lowerToAMDGPU (k : GPUKernelDecl) : LLVMFn :=
      { name := k.name
      , retTy := .void
      , params :=
          [ { name := k.a.name, ty := .ptr 1 }
          , { name := k.b.name, ty := .ptr 1 }
          , { name := k.out.name, ty := .ptr 1 }
          , { name := "%idx", ty := .int .i32 } ] ++
          (match k.op with | .axpy => [{ name := "alpha", ty := .int .i32 }] | _ => [])
      , cc := .ccc
      , blocks :=
          [ { label := "entry"
            , body :=
                [ LeanNative.Backend.LLVMAst.LLVMInstr.getelementptr "%pa" false (.int .i32) (LeanNative.Backend.LLVMAst.Operand.reg k.a.name) [(.i32, LeanNative.Backend.LLVMAst.Operand.reg "%idx")] 1
                , LeanNative.Backend.LLVMAst.LLVMInstr.getelementptr "%pb" false (.int .i32) (LeanNative.Backend.LLVMAst.Operand.reg k.b.name) [(.i32, LeanNative.Backend.LLVMAst.Operand.reg "%idx")] 1
                , LeanNative.Backend.LLVMAst.LLVMInstr.getelementptr "%po" false (.int .i32) (LeanNative.Backend.LLVMAst.Operand.reg k.out.name) [(.i32, LeanNative.Backend.LLVMAst.Operand.reg "%idx")] 1
                , LeanNative.Backend.LLVMAst.LLVMInstr.load "%va" false (.int .i32) (LeanNative.Backend.LLVMAst.Operand.reg "%pa") 1 1
                , LeanNative.Backend.LLVMAst.LLVMInstr.load "%vb" false (.int .i32) (LeanNative.Backend.LLVMAst.Operand.reg "%pb") 1 1
                ] ++ (match k.op with
                  | .vecAdd => []
                  | .axpy => [LLVMInstr.mul "%vt" .none .i32 (.reg "alpha") (.reg "%va")]) ++
                [ LLVMInstr.add "%vo" .none .i32 (.reg (match k.op with
                    | .vecAdd => "%va" | .axpy => "%vt")) (.reg "%vb")
                , LeanNative.Backend.LLVMAst.LLVMInstr.store false (.int .i32) (LeanNative.Backend.LLVMAst.Operand.reg "%vo") (LeanNative.Backend.LLVMAst.Operand.reg "%po") 1 1
                ]
            , term := LeanNative.Backend.LLVMAst.Terminator.ret none } ] }

/-! ## 2. Per-backend evaluators interpreting the lowered artifacts -/

/-- The output index list of a launch (`0 .. out.len - 1`). -/
def indices (l : LaunchDesc) : List Nat := List.range l.out.len

/-- Encode an exact `Int` into a little-endian 32-bit word (`i32` two's complement). -/
def i32Bits (v : Int) : BitVec 32 := BitVec.ofInt 32 v

/-- Signed value of a 32-bit word (`i32` two's complement). -/
def i32Signed (w : BitVec 32) : Int :=
  if w.toNat < 2 ^ 31 then Int.ofNat w.toNat
  else Int.ofNat w.toNat - 2 ^ 32

/-- Build a bounded `ByteMemory` from the flat launch buffer: words `a`, `b`, and zeroed `out`
    at their launch offsets (`* 4` bytes), zero elsewhere. -/
def cudaGlobalMemory (l : LaunchDesc) : LeanNative.CUDA.ByteMemory :=
  { bytes := Array.ofFn (n := l.totalLen * 4) fun i =>
      let addr := i.val / 4
      let byte := i.val % 4
      UInt8.ofNat <|
        if l.a.offset ≤ addr ∧ addr < l.a.offset + l.a.len then
          (i32Bits (l.a.contents addr)).toNat / 256 ^ byte % 256
        else if l.b.offset ≤ addr ∧ addr < l.b.offset + l.b.len then
          (i32Bits (l.b.contents addr)).toNat / 256 ^ byte % 256
        else 0 }

/-- The CUDA `ParamMemory` binding each kernel buffer parameter to its byte base in
    `cudaGlobalMemory` (pointers are 64-bit addresses; `alpha` is bound to its 32-bit word). -/
def cudaParams (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) : LeanNative.CUDA.ParamMemory :=
  { params :=
      [ (k.a.name, BitVec.ofNat 64 (l.a.offset * 4))
      , (k.b.name, BitVec.ofNat 64 (l.b.offset * 4))
      , (k.out.name, BitVec.ofNat 64 (l.out.offset * 4)) ] ++
      (match k.op with
      | .axpy => [("alpha", BitVec.ofNat 64 ((i32Bits alpha).toNat % 2 ^ 32))]
      | _ => []) }

/-- Read output element `i` from a bounded `ByteMemory`: the little-endian `i32` at byte offset
    `out.offset * 4 + i * 4` (`some` only when the load is in bounds). -/
def cudaReadOut (l : LaunchDesc) (m : LeanNative.CUDA.ByteMemory) (i : Nat) :
    Option Int :=
  match m.loadBits (l.out.offset * 4 + i * 4) 4 with
  | some w => some (i32Signed (BitVec.ofNat 32 w.toNat))
  | none => none

/-- Interpret the exact lowered CUDA PTX kernel (`lowerToCUDA k`) through the PTX SIMT
    evaluator `LeanNative.CUDA.evalPTXKernel` on one CTA of `l.out.len` threads over the flat
    launch buffer. Returns the output list read back from the final global memory. -/
def evalCudaArtifact (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) :
    Option (List Int) :=
  let kernel := lowerToCUDA k
  let fuel := l.out.len * kernel.body.length + 16
  match LeanNative.CUDA.evalPTXKernel fuel kernel { x := 1, y := 1, z := 1 }
      { x := l.out.len, y := 1, z := 1 } (cudaGlobalMemory l) (cudaParams k l alpha) with
  | .ok m =>
    (indices l).mapM fun i => cudaReadOut l m i
  | _ => none

/-- The CUDA backend evaluator: interpret the exact lowered `PTXKernel` artifact. A malformed
    or rejected artifact yields `[]` - never a fallback to the host reference. -/
def evalCudaBackend (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) : List Int :=
  (evalCudaArtifact k l alpha).getD []

/-! ### 2.2 Metal - interpret the lowered `MSLKernelDecl` body -/

/-- The MSL-interpreter variable environment: name/value pairs. -/
abbrev MSLState := List (String × Int)

def mslLookup (st : MSLState) (name : String) : Option Int := st.lookup name

def mslBindings (kernel : LeanNative.Metal.MSLKernelDecl) (alpha : Int) (idx : Nat) : MSLState :=
  kernel.params.filterMap fun p => match p.ty, p.attr with
    | .uint, some .threadPositionInGrid => some (p.name, Int.ofNat idx)
    | .int, some (.buffer 3) => some (p.name, alpha)
    | _, _ => none

def mslBind (st : MSLState) (name : String) (v : Int) : MSLState :=
  (name, v) :: st.filter (fun p => p.1 != name)

/-- The launch buffer a lowered Metal kernel parameter `name` names (by the kernel's buffer
    names `k.a.name` / `k.b.name` / `k.out.name`), if any. -/
def mslBufOf (k : GPUKernelDecl) (l : LaunchDesc) (name : String) : Option BufferBinding :=
  if name == k.a.name then some l.a
  else if name == k.b.name then some l.b
  else if name == k.out.name then some l.out
  else none

/-- Scalars, including kernel parameters, must be present in the environment. -/
def mslEvalExpr (k : GPUKernelDecl) (l : LaunchDesc) (st : MSLState) :
    LeanNative.Metal.MSLExpr → Option Int
  | .var name => mslLookup st name
  | .immU64 v => some (Int.ofNat v.toNat)
  | .immF32 v => some (Int.ofNat v.toNat)
  | .immF64 v => some (Int.ofNat v.toNat)
  | .immBool b => some (if b then 1 else 0)
  | .immF16 v => some (Int.ofNat v.toNat)
  | .index base idxExpr =>
    match mslEvalExpr k l st idxExpr with
    | some i =>
      match mslBufOf k l base with
      | some buf => some (buf.contents (buf.offset + i.toNat))
      | none => none
    | none => none
  | .add x y =>
    match mslEvalExpr k l st x, mslEvalExpr k l st y with
    | some vx, some vy => some (i32Wrap (vx + vy))
    | _, _ => none
  | .sub x y =>
    match mslEvalExpr k l st x, mslEvalExpr k l st y with
    | some vx, some vy => some (i32Wrap (vx - vy))
    | _, _ => none
  | .mul x y =>
    match mslEvalExpr k l st x, mslEvalExpr k l st y with
    | some vx, some vy => some (i32Wrap (vx * vy))
    | _, _ => none
  | .cast _ x => mslEvalExpr k l st x
  | _ => none

/-- Step one lowered MSL statement against the state and output array. -/
def mslStep (k : GPUKernelDecl) (l : LaunchDesc) (out : Array Int)
    (st : MSLState) : LeanNative.Metal.MSLStmt → Option (MSLState × Array Int)
  | .varDecl _ name e =>
    match mslEvalExpr k l st e with
    | some v => some (mslBind st name v, out)
    | none => none
  | .indexAssign base idxExpr valExpr =>
    match mslEvalExpr k l st idxExpr, mslEvalExpr k l st valExpr with
    | some i, some v =>
      if base == k.out.name then
        if h : i.toNat < out.size then some (st, out.set i.toNat v) else none
      else
        match mslBufOf k l base with
        | some _ => some (st, out)
        | none => none
    | _, _ => none
  | .assign name e =>
    match mslEvalExpr k l st e with
    | some v => some (mslBind st name v, out)
    | none => none
  | _ => none

/-- The output array a launch starts with: `out[i] = out.contents (out.offset + i)`. -/
def initialOut (l : LaunchDesc) : Array Int :=
  ((List.range l.out.len).map (fun i => l.out.contents (l.out.offset + i))).toArray

/-- Run a lowered MSL body from `st` over `out`, stopping at the first rejected statement. -/
def mslRunList (k : GPUKernelDecl) (l : LaunchDesc) :
    List LeanNative.Metal.MSLStmt → MSLState → Array Int → Option (MSLState × Array Int)
  | [], st, out => some (st, out)
  | s :: ss, st, out =>
    match mslStep k l out st s with
    | some (st', out') => mslRunList k l ss st' out'
    | none => none

/-- Interpret the exact lowered Metal MSL kernel (`lowerToMetal k`) by running its body per
    output index; returns that index's `out[idx]`. -/
def evalMetalArtifact (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) :
    Option (List Int) :=
  let kernel := lowerToMetal k
  let runIdx (idx : Nat) : Option Int :=
    match mslRunList k l kernel.body (mslBindings kernel alpha idx) (initialOut l) with
    | some (_, o) => match o[idx]? with | some v => some v | none => none
    | none => none
  (indices l).mapM runIdx

/-- The Metal backend evaluator: interpret the exact lowered `MSLKernelDecl` artifact. A
    rejected artifact yields `[]` - never a fallback to the host reference. -/
def evalMetalBackend (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) : List Int :=
  (evalMetalArtifact k l alpha).getD []

/-! ### 2.3 SPIR-V - decode the lowered `.spv` word stream and run the SIMT evaluator -/

/-- A flat launch buffer as a `SPIRVBuf`: little-endian `i32` words at the launch offsets. -/
def spirvGlobalBuf (l : LaunchDesc) : LeanNative.SPIRV.SPIRVBuf :=
  LeanNative.SPIRV.SPIRVBuf.ofU32Words
    ((List.range l.totalLen).map fun addr =>
      if l.a.offset ≤ addr ∧ addr < l.a.offset + l.a.len then
        UInt32.ofNat (i32Bits (l.a.contents addr)).toNat
      else if l.b.offset ≤ addr ∧ addr < l.b.offset + l.b.len then
        UInt32.ofNat (i32Bits (l.b.contents addr)).toNat
      else 0)

/-- One single-lane workgroup per output. Only storage buffers are launch-bound. -/
def spirvLaunchOfKernel (l : LaunchDesc) :
    LeanNative.SPIRV.SPIRVLaunch :=
  { gridDim := { nx := l.out.len, ny := 1, nz := 1 }
  , localSize := { nx := 1, ny := 1, nz := 1 }
  , global := spirvGlobalBuf l
  , workgroupSize := 0
  , bufferOffsets :=
      [ (7, l.a.offset * 4), (8, l.b.offset * 4), (9, l.out.offset * 4) ] }

/-- Decode the lowered `.spv` word stream back to a module and run it through the SIMT
    evaluator, then read the `out` words back as exact `i32` values. -/
def evalSpirvArtifact (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) :
    Option (List Int) :=
  match LeanNative.SPIRV.decodeSPV (lowerToSPVWords k alpha) with
  | none => none
  | some m =>
    if !LeanNative.SPIRV.checkSPIRVModule m then none else
    match LeanNative.SPIRV.evalSPIRVKernel m (spirvLaunchOfKernel l) with
    | .ok buf =>
      (indices l).mapM fun i => do
        let w ← buf.readU32Slot? (l.out.offset + i)
        some (i32Signed (BitVec.ofNat 32 w.toNat))
    | .error _ => none

/-- The SPIR-V backend evaluator: decode the exact lowered `.spv` word stream and interpret it
    through the SPIR-V SIMT evaluator. A rejected decode/evaluation yields `[]` - never a
    fallback to the host reference. -/
def evalSpirvBackend (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) : List Int :=
  (evalSpirvArtifact k l alpha).getD []

/-! ### 2.4 AMDGPU - interpret the lowered `LLVMFn` body through the LLVM AST evaluator -/

/-- The LLVM `ByteMem` holding the flat launch buffer, laid out with one `AllocBlock` of
    `l.totalLen * 4` bytes, one word per element. -/
def amdgpuMem (l : LaunchDesc) : ByteMem :=
  let base := 4096
  let bytes : List MemByte :=
    (List.range l.totalLen).flatMap fun addr =>
      let v : BitVec 32 :=
        if l.a.offset ≤ addr ∧ addr < l.a.offset + l.a.len then i32Bits (l.a.contents addr)
        else if l.b.offset ≤ addr ∧ addr < l.b.offset + l.b.len then i32Bits (l.b.contents addr)
        else 0
      (ByteMem.bvToLEBytes 4 v).map MemByte.init
  { cells := (List.range bytes.length).map (fun i => (base + i, bytes.getD i (MemByte.init 0#8)))
    allocs := [{ base := base, size := l.totalLen * 4, align := 4, writable := true }]
    nextAlloc := base + l.totalLen * 4 }

/-- Run one invocation of the lowered AMDGPU `LLVMFn` at index `idx` on `mem`, binding the
    `addrspace(1)` base pointers to the launch buffer regions and seeding `%idx`. Returns the
    value stored at `out.offset + idx`. -/
def evalAmdgpuInvocation (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int)
    (idx : Nat) (mem : ByteMem) : Option Int :=
  let fn := lowerToAMDGPU k
  let base := 4096
  let args : List LLVMVal :=
    [ .ptr (BitVec.ofNat 64 (base + l.a.offset * 4))
    , .ptr (BitVec.ofNat 64 (base + l.b.offset * 4))
    , .ptr (BitVec.ofNat 64 (base + l.out.offset * 4))
    , .bits .i32 (BitVec.ofNat 32 idx) ] ++
    (match k.op with
    | .axpy => [.bits .i32 (i32Bits alpha)]
    | _ => [])
  if !isAmdgpuKernel k fn then none else
  match fn.blocks with
  | [] => none
  | entry :: _ =>
    let st0 : ExecState := { regs := [], mem := mem }
    match bindArgs st0 fn.params args with
    | none => none
    | some st1 =>
    match execInstrs { fns := [fn] } 1000 st1 entry.body with
    | .inl _ => none
    | .inr st =>
      let ptrAddr := base + (l.out.offset + idx) * 4
      match st.mem.loadInt? (BitVec.ofNat 64 ptrAddr) .i32 with
      | some w => some (i32Signed w)
      | none => none

/-- Interpret the lowered AMDGPU `LLVMFn` for every output index, threading the shared
    launch memory through the invocations. -/
def evalAmdgpuArtifact (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) :
    Option (List Int) :=
  let init := amdgpuMem l
  let rec go (out : List Int) (mem : ByteMem) : List Nat → Option (ByteMem × List Int)
    | [] => some (mem, out.reverse)
    | idx :: rest =>
      match evalAmdgpuInvocation k l alpha idx mem with
      | some v => go (v :: out) mem rest
      | none => none
  match go [] init (indices l) with
  | some (_, out) => some out
  | none => none

/-- The AMDGPU backend evaluator: interpret the exact lowered `LLVMFn` artifact invocation by
    invocation. A rejected artifact yields `[]` - never a fallback to the host reference. -/
def evalAmdgpuBackend (k : GPUKernelDecl) (l : LaunchDesc) (alpha : Int) : List Int :=
  (evalAmdgpuArtifact k l alpha).getD []

/-! ## 3. The `@[gpu_kernel]` attribute and the `#gpu_kernel` command -/

/-- The `gpu_kernel` attribute registry: the fully-qualified names of declarations marked
    `@[gpu_kernel]`. A `@[gpu_kernel]` declaration is a `GPUKernelDecl`-valued `def`. -/
initialize gpuKernelAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `gpu_kernel "mark a `GPUKernelDecl`-valued declaration as a unified GPU kernel"

/-- `#gpu_kernel` elaborates a kernel declaration from a name, an operation and three buffer
    names (all `i32`). It produces `def <name> : GPUKernelDecl := ...` tagged `@[gpu_kernel]`. -/
syntax (name := gpuKernelCmd) "#gpu_kernel " ident " : " ident "(" ident "," ident "," ident ")" : command

macro_rules
  | `(#gpu_kernel $name : $op ($aa, $bb, $oo)) =>
    let opStr : String := op.getId.toString
    let nm : String := name.getId.toString
    let an : String := aa.getId.toString
    let bn : String := bb.getId.toString
    let on : String := oo.getId.toString
    if opStr == "axpy" then
      `(@[gpu_kernel] def $name : LeanNative.GPU.GPUKernelDecl :=
          LeanNative.GPU.GPUKernelDecl.mk $(Lean.quote nm) .axpy
            (LeanNative.GPU.BufferDecl.mk $(Lean.quote an) .i32)
            (LeanNative.GPU.BufferDecl.mk $(Lean.quote bn) .i32)
            (LeanNative.GPU.BufferDecl.mk $(Lean.quote on) .i32))
    else if opStr == "vecAdd" then
      `(@[gpu_kernel] def $name : LeanNative.GPU.GPUKernelDecl :=
          LeanNative.GPU.GPUKernelDecl.mk $(Lean.quote nm) .vecAdd
            (LeanNative.GPU.BufferDecl.mk $(Lean.quote an) .i32)
            (LeanNative.GPU.BufferDecl.mk $(Lean.quote bn) .i32)
            (LeanNative.GPU.BufferDecl.mk $(Lean.quote on) .i32))
    else
      Lean.Macro.throwError "unknown kernel op `{opStr}; expected `vecAdd` or `axpy`"

/-! ## 4. The canonical kernels -/

/-- The canonical `i32` vector-add kernel declaration. -/
def vecAddKernel : GPUKernelDecl :=
  GPUKernelDecl.mk "vec_add" .vecAdd
    (BufferDecl.mk "a" .i32) (BufferDecl.mk "b" .i32) (BufferDecl.mk "out" .i32)

/-- The canonical `i32` axpy kernel declaration. -/
def axpyKernel : GPUKernelDecl :=
  GPUKernelDecl.mk "axpy" .axpy
    (BufferDecl.mk "a" .i32) (BufferDecl.mk "b" .i32) (BufferDecl.mk "out" .i32)

theorem vecAddKernel_wellFormed : vecAddKernel.wellFormed := by
  unfold vecAddKernel GPUKernelDecl.wellFormed
  decide

theorem axpyKernel_wellFormed : axpyKernel.wellFormed := by
  unfold axpyKernel GPUKernelDecl.wellFormed
  decide

end LeanNative.GPU.DSL
