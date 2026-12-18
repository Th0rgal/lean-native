import LeanNative.Dataflow.GPUBridge

/-!
# `LeanNative.Dataflow.Gpu` - schedule-gated GPU dispatch with input-independent validation

An untrusted `GpuSchedule` pairs a host `Schedule` with an optional GPU target. It is accepted
only when `checkScheduleLegal` accepts the host schedule and the automatically lowered kernel
passes `validateKernel` on the selected target, all behind `CertifiedGate.withFallback`.

`validateKernel` replaces the per-input `validateArtifacts` simulation on the new path. The
artifact must equal, word for word or node for node, the canonical production artifact of its
target (`lowerToCUDA`, `lowerToSPVWords`, `lowerToAMDGPU`, `lowerToMetal`), generated from the
kernel and `alpha` alone. That template is certified by a symbolic pass over its AST or word
stream into the per-element dependency expression `KExpr`, which equals the dependency
expression of the dataflow kernel. The CUDA, Metal and AMDGPU summaries also run at validation
time; the SPIR-V summary decodes the module and runs only in the certification theorems, so
validation never calls `decodeSPV` or `checkSPIRVModule`. No check sees a `LaunchDesc`, a buffer
or a length, and every summary step consults an environment of at most `maxSymBindings`
entries, so the cost is linear in the artifact size.

Host and device buffer management, H2D and D2H transfers, launch marshaling, driver calls,
device synchronization and physical execution are outside this module.
-/

namespace LeanNative.Dataflow
open GPU GPU.DSL

inductive GpuTarget where
  | cuda | spirv | amdgpu | metal
  deriving DecidableEq, Repr

inductive KBuf where
  | a | b | out
  deriving DecidableEq, Repr

/-- Dependency expression of one output element. `read buf` is `buf` at the element's own index. -/
inductive KExpr where
  | read (buf : KBuf)
  | alpha
  | add (x y : KExpr)
  | mul (x y : KExpr)
  deriving DecidableEq, Repr

namespace KExpr

def rank : KExpr → Nat
  | .read .a => 0
  | .read .b => 1
  | .read .out => 2
  | .alpha => 3
  | .add _ _ => 4
  | .mul _ _ => 5

/-- Commutative operands are ordered by `rank`, so backends may emit either order. -/
def mkAdd (x y : KExpr) : KExpr := if y.rank < x.rank then .add y x else .add x y
def mkMul (x y : KExpr) : KExpr := if y.rank < x.rank then .mul y x else .mul x y

/-- Signed modular `i32` value of the expression at one element. -/
def eval (a b out alpha : Int) : KExpr → Int
  | .read .a => a
  | .read .b => b
  | .read .out => out
  | .alpha => alpha
  | .add x y => i32Wrap (x.eval a b out alpha + y.eval a b out alpha)
  | .mul x y => i32Wrap (x.eval a b out alpha * y.eval a b out alpha)

end KExpr

/-- The dataflow dependency graph of a pure elementwise kernel: `out[i]` reads `a[i]` and `b[i]`. -/
def kernelDeps : KernelOp → KExpr
  | .vecAdd => .mkAdd (.read .a) (.read .b)
  | .axpy => .mkAdd (.mkMul .alpha (.read .a)) (.read .b)

/-! ## Symbolic summaries of the lowered artifacts -/

inductive SymVal where
  | index
  | byteOff
  | entry
  | builtin
  | base (buf : KBuf)
  | elem (buf : KBuf)
  | val (e : KExpr)
  deriving DecidableEq, Repr

def maxSymBindings := 32

structure SymState (κ : Type) where
  env : List (κ × SymVal) := []
  write : Option KExpr := none
  const : Option UInt32 := none

namespace SymState
variable {κ : Type} [BEq κ]

def get (st : SymState κ) (k : κ) : Option SymVal := st.env.lookup k

def bind (st : SymState κ) (k : κ) (v : SymVal) : Option (SymState κ) :=
  if st.env.length < maxSymBindings then some { st with env := (k, v) :: st.env } else none

def bindFresh (st : SymState κ) (k : κ) (v : SymVal) : Option (SymState κ) :=
  if (st.get k).isNone then st.bind k v else none

def bin (st : SymState κ) (f : KExpr → KExpr → KExpr) (fresh : Bool) (d : κ)
    (x y : Option SymVal) : Option (SymState κ) :=
  match x, y with
  | some (.val a), some (.val b) =>
    if fresh then st.bindFresh d (.val (f a b)) else st.bind d (.val (f a b))
  | _, _ => none

def load (st : SymState κ) (fresh : Bool) (d : κ) : Option SymVal → Option (SymState κ)
  | some (.elem buf) =>
    if fresh then st.bindFresh d (.val (.read buf)) else st.bind d (.val (.read buf))
  | _ => none

/-- The only admitted store is a single write of a value to the output element. -/
def store (st : SymState κ) (ptr val : Option SymVal) : Option (SymState κ) :=
  match ptr, val, st.write with
  | some (.elem .out), some (.val e), none => some { st with write := some e }
  | _, _, _ => none

end SymState

def runSteps {σ ι : Type} (step : σ → ι → Option σ) : List ι → σ → Option σ
  | [], st => some st
  | i :: rest, st =>
    match step st i with
    | some st' => runSteps step rest st'
    | none => none

def kernelBuf (k : GPUKernelDecl) (name : String) : Option KBuf :=
  if name == k.a.name then some .a
  else if name == k.b.name then some .b
  else if name == k.out.name then some .out
  else none

/-! ### CUDA PTX -/

def cudaOperand (st : SymState String) : CUDA.PTXOperand → Option SymVal
  | .reg r => st.get r
  | .sreg .tidX => some .index
  | _ => none

def cudaStep (k : GPUKernelDecl) (params : List CUDA.PTXParamDecl) (st : SymState String) :
    CUDA.PTXInstr → Option (SymState String)
  | .mov .u32 d src =>
    match cudaOperand st src with
    | some .index => st.bind d .index
    | _ => none
  | .ldParam .u64 d p =>
    if params.contains ⟨.u64, p⟩ then
      match kernelBuf k p with
      | some buf => st.bind d (.base buf)
      | none => none
    else none
  | .ldParam .s32 d p =>
    if p == "alpha" && params.contains ⟨.s32, p⟩ then st.bind d (.val .alpha) else none
  | .shl .b32 d x (.immS64 s) =>
    match cudaOperand st x with
    | some .index => if s == 2 then st.bind d .byteOff else none
    | _ => none
  | .cvt _ .u64 .u32 d x =>
    match cudaOperand st x with
    | some .byteOff => st.bind d .byteOff
    | _ => none
  | .add _ .u64 d x y =>
    match cudaOperand st x, cudaOperand st y with
    | some (.base buf), some .byteOff => st.bind d (.elem buf)
    | _, _ => none
  | .ldGlobal .s32 d (.regOffset r off) => if off == 0 then st.load false d (st.get r) else none
  | .add _ .s32 d x y => st.bin .mkAdd false d (cudaOperand st x) (cudaOperand st y)
  | .mul .lo .s32 d x y => st.bin .mkMul false d (cudaOperand st x) (cudaOperand st y)
  | .mad .lo .s32 d x y z =>
    match cudaOperand st x, cudaOperand st y, cudaOperand st z with
    | some (.val a), some (.val b), some (.val c) => st.bind d (.val (.mkAdd (.mkMul a b) c))
    | _, _, _ => none
  | .stGlobal .s32 (.regOffset r off) src =>
    if off == 0 then st.store (st.get r) (cudaOperand st src) else none
  | _ => none

def cudaRun (k : GPUKernelDecl) (params : List CUDA.PTXParamDecl) :
    List CUDA.PTXStmt → SymState String → Option KExpr
  | .instr none .ret :: rest, st => if rest.isEmpty then st.write else none
  | .instr none i :: rest, st =>
    match cudaStep k params st i with
    | some st' => cudaRun k params rest st'
    | none => none
  | _, _ => none

/-- `%tid.x` is block local, so the summary indexes by the thread position in its block. -/
def summarizeCuda (k : GPUKernelDecl) (art : CUDA.PTXKernel) : Option KExpr :=
  if art.name == k.name && art.params.length ≤ maxSymBindings && art.sharedDecls.isEmpty then
    cudaRun k art.params art.body {}
  else none

/-! ### Metal MSL -/

/-- Host buffer slot of each buffer in the `lowerToMetal` binding convention. -/
def KBuf.metalSlot : KBuf → Nat
  | .a => 0
  | .b => 1
  | .out => 2

def metalParam (k : GPUKernelDecl) (st : SymState String) (p : Metal.MSLParamDecl) :
    Option (SymState String) :=
  match p.ty, p.attr with
  | .pointer .device false .int, some (.buffer s) =>
    match kernelBuf k p.name with
    | some buf => if s == buf.metalSlot then st.bindFresh p.name (.base buf) else none
    | none => none
  | .uint, some .threadPositionInGrid => st.bindFresh p.name .index
  | .int, some (.buffer 3) => st.bindFresh p.name (.val .alpha)
  | _, _ => none

def metalExpr (st : SymState String) : Metal.MSLExpr → Option SymVal
  | .var x => st.get x
  | .index base (.var i) =>
    match st.get base, st.get i with
    | some (.base buf), some .index => some (.val (.read buf))
    | _, _ => none
  | .add x y =>
    match metalExpr st x, metalExpr st y with
    | some (.val a), some (.val b) => some (.val (.mkAdd a b))
    | _, _ => none
  | .mul x y =>
    match metalExpr st x, metalExpr st y with
    | some (.val a), some (.val b) => some (.val (.mkMul a b))
    | _, _ => none
  | _ => none

def metalStep (st : SymState String) : Metal.MSLStmt → Option (SymState String)
  | .varDecl .int x e =>
    match metalExpr st e with
    | some (.val v) => st.bindFresh x (.val v)
    | _ => none
  | .indexAssign base (.var i) e =>
    match st.get base, st.get i with
    | some (.base .out), some .index => st.store (some (.elem .out)) (metalExpr st e)
    | _, _ => none
  | _ => none

def summarizeMetal (k : GPUKernelDecl) (art : Metal.MSLKernelDecl) : Option KExpr :=
  if art.name == k.name && art.sharedDecls.isEmpty then
    match runSteps (metalParam k) art.params {} with
    | some st =>
      match runSteps metalStep art.body st with
      | some st' => st'.write
      | none => none
    | none => none
  else none

/-! ### SPIR-V -/

/-- Storage buffer ids follow the `spirvLaunchOfKernel` binding convention. -/
def spirvBuf (id : UInt32) : Option KBuf :=
  if id == 7 then some .a else if id == 8 then some .b else if id == 9 then some .out else none

def spirvGlobalStep (st : SymState UInt32) (i : SPIRV.SPIRVInstr) : Option (SymState UInt32) :=
  match i.op, i.words with
  | .opCapability, _ | .opMemoryModel, _ | .opTypeVoid, _ | .opTypePointer, _
  | .opTypeFunction, _ => some st
  | .opExecutionMode, [fn, m, 1, 1, 1] =>
    if m == (SPIRV.ExecutionMode.localSize 1 1 1).code && st.get fn == some .entry then some st
    else none
  | .opTypeInt, [_, 32, 1] => some st
  | .opEntryPoint, _ :: fn :: _ => st.bindFresh fn .entry
  | .opDecorate, [t, d, b] =>
    if d == (SPIRV.Decoration.builtIn .globalInvocationId).code &&
        b == SPIRV.BuiltIn.globalInvocationId.code then st.bindFresh t .builtin else none
  | .opVariable, [_, id, sc] =>
    if sc == SPIRV.StorageClass.storageBuffer.code then
      match spirvBuf id with
      | some buf => st.bindFresh id (.base buf)
      | none => none
    else if sc == SPIRV.StorageClass.input.code then
      -- The decorated id becomes the invocation index only once it is declared `Input`.
      if st.get id == some .builtin then st.bind id .index else none
    else none
  | .opConstant, [_, id, v] =>
    if st.const.isNone then (st.bindFresh id (.val .alpha)).map ({ · with const := some v })
    else none
  | _, _ => none

def spirvBodyStep (st : SymState UInt32) (i : SPIRV.SPIRVInstr) : Option (SymState UInt32) :=
  match i.op, i.words with
  | .opLabel, _ => some st
  | .opAccessChain, [_, r, base, idx] =>
    match st.get base, st.get idx with
    | some (.base buf), some .index => st.bindFresh r (.elem buf)
    | _, _ => none
  | .opLoad, [_, r, ptr] =>
    match st.get ptr with
    | some .index => st.bindFresh r .index
    | v => st.load true r v
  | .opIAdd, [_, r, x, y] => st.bin .mkAdd true r (st.get x) (st.get y)
  | .opIMul, [_, r, x, y] => st.bin .mkMul true r (st.get x) (st.get y)
  | .opStore, [ptr, v] => st.store (st.get ptr) (st.get v)
  | _, _ => none

/-- Returns the summary and the module constant standing for `alpha`, if any. -/
def spirvRun : Bool → List SPIRV.SPIRVInstr → SymState UInt32 → Option (KExpr × Option UInt32)
  | _, [], _ => none
  | inFn, i :: rest, st =>
    if i.op == .opReturn then
      if inFn && rest == [SPIRV.instrFunctionEnd] then st.write.map (·, st.const) else none
    else if i.op == .opFunction then
      match inFn, i.words with
      | false, [_, id, _, _] => if st.get id == some .entry then spirvRun true rest st else none
      | _, _ => none
    else
      match if inFn then spirvBodyStep st i else spirvGlobalStep st i with
      | some st' => spirvRun inFn rest st'
      | none => none

def alphaWord (alpha : Int) : UInt32 := UInt32.ofNat (BitVec.ofInt 32 alpha).toNat

def summarizeSpirv (alpha : Int) (words : Array UInt32) : Option KExpr :=
  match SPIRV.decodeSPV words with
  | some m =>
    if SPIRV.checkSPIRVModule m then
      match spirvRun false m.instrs {} with
      | some (e, none) => some e
      | some (e, some c) => if c == alphaWord alpha then some e else none
      | none => none
    else none
  | none => none

/-! ### AMDGPU LLVM -/

def amdgpuOperand (st : SymState String) : Backend.LLVMAst.Operand → Option SymVal
  | .reg r => st.get r
  | _ => none

def amdgpuStep (st : SymState String) : Backend.LLVMAst.LLVMInstr → Option (SymState String)
  | .getelementptr d _ (.int .i32) base [(.i32, idx)] _ =>
    match amdgpuOperand st base, amdgpuOperand st idx with
    | some (.base buf), some .index => st.bindFresh d (.elem buf)
    | _, _ => none
  | .load d false (.int .i32) p _ _ => st.load true d (amdgpuOperand st p)
  | .add d .none .i32 x y => st.bin .mkAdd true d (amdgpuOperand st x) (amdgpuOperand st y)
  | .mul d .none .i32 x y => st.bin .mkMul true d (amdgpuOperand st x) (amdgpuOperand st y)
  | .store false (.int .i32) v p _ _ => st.store (amdgpuOperand st p) (amdgpuOperand st v)
  | _ => none

/-- Arguments are positional: three buffers, the host supplied element index, then `alpha`. -/
def amdgpuArgs : List SymVal := [.base .a, .base .b, .base .out, .index, .val .alpha]

def summarizeAmdgpu (k : GPUKernelDecl) (fn : Backend.LLVMAst.LLVMFn) : Option KExpr :=
  if isAmdgpuKernel k fn then
    match fn.blocks with
    | [⟨_, [], body, .ret none⟩] =>
      match runSteps (fun st (p : String × SymVal) => st.bindFresh p.1 p.2)
          ((fn.params.map (·.name)).zip amdgpuArgs) {} with
      | some st =>
        match runSteps amdgpuStep body st with
        | some st' => st'.write
        | none => none
      | none => none
    | _ => none
  else none

/-! ## Artifacts and the agreement test -/

inductive GpuArtifact where
  | cuda (kernel : CUDA.PTXKernel)
  | spirv (words : Array UInt32)
  | amdgpu (fn : Backend.LLVMAst.LLVMFn)
  | metal (kernel : Metal.MSLKernelDecl)

def GpuArtifact.target : GpuArtifact → GpuTarget
  | .cuda _ => .cuda
  | .spirv _ => .spirv
  | .amdgpu _ => .amdgpu
  | .metal _ => .metal

deriving instance DecidableEq for GpuArtifact

/-- Number of statements, instructions or words the validator traverses. -/
def GpuArtifact.astSize : GpuArtifact → Nat
  | .cuda kernel => kernel.params.length + kernel.body.length
  | .spirv words => words.size
  | .amdgpu fn => fn.params.length + (fn.blocks.map (·.body.length)).sum
  | .metal kernel => kernel.params.length + kernel.body.length

/-- The production emission path of each target. -/
def emitArtifact (t : GpuTarget) (k : GPUKernelDecl) (alpha : Int) : GpuArtifact :=
  match t with
  | .cuda => .cuda (lowerToCUDA k)
  | .spirv => .spirv (lowerToSPVWords k alpha)
  | .amdgpu => .amdgpu (lowerToAMDGPU k)
  | .metal => .metal (lowerToMetal k)

def summarizeArtifact (k : GPUKernelDecl) (alpha : Int) : GpuArtifact → Option KExpr
  | .cuda kernel => summarizeCuda k kernel
  | .spirv words => summarizeSpirv alpha words
  | .amdgpu fn => summarizeAmdgpu k fn
  | .metal kernel => summarizeMetal k kernel

/-- The summary that runs at validation time. SPIR-V words are compared exactly with the
certified template instead, so no decoding happens here. -/
def summaryChecked (k : GPUKernelDecl) : GpuArtifact → Bool
  | .cuda kernel => summarizeCuda k kernel == some (kernelDeps k.op)
  | .spirv _ => true
  | .amdgpu fn => summarizeAmdgpu k fn == some (kernelDeps k.op)
  | .metal kernel => summarizeMetal k kernel == some (kernelDeps k.op)

/-- Input-independent agreement test: the artifact must be the canonical production artifact of
its target, whose memory accesses and arithmetic equal the dataflow dependency graph of the
kernel. Both checks are linear in the artifact size. -/
def validateKernel (k : GPUKernelDecl) (alpha : Int) (art : GpuArtifact) : Bool :=
  art == emitArtifact art.target k alpha && summaryChecked k art

/-! ## The schedule gate -/

structure GpuChoice where
  target : GpuTarget
  block : Nat
  deriving DecidableEq, Repr

/-- An untrusted host schedule that may also select a GPU target. -/
structure GpuSchedule where
  host : Schedule := .seq
  gpu : Option GpuChoice := none
  deriving DecidableEq, Repr

def GpuTarget.blockLocalIndex : GpuTarget → Bool
  | .cuda => true
  | _ => false

/-- Element byte offsets must fit 32 bits, and a block local index needs a single block. -/
def gpuIndexLegal (t : GpuTarget) (n b : Nat) : Bool :=
  n ≤ 2 ^ 30 && (!t.blockLocalIndex || n / b == 1)

def admitGpu (v : VectorPlan) (h : HardwareProfile) (c : GpuChoice) : Bool :=
  decide (gridLegal v.n c.block) && gpuIndexLegal c.target v.n c.block && gpuProfitable h v.n &&
    validateKernel v.kernel v.alpha (emitArtifact c.target v.kernel v.alpha)

structure GpuEmission where
  choice : GpuChoice
  kernel : GPUKernelDecl
  launch : LaunchDesc
  artifact : GpuArtifact

/-- `lowerGPU` for one target with input-independent validation. -/
def lowerGPUChecked (v : VectorPlan) (h : HardwareProfile) (c : GpuChoice) : Option GpuEmission :=
  if admitGpu v h c then
    some ⟨c, v.kernel, v.launch c.block, emitArtifact c.target v.kernel v.alpha⟩
  else none

/-- Automatic lowering of the map stage of an admitted pure plan. No `@[gpu_kernel]`
declaration is consulted. `square` has no `KernelOp`, so those plans stay on the host. -/
def autoVector : DataflowPlan → Option VectorPlan
  | .rangeMap n .index | .fusedMapReduce n _ .index _ =>
    some ⟨.vecAdd, n.toNat, Int.ofNat, fun _ => 0, 1⟩
  | _ => none

/-- A GPU stage feeding a reduction needs monoid evidence for the reduction operator. There is
no approximation contract route, so an operator without evidence is rejected. -/
def gpuReduceLegal (facts : AlgebraicFacts) : DataflowPlan → Bool
  | .fusedMapReduce _ _ _ op => (facts.lookup op).isSome
  | _ => true

/-- The host slot supports CPU tasks and reductions. Vector dispatch belongs
to the standalone scheduler or the separate GPU choice. -/
def gpuHostSupported : Schedule → Bool
  | .gpuGrid _ | .simd _ => false
  | .parTasks a b => gpuHostSupported a && gpuHostSupported b
  | .seq | .parChunked _ | .treeReduce _ => true

/-- Preserve CPU work, including siblings of vector proposals. -/
def gpuHostSchedule : Schedule → Schedule
  | .gpuGrid _ | .simd _ => .seq
  | .parTasks a b => .parTasks (gpuHostSchedule a) (gpuHostSchedule b)
  | s => s

def checkGpuScheduleLegal (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) : Bool :=
  gpuHostSupported s.host && checkScheduleLegal p facts s.host &&
    match s.gpu, autoVector p with
    | none, _ => true
    | some c, some v => gpuReduceLegal facts p && admitGpu v h c
    | some _, none => false

def gpuGate (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile) :
    Transform.CertifiedGate GpuSchedule Unit :=
  ⟨0, fun _ => 0, fun _ _ => checkGpuScheduleLegal p facts h⟩

def gpuChecked (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile) (s : GpuSchedule) :=
  (gpuGate p facts h).withFallback {} () s

/-- `gpuChecked` behind an external admission such as the production benchmark gate. -/
def gpuCheckedAdmitted (allowed : Bool) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : GpuSchedule) :=
  (gpuGate p facts h).withAdmission allowed {} () s

/-- A GPU artifact exists only for a schedule that survived the gate. -/
def emitGpu (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile) (s : GpuSchedule) :
    Option GpuEmission :=
  match (gpuChecked p facts h s).gpu, autoVector p with
  | some c, some v => some ⟨c, v.kernel, v.launch c.block, emitArtifact c.target v.kernel v.alpha⟩
  | _, _ => none

/-- CUDA indexes by `%tid.x`, so its only block is the whole vector. -/
def gpuBlock (t : GpuTarget) (n : Nat) : Nat :=
  if t.blockLocalIndex then n else Nat.gcd n 1024

/-- Only a choice that `admitGpu` accepts is proposed. A CUDA vector longer than one block of
`1024` threads stays on the host. -/
def gpuProposable (t : GpuTarget) (h : HardwareProfile) (n : Nat) : Bool :=
  gpuProfitable h n && n ≤ 2 ^ 30 && (!t.blockLocalIndex || n ≤ 1024)

def proposeGpuSchedule (p : DataflowPlan) (h : HardwareProfile) (t : GpuTarget) : GpuSchedule :=
  let gpu : Option GpuChoice := match autoVector p with
    | some v => if gpuProposable t h v.n then some ⟨t, gpuBlock t v.n⟩ else none
    | none => none
  ⟨gpuHostSchedule (proposeSchedule p h), gpu⟩

def synthesizeGpu (p : DataflowPlan) (h : HardwareProfile) (t : GpuTarget) :=
  gpuChecked p {} h (proposeGpuSchedule p h t)

end LeanNative.Dataflow
