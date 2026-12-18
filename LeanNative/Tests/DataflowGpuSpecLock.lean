import LeanNative.Proofs.Dataflow.GpuProofs
import LeanNative.Dataflow.Extract
import LeanNative.Dataflow.Lower
import LeanNative.Driver.Optimize

/-!
# `TASK-G10-005` spec lock: schedule-gated GPU dispatch

Valid and invalid schedules through the four production emission paths, the registry rejection
tests, mutated artifacts for every backend, the production benchmark gate as external
admission, the import-closure audit and the axiom lock of the new theorems.

Nothing here executes on a device. Host transfer, launch and DMA are external.
-/

namespace LeanNative.Tests.DataflowGpu
open LeanNative.Dataflow LeanNative.GPU LeanNative.GPU.DSL
open LeanNative.Driver.Optimize

private def hw : HardwareProfile := {cpuCores := 16, gpuCores := 64, spawnOverheadNs := 0}
private def targets : List GpuTarget := [.cuda, .spirv, .amdgpu, .metal]
private def iota := DataflowPlan.rangeMap 512 .index
private def sum := DataflowPlan.fusedMapReduce 512 0 .index .u64Add

/-- A single block for the block local CUDA index, a 64 wide grid elsewhere. -/
private def choice (t : GpuTarget) : GpuChoice := ⟨t, if t == .cuda then 512 else 64⟩
private def sched (t : GpuTarget) (host : Schedule := .seq) : GpuSchedule := ⟨host, some (choice t)⟩

private def emitted (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (t : GpuTarget) : Bool :=
  match emitGpu p facts h s with
  | some e => e.artifact.target == t && e.choice == choice t &&
      validateKernel e.kernel 1 e.artifact && e.launch.gridDim * e.launch.blockDim == 512
  | none => false

/-! ## Valid schedules reach each of the four emission paths -/

#guard targets.all fun t => gpuChecked iota {} hw (sched t) == sched t
#guard targets.all fun t => emitted iota {} hw (sched t) t
#guard targets.all fun t => gpuChecked sum {} hw (sched t (.parChunked 4)) == sched t (.parChunked 4)
#guard targets.all fun t => emitted sum {} hw (sched t (.treeReduce 3)) t
#guard targets.all fun t => synthesizeGpu iota hw t == ⟨.seq, some ⟨t, 512⟩⟩
#guard (gpuChecked iota {} hw {}) == {} && (emitGpu iota {} hw {}).isNone

/-- The emitted artifact is the production lowering of that target, not a test double. -/
private def isProduction : GpuArtifact → Bool
  | .cuda k => k.body == (lowerToCUDA vecAddKernel).body && k.params == (lowerToCUDA vecAddKernel).params
  | .spirv ws => ws == lowerToSPVWords vecAddKernel 1
  | .amdgpu fn => decide (fn = lowerToAMDGPU vecAddKernel)
  | .metal k => k.body == (lowerToMetal vecAddKernel).body
#guard targets.all fun t => ((emitGpu iota {} hw (sched t)).map (isProduction ·.artifact)) == some true

/-! ## Rejection test 1: illegal partition falls back to sequential, no GPU artifact -/

private def rejected (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) : Bool :=
  !checkGpuScheduleLegal p facts h s && gpuChecked p facts h s == {} &&
    (gpuChecked p facts h s).host == .seq && (emitGpu p facts h s).isNone

#guard targets.all fun t => rejected sum {} hw (sched t (.parChunked 0))
#guard targets.all fun t => rejected sum {} hw (sched t (.parChunked 17))
#guard targets.all fun t => rejected iota {} hw (sched t (.parChunked 2))
#guard targets.all fun t => rejected iota {} hw (sched t (.gpuGrid 64))
#guard targets.all fun t => rejected iota {} hw ⟨.seq, some ⟨t, 0⟩⟩
#guard targets.all fun t => rejected iota {} hw ⟨.seq, some ⟨t, 3⟩⟩
#guard targets.all fun t => rejected iota {} hw ⟨.seq, some ⟨t, 1024⟩⟩
#guard targets.all fun t => rejected (.rangeMap 2048 .index) {} hw ⟨.seq, some ⟨t, 2048⟩⟩
#guard rejected iota {} hw ⟨.seq, some ⟨.cuda, 64⟩⟩
#guard targets.all fun t =>
  rejected (.rangeMap 0x80000000 .index) {} hw ⟨.seq, some ⟨t, 1024⟩⟩
#guard (lowerGPUChecked ⟨.vecAdd, 512, Int.ofNat, fun _ => 0, 1⟩ hw ⟨.cuda, 64⟩).isNone

/-! ## Rejection test 2: reduction operator without monoid evidence -/

private def diff := DataflowPlan.fusedMapReduce 512 0 .index .u64Sub
#guard targets.all fun t => rejected diff {} hw (sched t)
#guard targets.all fun t => rejected diff {} hw (sched t (.treeReduce 2))
#guard targets.all fun t => rejected sum {lookup := fun _ => none} hw (sched t)
#guard targets.all fun t =>
  rejected (.fusedMapReduce 512 0 .index (.custom ⟨fun a b => a + b⟩)) {} hw (sched t)

/-! ## Rejection test 3: unprofitable schedules fall back -/

#guard targets.all fun t => rejected (.rangeMap 256 .index) {} hw ⟨.seq, some ⟨t, 64⟩⟩
#guard targets.all fun t => rejected iota {} {hw with gpuCores := 0} (sched t)
#guard targets.all fun t => rejected iota {} {hw with spawnOverheadNs := 1000000} (sched t)
#guard targets.all fun t => (synthesizeGpu (.rangeMap 256 .index) hw t) == {}
#guard targets.all fun t => (synthesizeGpu iota {hw with gpuCores := 0} t) == {}

/-! ## The proposer only proposes admitted choices; CUDA gets one block -/

private def plans : List DataflowPlan :=
  [iota, sum, .rangeMap 257 .index, .rangeMap 1000 .index, .rangeMap 1024 .index,
    .rangeMap 1025 .index, .rangeMap 2048 .index, .rangeMap 3000 .index,
    .rangeMap (2 ^ 30) .index, .rangeMap (2 ^ 30 + 1024) .index,
    .fusedMapReduce 1024 0 .index .u64Add]

/- Every proposed choice passes the gate and emits an artifact of the proposed target. -/
#guard plans.all fun p => targets.all fun t =>
  match (proposeGpuSchedule p hw t).gpu with
  | some c => gpuChecked p {} hw (proposeGpuSchedule p hw t) == proposeGpuSchedule p hw t &&
      ((emitGpu p {} hw (proposeGpuSchedule p hw t)).map (·.artifact.target)) == some t &&
      (c.target != .cuda ||
        (emitGpu p {} hw (proposeGpuSchedule p hw t)).any (·.launch.gridDim == 1))
  | none => true
#guard [512, 1000, 1024].all fun n =>
  synthesizeGpu (.rangeMap n .index) hw .cuda == ⟨.seq, some ⟨.cuda, n.toNat⟩⟩ &&
    (emitGpu (.rangeMap n .index) {} hw (synthesizeGpu (.rangeMap n .index) hw .cuda)).any
      fun e => e.launch.gridDim == 1 && e.launch.blockDim == n.toNat
/- Longer CUDA vectors are not proposed at all; the other targets keep a 1024 wide grid. -/
#guard [1025, 2048, 3000].all fun n => (proposeGpuSchedule (.rangeMap n .index) hw .cuda).gpu.isNone
#guard [GpuTarget.spirv, .amdgpu, .metal].all fun t =>
  synthesizeGpu (.rangeMap 2048 .index) hw t == ⟨.seq, some ⟨t, 1024⟩⟩
#guard targets.all fun t => (proposeGpuSchedule (.rangeMap (2 ^ 30 + 1024) .index) hw t).gpu.isNone

/-! ## Plans without an automatic lowering stay on the host -/

#guard targets.all fun t => rejected (.rangeMap 512 .square) {} hw (sched t)
#guard targets.all fun t => rejected (.fusedMapReduce 512 0 (.squarePlus 1) .u64Add) {} hw (sched t)
#guard targets.all fun t => rejected (.prefixScan 512 0 .u64Add) {} hw (sched t)
#guard targets.all fun t => (synthesizeGpu (.fusedMapReduce 8192 0 .square .u64Add) hw t).gpu.isNone
#guard (lower (.fusedMapReduce 8192 0 .square .u64Add) hw).isSome

/-! ## Rejection test 4: mutated lowerings disagree with the dependency graph -/

private def ok (k : GPUKernelDecl) (art : GpuArtifact) := validateKernel k 3 art
#guard targets.all fun t => [vecAddKernel, axpyKernel].all fun k => ok k (emitArtifact t k 3)
#guard targets.all fun t => !ok vecAddKernel (emitArtifact t axpyKernel 3)
#guard targets.all fun t => !ok axpyKernel (emitArtifact t vecAddKernel 3)

section Cuda
open LeanNative.CUDA

private def cudaMut (k : GPUKernelDecl) (f : PTXInstr → PTXInstr) : GpuArtifact :=
  .cuda { lowerToCUDA k with body := (lowerToCUDA k).body.map fun
    | .instr g i => .instr g (f i)
    | s => s }

private def cudaMutants (k : GPUKernelDecl) : List GpuArtifact := [
  cudaMut k fun | .ldParam .u64 "%pb" _ => .ldParam .u64 "%pb" "a" | i => i,
  cudaMut k fun | .ldParam .u64 "%po" _ => .ldParam .u64 "%po" "b" | i => i,
  cudaMut k fun | .shl ty d x _ => .shl ty d x (.immS64 3) | i => i,
  cudaMut k fun | .mov .u32 d _ => .mov .u32 d (.sreg .ntidX) | i => i,
  cudaMut k fun | .ldGlobal ty "%r1" _ => .ldGlobal ty "%r1" (.regOffset "%rb" 4) | i => i,
  cudaMut k fun | .ldGlobal ty "%r1" _ => .ldGlobal ty "%r1" (.regOffset "%ra" 0) | i => i,
  cudaMut k fun | .stGlobal ty _ v => .stGlobal ty (.regOffset "%ra" 0) v | i => i,
  cudaMut k fun | .stGlobal ty a _ => .stGlobal ty a (.reg "%r1") | i => i,
  cudaMut k fun | .add _ .s32 d x y => .sub .s32 d x y | .mad m ty d x y z => .mad m ty d x z y
                | i => i,
  .cuda { lowerToCUDA k with body := (lowerToCUDA k).body.dropLast },
  .cuda { lowerToCUDA k with body := (lowerToCUDA k).body.dropLast ++
    (lowerToCUDA k).body.drop ((lowerToCUDA k).body.length - 2) },
  .cuda { lowerToCUDA k with body := (lowerToCUDA k).body.map fun
    | .instr _ (.stGlobal ty a v) => .instr (some ⟨"%p", false⟩) (.stGlobal ty a v)
    | s => s },
  .cuda { lowerToCUDA k with name := "other" },
  .cuda { lowerToCUDA k with regDecls := (lowerToCUDA k).regDecls.map fun d =>
    if d.prefixName == "%r" then { d with ty := .u64 } else d },
  .cuda { lowerToCUDA k with regDecls := (lowerToCUDA k).regDecls.filter (·.prefixName != "%ro") },
  .cuda { lowerToCUDA k with localBytes := 4 },
  .cuda { lowerToCUDA k with params := (lowerToCUDA k).params.reverse }]

#guard [vecAddKernel, axpyKernel].all fun k => (cudaMutants k).all (!ok k ·)
#guard !ok vecAddKernel (.cuda cudaSubMutantKernel)

/-- More bindings than `maxSymBindings` are rejected, so every lookup is bounded. -/
private def cudaPadded : GpuArtifact :=
  .cuda { lowerToCUDA vecAddKernel with
    body := (List.range 40).map (fun i => .instr none (.mov .u32 s!"%pad{i}" (.sreg .tidX))) ++
      (lowerToCUDA vecAddKernel).body }
#guard !ok vecAddKernel cudaPadded

end Cuda

section Metal
open LeanNative.Metal

private def metalMut (k : GPUKernelDecl) (f : MSLStmt → MSLStmt) : GpuArtifact :=
  .metal { lowerToMetal k with body := (lowerToMetal k).body.map f }

/-- Rebinds buffer parameters to other host slots, leaving the body untouched. -/
private def metalSlots (k : GPUKernelDecl) (slot : String → Option Nat) : GpuArtifact :=
  let rebind (p : MSLParamDecl) : MSLParamDecl :=
    match slot p.name with
    | some s => { p with attr := some (.buffer s) }
    | none => p
  .metal { lowerToMetal k with params := (lowerToMetal k).params.map rebind }

private def metalMutants (k : GPUKernelDecl) : List GpuArtifact := [
  metalMut k fun | .varDecl ty "vb" _ => .varDecl ty "vb" (.index "a" (.var "idx")) | s => s,
  metalMut k fun | .varDecl ty "vb" _ => .varDecl ty "vb" (.index "out" (.var "idx")) | s => s,
  metalMut k fun | .varDecl ty "va" _ => .varDecl ty "va" (.index "a" (.add (.var "idx") (.var "idx")))
                 | s => s,
  metalMut k fun | .indexAssign _ i v => .indexAssign "a" i v | s => s,
  metalMut k fun | .indexAssign b _ v => .indexAssign b (.var "vo") v | s => s,
  metalMut k fun | .indexAssign b i _ => .indexAssign b i (.var "va") | s => s,
  metalMut k fun | .varDecl ty "vo" (.add x y) => .varDecl ty "vo" (.sub x y) | s => s,
  metalMut k fun | .varDecl ty "vo" (.add x _) => .varDecl ty "vo" x | s => s,
  .metal { lowerToMetal k with body := (lowerToMetal k).body.dropLast },
  .metal { lowerToMetal k with body := (lowerToMetal k).body ++ (lowerToMetal k).body.drop 3 },
  .metal { lowerToMetal k with params := (lowerToMetal k).params.map fun p =>
    if p.name == "b" then { p with name := "a" } else p },
  .metal { lowerToMetal k with params := (lowerToMetal k).params.map fun p =>
    if p.name == "idx" then { p with attr := some (.buffer 4) } else p },
  metalSlots k fun | "a" => some 1 | "b" => some 0 | _ => none,
  metalSlots k fun | "b" => some 2 | "out" => some 1 | _ => none,
  metalSlots k fun | "a" => some 2 | "out" => some 0 | _ => none,
  metalSlots k fun | "out" => some 3 | _ => none,
  metalSlots k fun | "a" => some 1 | _ => none,
  .metal { lowerToMetal k with name := "other" },
  .metal { lowerToMetal k with params := (lowerToMetal k).params.map fun p =>
    if p.name == "a" then { p with ty := .pointer .constant false .int } else p },
  .metal { lowerToMetal k with params := (lowerToMetal k).params.map fun p =>
    if p.name == "idx" then { p with attr := some .threadPositionInThreadgroup } else p }]

#guard [vecAddKernel, axpyKernel].all fun k => (metalMutants k).all (!ok k ·)
#guard !ok vecAddKernel (.metal metalSubMutantKernel)
/- A slot swap is rejected by the summary itself, not only by the exact template comparison. -/
#guard [vecAddKernel, axpyKernel].all fun k =>
  [metalSlots k (fun | "a" => some 1 | "b" => some 0 | _ => none),
   metalSlots k (fun | "b" => some 2 | "out" => some 1 | _ => none)].all fun
    | .metal m => (summarizeMetal k m).isNone
    | _ => false

end Metal

section Spirv
open LeanNative.SPIRV

private def spirvMut (k : GPUKernelDecl) (f : SPIRVInstr → SPIRVInstr) : GpuArtifact :=
  .spirv (encodeSPV { lowerToSPIRV k 3 with instrs := (lowerToSPIRV k 3).instrs.map f })

private def spirvWords (k : GPUKernelDecl) (f : List SPIRVInstr → List SPIRVInstr) : Array UInt32 :=
  encodeSPV { lowerToSPIRV k 3 with instrs := f (lowerToSPIRV k 3).instrs }

private def spirvEdit (k : GPUKernelDecl) (f : List SPIRVInstr → List SPIRVInstr) : GpuArtifact :=
  .spirv (spirvWords k f)

private def spirvMutants (k : GPUKernelDecl) : List GpuArtifact := [
  spirvMut k fun i => if i.op == .opAccessChain && i.words == [2, 15, 8, 11]
    then { i with words := [2, 15, 7, 11] } else i,
  spirvMut k fun i => if i.op == .opAccessChain && i.words == [2, 15, 8, 11]
    then { i with words := [2, 15, 9, 11] } else i,
  spirvMut k fun i => if i.op == .opAccessChain && i.words == [2, 14, 7, 11]
    then { i with words := [2, 14, 7, 7] } else i,
  spirvMut k fun i => if i.op == .opStore then { i with words := [14, 19] } else i,
  spirvMut k fun i => if i.op == .opStore then { i with words := [16, 17] } else i,
  spirvMut k fun i => if i.op == .opIAdd then instrISub 1 19 17 18 else i,
  spirvMut k fun i => if i.op == .opDecorate then { i with words := [10, 11, 27] } else i,
  spirvMut k fun i => if i.op == .opVariable && i.words == [2, 8, 12]
    then { i with words := [2, 8, 1] } else i,
  .spirv (lowerToSPVWords k 3).pop,
  .spirv ((lowerToSPVWords k 3).set! 0 0),
  .spirv #[],
  spirvEdit k (·.filter (· != instrVariable 3 10 .input)),
  spirvEdit k (·.map fun i => if i == instrVariable 3 10 .input then instrVariable 3 10 .private_ else i),
  spirvEdit k (·.map fun i => if i == instrTypeInt 1 32 true then instrTypeInt 1 16 true else i),
  spirvEdit k (·.map fun i => if i == instrTypeInt 1 32 true then instrTypeInt 1 32 false else i),
  spirvEdit k (·.map fun i =>
    if i == instrTypePointer 2 .storageBuffer 1 then instrTypePointer 2 .function 1 else i),
  spirvEdit k (·.map fun i =>
    if i == instrTypePointer 3 .input 1 then instrTypePointer 3 .private_ 1 else i),
  spirvEdit k (·.map fun i => if i == instrVariable 2 9 .storageBuffer then instrVariable 3 9 .storageBuffer else i),
  spirvEdit k (·.map fun i => if i == instrVariable 2 7 .storageBuffer then instrVariable 2 7 .private_ else i),
  spirvEdit k (·.map fun i =>
    if i == instrExecutionMode 6 (.localSize 1 1 1) then instrExecutionMode 6 (.localSize 2 1 1) else i),
  spirvEdit k (·.map fun i =>
    if i == instrEntryPoint .glCompute 6 k.name [7, 8, 9, 10] then instrEntryPoint .glCompute 6 k.name [7, 9]
    else i),
  spirvEdit k (·.map fun i =>
    if i == instrEntryPoint .glCompute 6 k.name [7, 8, 9, 10] then instrEntryPoint .glCompute 6 "other" [7, 8, 9, 10]
    else i),
  spirvEdit k (· ++ [instrVariable 2 30 .storageBuffer]),
  .spirv (encodeSPV { lowerToSPIRV k 3 with header := { (lowerToSPIRV k 3).header with bound := 65 } }),
  .spirv ((lowerToSPVWords k 3).push 0)]


#guard [vecAddKernel, axpyKernel].all fun k => (spirvMutants k).all (!ok k ·)
/- The undeclared invocation index, a narrowed integer type and a wider workgroup are rejected
by the certifying summary too. -/
#guard [vecAddKernel, axpyKernel].all fun k =>
  (summarizeSpirv 3 (spirvWords k (·.filter (· != instrVariable 3 10 .input)))).isNone
#guard [vecAddKernel, axpyKernel].all fun k =>
  (summarizeSpirv 3 (spirvWords k (·.map fun i =>
    if i == instrTypeInt 1 32 true then instrTypeInt 1 16 true else i))).isNone
#guard [vecAddKernel, axpyKernel].all fun k =>
  (summarizeSpirv 3 (spirvWords k (·.map fun i =>
    if i == instrExecutionMode 6 (.localSize 1 1 1) then instrExecutionMode 6 (.localSize 2 1 1)
    else i))).isNone
#guard !ok vecAddKernel (.spirv (encodeSPV spirvSubMutantModule))
/- The module constant must be the plan's `alpha`. -/
#guard validateKernel axpyKernel (-3) (.spirv (lowerToSPVWords axpyKernel (-3)))
#guard !validateKernel axpyKernel 4 (.spirv (lowerToSPVWords axpyKernel 3))
#guard !validateKernel axpyKernel 1 (.spirv (lowerToSPVWords axpyKernel (-3)))

end Spirv

section Amdgpu
open LeanNative.Backend.LLVMAst

private def amdgpuMut (k : GPUKernelDecl) (f : LLVMInstr → LLVMInstr) : GpuArtifact :=
  .amdgpu { lowerToAMDGPU k with blocks := (lowerToAMDGPU k).blocks.map fun b =>
    { b with body := b.body.map f } }

private def amdgpuMutants (k : GPUKernelDecl) : List GpuArtifact := [
  amdgpuMut k fun | .getelementptr "%pb" i t _ ix a => .getelementptr "%pb" i t (.reg "a") ix a
                  | i => i,
  amdgpuMut k fun | .getelementptr "%pb" i t b _ a => .getelementptr "%pb" i t b [(.i32, .reg "a")] a
                  | i => i,
  amdgpuMut k fun | .getelementptr "%pa" i t b _ a =>
                      .getelementptr "%pa" i t b [(.i32, .reg "%idx"), (.i32, .reg "%idx")] a
                  | i => i,
  amdgpuMut k fun | .getelementptr "%pa" i _ b ix a => .getelementptr "%pa" i (.int .i64) b ix a
                  | i => i,
  amdgpuMut k fun | .store v t x _ al a => .store v t x (.reg "%pa") al a | i => i,
  amdgpuMut k fun | .store v t _ p al a => .store v t (.reg "%va") p al a | i => i,
  amdgpuMut k fun | .load "%vb" v t _ al a => .load "%vb" v t (.reg "%po") al a | i => i,
  amdgpuMut k fun | .add d f w x y => .sub d f w x y | i => i,
  amdgpuMut k fun | .add d _ w x y => .add d .nsw w x y | i => i,
  .amdgpu (amdgpuBadEntryMutant k),
  .amdgpu { lowerToAMDGPU k with blocks := [] },
  .amdgpu { lowerToAMDGPU k with blocks := (lowerToAMDGPU k).blocks.map fun b =>
    { b with body := b.body.dropLast } },
  .amdgpu { lowerToAMDGPU k with params := (lowerToAMDGPU k).params.map fun p =>
    if p.name == "b" then { p with name := "a" } else p },
  .amdgpu { lowerToAMDGPU k with cc := .fastcc },
  .amdgpu { lowerToAMDGPU k with retExtAttr := some .zeroext },
  .amdgpu { lowerToAMDGPU k with blocks := (lowerToAMDGPU k).blocks.map fun b =>
    { b with label := "other" } }]

#guard [vecAddKernel, axpyKernel].all fun k => (amdgpuMutants k).all (!ok k ·)

end Amdgpu

/-! ## Validation is independent of the input length -/

private def vec (n : Nat) (op : KernelOp := .vecAdd) : VectorPlan := ⟨op, n, Int.ofNat, fun _ => -7, -3⟩

#guard targets.all fun t => [KernelOp.vecAdd, .axpy].all fun op =>
  (emitArtifact t (vec 512 op).kernel (-3)).astSize ==
    (emitArtifact t (vec (2 ^ 30) op).kernel (-3)).astSize
#guard targets.map (fun t => (emitArtifact t axpyKernel (-3)).astSize) == [19, 115, 13, 9]
/- `validateArtifacts` would evaluate `2 ^ 30` elements here. -/
#guard [GpuTarget.spirv, .amdgpu, .metal].all fun t => admitGpu (vec (2 ^ 30) .axpy) hw ⟨t, 1024⟩
#guard admitGpu (vec 1024 .axpy) hw ⟨.cuda, 1024⟩
#guard !admitGpu (vec (2 ^ 30 + 1024) .axpy) hw ⟨.spirv, 1024⟩

/- Oversized artifacts are rejected after one pass; a quadratic check would not finish here. -/
#guard !ok vecAddKernel (.spirv ((lowerToSPVWords vecAddKernel 3) ++ Array.replicate (2 ^ 20) 0))
#guard !ok vecAddKernel (.spirv (Array.replicate (2 ^ 20) 0 ++ (lowerToSPVWords vecAddKernel 3)))
#guard !ok vecAddKernel (.cuda { lowerToCUDA vecAddKernel with
  body := (lowerToCUDA vecAddKernel).body ++ List.replicate (2 ^ 16) (.instr none .ret) })

/-! ## Validation never decodes SPIR-V

The declarations reachable from the gate, restricted to `LeanNative`, do not include the
decoder or the module checker. The SPIR-V summary that uses them runs only in proofs. -/

open Lean in
private def reach (env : Environment) : Nat → List Name → NameSet → Option NameSet
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, n :: rest, seen =>
    if seen.contains n || !(`LeanNative).isPrefixOf n then reach env fuel rest seen
    else
      let used := match env.find? n with
        | some ci => ci.type.getUsedConstants.toList ++
            (ci.value?.map (·.getUsedConstants.toList)).getD []
        | none => []
      reach env fuel (used ++ rest) (seen.insert n)

open Lean in
run_cmd do
  let env ← getEnv
  let some r := reach env 1000000 [``validateKernel, ``admitGpu, ``checkGpuScheduleLegal, ``gpuChecked,
    ``gpuCheckedAdmitted, ``emitGpu, ``synthesizeGpu] {}
    | throwError "GPU gate reachability budget exhausted"
  unless r.contains ``emitArtifact && r.contains ``summarizeCuda do
    throwError "reachability walk is broken"
  for bad in [``LeanNative.SPIRV.decodeSPV, ``LeanNative.SPIRV.checkSPIRVModule, ``summarizeSpirv,
      ``launchRef, ``validateArtifacts] do
    if r.contains bad then throwError "the gate reaches {bad}"
  let some control := reach env 1000000 [``summarizeSpirv] {}
    | throwError "SPIR-V control reachability budget exhausted"
  unless control.contains ``LeanNative.SPIRV.decodeSPV do
    throwError "summarizeSpirv no longer decodes; update this audit"

/-! ## The production benchmark gate is the external admission -/

private def win : BenchGateInput := {
  runs := 11, aaPairCount := 11, abSampleCount := 11, errorCount := 0,
  workUnitsMatched := true, digestsMatched := true, abGainPermille := 120, aaSpreadPermille := 50 }

private def admitted (g : BenchGateInput) (t : GpuTarget) :=
  gpuCheckedAdmitted (benchmarkGate g).passed iota {} hw (sched t)

#guard targets.all fun t => admitted win t == sched t
#guard targets.all fun t => admitted { win with runs := 10 } t == {}
#guard targets.all fun t => admitted { win with errorCount := 1 } t == {}
#guard targets.all fun t => admitted { win with digestsMatched := false } t == {}
#guard targets.all fun t => admitted { win with abGainPermille := 99 } t == {}
#guard targets.all fun t =>
  gpuCheckedAdmitted (benchmarkGate win).passed diff {} hw (sched t) == {}

/-! ## Compatibility: the existing bridge is unchanged -/

#guard (lowerGPU (vec 512) hw (.gpuGrid 64)).isSome
#guard (lowerGPU (vec 512) hw (.gpuGrid 3)).isNone
#guard checked sum {} (.gpuGrid 64) == .seq
#guard synthesize sum hw == .seq

/-! ## Import-closure audit -/

open Lean in
private def importClosure (env : Environment) (root : Name) : List Name := Id.run do
  let names := env.header.moduleNames
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut fuel := names.size * names.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if !seen.contains m then
        seen := seen.insert m
        if let some i := names.idxOf? m then
          todo := (env.header.moduleData[i]!.imports.toList.map (·.module)) ++ todo
  return seen.toList

open Lean in
private def repoPart (pfx : Name) (ms : List Name) : List Name := ms.filter pfx.isPrefixOf

open Lean in
run_cmd do
  let env ← getEnv
  let sem := `LeanNative.Semantics
  let prf := `LeanNative.Proofs
  -- The extraction path reaches neither `Semantics` nor `Proofs`.
  for root in [`LeanNative.Dataflow.Extract, `LeanNative.Dataflow.Schedule, `LeanNative.Dataflow.Lower] do
    let c := importClosure env root
    unless c.length > 1 && (repoPart sem c).isEmpty && (repoPart prf c).isEmpty do
      throwError "{root} reaches {repoPart sem c} {repoPart prf c}"
  -- The GPU bridge reaches exactly one `Semantics` module, through the Metal syntax.
  for root in [`LeanNative.Dataflow.Gpu, `LeanNative.Dataflow.GPUBridge, `LeanNative.GPU.DSL,
      `LeanNative.Metal.Syntax] do
    let c := importClosure env root
    unless repoPart sem c == [`LeanNative.Semantics.HeapAndPrim] && (repoPart prf c).isEmpty do
      throwError "{root} reaches {repoPart sem c} {repoPart prf c}"
  let direct (m : Name) : List Name := match env.header.moduleNames.idxOf? m with
    | some i => env.header.moduleData[i]!.imports.toList.map (·.module)
    | none => []
  unless (direct `LeanNative.Dataflow.Gpu).filter (· != `Init) == [`LeanNative.Dataflow.GPUBridge] do
    throwError "unexpected imports of Dataflow.Gpu: {direct `LeanNative.Dataflow.Gpu}"
  unless (direct `LeanNative.Dataflow.GPUBridge).contains `LeanNative.GPU.DSL &&
      (direct `LeanNative.GPU.DSL).contains `LeanNative.Metal.Syntax &&
      (direct `LeanNative.Metal.Syntax).contains `LeanNative.Semantics.HeapAndPrim do
    throwError "the recorded GPUBridge to HeapAndPrim path changed"

/-! ## Axiom lock -/

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``kernelDepsRef, ``spirvAxpySummary, ``spirvVecAddSummary, ``validateKernelEmit,
      ``admitGpuSound, ``lowerGPUCheckedSound, ``lowerGPUCheckedMetal, ``i32WrapNat,
      ``iotaLaunchRef, ``autoVectorSound, ``gpuScheduleSound, ``gpuCheckedCases,
      ``gpuCheckedSound, ``emitGpuRejected, ``emitGpuSound, ``unprofitableRejected,
      ``illegalHostRejected, ``illegalGridRejected, ``noEvidenceRejected, ``unadmittedUnchanged,
      ``cudaSubMutantRejected, ``metalSubMutantRejected, ``spirvSubMutantRejected,
      ``amdgpuBadEntryMutantRejected, ``gridWellFormed, ``lowerGPUSound, ``templateCertified,
      ``validateKernelSound, ``depStageGpu, ``emitGpuMapStage, ``emitGpuCudaSingleBlock,
      ``proposeGpuAdmitted] do
    let axs ← collectAxioms thm
    unless axs.all allowed.contains do
      throwError "{thm} depends on {axs}"

end LeanNative.Tests.DataflowGpu
