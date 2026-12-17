import LeanNative.Dataflow.Schedule
import LeanNative.GPU.DSL

namespace LeanNative.Dataflow
open GPU GPU.DSL

/-- Signed i32 vector plans have two input buffers, unlike scalar UInt64 range plans. -/
structure VectorPlan where
  op : KernelOp
  n : Nat
  a : Nat → Int
  b : Nat → Int
  alpha : Int := 1

def VectorPlan.kernel (p : VectorPlan) := match p.op with
  | .vecAdd => vecAddKernel
  | .axpy => axpyKernel

def VectorPlan.launch (p : VectorPlan) (block : Nat) : LaunchDesc :=
  ⟨p.n / block, block, ⟨p.kernel.a.name, 0, p.n, p.a⟩,
    ⟨p.kernel.b.name, p.n, p.n, fun i => p.b (i - p.n)⟩,
    ⟨p.kernel.out.name, p.n + p.n, p.n, fun _ => 0⟩⟩

def gridLegal (n b : Nat) := 1 ≤ b ∧ b ≤ 1024 ∧ n > 0 ∧ n % b = 0
instance (n b : Nat) : Decidable (gridLegal n b) := by unfold gridLegal; infer_instance

def gpuProfitable (h : HardwareProfile) (n : Nat) : Bool :=
  h.gpuCores > 0 && n > 256 &&
    h.spawnOverheadNs + n * h.elemCostNs / h.gpuCores < n * h.elemCostNs

/-- Translation validation for backends without a universal artifact theorem. -/
def validateArtifacts (k : GPUKernelDecl) (l : LaunchDesc) (a : Int) : Bool :=
  let ref := launchRef k l a
  evalCudaBackend k l a == ref && evalSpirvBackend k l a == ref && evalAmdgpuBackend k l a == ref

def lowerGPU (p : VectorPlan) (h : HardwareProfile) : Schedule → Option (GPUKernelDecl × LaunchDesc)
  | .gpuGrid b =>
    if gridLegal p.n b then
      if gpuProfitable h p.n && validateArtifacts p.kernel (p.launch b) p.alpha then
        some (p.kernel, p.launch b)
      else none
    else none
  | _ => none

end LeanNative.Dataflow
