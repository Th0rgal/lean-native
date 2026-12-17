import LeanNative.Dataflow.GPUBridge
import LeanNative.GPU.LaunchProofs

namespace LeanNative.Dataflow
open GPU GPU.DSL

theorem gridWellFormed (p : VectorPlan) (b : Nat) (hg : gridLegal p.n b) :
    wellFormedLaunch p.kernel (p.launch b) := by
  obtain ⟨hb, _, hn, hd⟩ := hg
  have eq := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
  have pos : p.n / b > 0 := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [show p.n / b = 0 by omega, Nat.zero_mul] at eq
    omega
  simp [wellFormedLaunch, VectorPlan.launch, LaunchDesc.totalLen, BufferBinding.disjoint, eq, pos]
  <;> omega

theorem lowerGPUSound (p : VectorPlan) (h : HardwareProfile) (s : Schedule)
    (k : GPUKernelDecl) (l : LaunchDesc) (ok : lowerGPU p h s = some (k,l)) :
    wellFormedLaunch k l ∧ gpuProfitable h p.n = true ∧
    evalCudaBackend k l p.alpha = launchRef k l p.alpha ∧
    evalMetalBackend k l p.alpha = launchRef k l p.alpha ∧
    evalSpirvBackend k l p.alpha = launchRef k l p.alpha ∧
    evalAmdgpuBackend k l p.alpha = launchRef k l p.alpha := by
  cases s <;> simp only [lowerGPU] at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i b hg
  split at ok <;> try contradiction
  rename_i checks
  simp only [Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl⟩ := ok
  simp only [validateArtifacts, Bool.and_eq_true, beq_iff_eq] at checks
  refine ⟨gridWellFormed p b hg, checks.1, checks.2.1.1, ?_, checks.2.1.2, checks.2.2⟩
  unfold VectorPlan.kernel
  cases p.op
  · exact evalMetalBackend_vecAdd_eq_ref _ _
  · exact evalMetalBackend_axpy_eq_ref _ _

end LeanNative.Dataflow
