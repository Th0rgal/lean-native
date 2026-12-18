import LeanNative.Dataflow.Gpu
import LeanNative.Proofs.Dataflow.GPUBridgeSoundness
import LeanNative.Proofs.Dataflow.ScheduleSoundness

/-!
# Soundness of the schedule-gated GPU path

## Scope of the `L2` claims

The pure-kernel `L2` theorems in this file cover exactly:

* host schedule legality of an accepted `GpuSchedule` (`gpuCheckedSound`, through `legalSound`);
* gate admission of an accepted GPU choice: legal grid, 32 bit element offsets, one block for
  the block local CUDA index, profitability and a validated artifact (`admitGpuSound`);
* production artifact binding: a validated artifact is the canonical production lowering of
  its target, and the emitted artifact is that lowering (`validateKernelSound`, `emitGpuMapStage`);
* template certification: the symbolic summary of each production template (CUDA PTX AST,
  Metal MSL AST, SPIR-V word stream, AMDGPU LLVM AST) is the dataflow dependency expression of
  the kernel (`templateCertified`), and that expression denotes `launchRef` (`kernelDepsRef`);
* correspondence of an accepted emission to the map stage of the plan: the dependency
  expression read off the emitted artifact, evaluated at every launch element and read back,
  gives `evalPlan` (`emitGpuMapStage`), for vectors of at most `2 ^ 30` elements;
* proposer admission: every GPU choice `proposeGpuSchedule` makes passes `admitGpu`, and a
  CUDA choice is a single block (`proposeGpuAdmitted`).

Outside `L2`, with no theorem here: that the symbolic summary reading of PTX, MSL, SPIR-V and
LLVM matches the vendor semantics of those languages (only Metal has a universal evaluator
theorem, `lowerGPUCheckedMetal`), the vendor compilers and validators that consume the
artifact (`ptxas`, `spirv-val`, the LLVM AMDGPU backend, the Metal compiler), host and device
buffer allocation and lifetime, H2D and D2H transfers, launch grid marshaling, driver calls
(`cuLaunchKernel`, `hipModuleLaunchKernel`, `vkCmdDispatch`, Metal command buffers), device
synchronization and physical execution. Those need `L1` differential or hardware receipts.
-/

namespace LeanNative.Dataflow
open GPU GPU.DSL

/-! ## The dependency graph denotes the launch reference -/

theorem kernelDepsRef (k : GPUKernelDecl) (l : LaunchDesc) (alpha o : Int) :
    launchRef k l alpha = (List.range l.out.len).map fun i =>
      (kernelDeps k.op).eval (l.a.contents (l.a.offset + i)) (l.b.contents (l.b.offset + i))
        o alpha := by
  unfold launchRef
  cases k.op
  · rfl
  · apply List.map_congr_left
    intro i _
    simp [kernelDeps, KExpr.mkAdd, KExpr.mkMul, KExpr.rank, KExpr.eval, axpyAt, Int.add_comm,
      Int.mul_comm]

/-! ## The production templates are certified and pass the agreement test -/

theorem spirvAxpySummary (alpha : Int) :
    summarizeSpirv alpha (lowerToSPVWords axpyKernel alpha) = some (kernelDeps .axpy) := by
  have run : spirvRun false (lowerToSPIRV axpyKernel alpha).instrs {} =
      some (kernelDeps .axpy, some (alphaWord alpha)) := by rfl
  have chk : SPIRV.checkSPIRVModule { lowerToSPIRV axpyKernel alpha with entryName := "" } =
      true := by rfl
  simp only [summarizeSpirv, dec_axpy, chk, run, beq_self_eq_true, ite_true]

theorem spirvVecAddSummary (alpha : Int) :
    summarizeSpirv alpha (lowerToSPVWords vecAddKernel alpha) = some (kernelDeps .vecAdd) := by
  have run : spirvRun false (lowerToSPIRV vecAddKernel).instrs {} =
      some (kernelDeps .vecAdd, none) := by decide +kernel
  have chk : SPIRV.checkSPIRVModule { lowerToSPIRV vecAddKernel with entryName := "" } =
      true := by decide +kernel
  have words : lowerToSPVWords vecAddKernel alpha = lowerToSPVWords vecAddKernel := rfl
  simp only [summarizeSpirv, words, dec_vecAdd, chk, run, ite_true]

/-- The symbolic summary of every production template is the dependency expression. -/
theorem templateCertified (t : GpuTarget) (v : VectorPlan) :
    summarizeArtifact v.kernel v.alpha (emitArtifact t v.kernel v.alpha) =
      some (kernelDeps v.kernel.op) := by
  unfold VectorPlan.kernel
  cases t <;> cases v.op <;>
    simp only [emitArtifact, summarizeArtifact, spirvAxpySummary, spirvVecAddSummary]
  all_goals decide +kernel

theorem validateKernelEmit (t : GpuTarget) (v : VectorPlan) :
    validateKernel v.kernel v.alpha (emitArtifact t v.kernel v.alpha) = true := by
  have tgt : (emitArtifact t v.kernel v.alpha).target = t := by cases t <;> rfl
  have sum := templateCertified t v
  simp only [validateKernel, tgt, beq_self_eq_true, Bool.true_and]
  cases t <;> simp_all [emitArtifact, summaryChecked, summarizeArtifact]

/-- A validated artifact is the production template of its target, so it carries the
certified dependency expression. -/
theorem validateKernelSound (v : VectorPlan) (art : GpuArtifact)
    (ok : validateKernel v.kernel v.alpha art = true) :
    art = emitArtifact art.target v.kernel v.alpha ∧
    summarizeArtifact v.kernel v.alpha art = some (kernelDeps v.kernel.op) := by
  simp only [validateKernel, Bool.and_eq_true, beq_iff_eq] at ok
  have sum := templateCertified art.target v
  rw [← ok.1] at sum
  exact ⟨ok.1, sum⟩

/-! ## Admission -/

theorem gpuProfitableStrict (h : HardwareProfile) (n : Nat) (ok : gpuProfitable h n = true) :
    ((n + h.gpuCores - 1) / h.gpuCores) * h.elemCostNs + h.spawnOverheadNs <
      n * h.elemCostNs := by
  simp only [gpuProfitable, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

theorem admitGpuSound (v : VectorPlan) (h : HardwareProfile) (c : GpuChoice)
    (ok : admitGpu v h c = true) :
    wellFormedLaunch v.kernel (v.launch c.block) ∧ gpuProfitable h v.n = true ∧ v.n ≤ 2 ^ 30 ∧
    (c.target = .cuda → (v.launch c.block).gridDim = 1) ∧
    summarizeArtifact v.kernel v.alpha (emitArtifact c.target v.kernel v.alpha) =
      some (kernelDeps v.kernel.op) := by
  simp only [admitGpu, gpuIndexLegal, validateKernel, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨hg, hn, hb⟩, hp⟩, _⟩ := ok
  refine ⟨gridWellFormed v c.block hg, hp, hn, ?_, templateCertified c.target v⟩
  intro ht
  rw [ht] at hb
  simpa [GpuTarget.blockLocalIndex, VectorPlan.launch] using hb

theorem lowerGPUCheckedSound (v : VectorPlan) (h : HardwareProfile) (c : GpuChoice)
    (e : GpuEmission) (ok : lowerGPUChecked v h c = some e) :
    e.kernel = v.kernel ∧ e.launch = v.launch c.block ∧ wellFormedLaunch e.kernel e.launch ∧
    e.artifact.target = c.target ∧ validateKernel e.kernel v.alpha e.artifact = true := by
  unfold lowerGPUChecked at ok
  split at ok <;> try contradiction
  rename_i adm
  obtain rfl := Option.some.inj ok
  have art : (emitArtifact c.target v.kernel v.alpha).target = c.target := by
    cases c.target <;> rfl
  exact ⟨rfl, rfl, (admitGpuSound v h c adm).1, art, validateKernelEmit c.target v⟩

/-- Metal is the only target whose evaluator has a universal theorem in the tree. -/
theorem lowerGPUCheckedMetal (v : VectorPlan) (b : Nat) :
    evalMetalBackend v.kernel (v.launch b) v.alpha = launchRef v.kernel (v.launch b) v.alpha := by
  unfold VectorPlan.kernel
  cases v.op
  · exact evalMetalBackend_vecAdd_eq_ref _ _
  · exact evalMetalBackend_axpy_eq_ref _ _

/-! ## Automatic lowering agrees with the plan semantics -/

theorem i32WrapNat (i : Nat) (hi : i < 2 ^ 30) : i32Wrap (Int.ofNat i + 0) = Int.ofNat i := by
  have hi' : (i : Int) < 1073741824 := by omega
  simp only [i32Wrap, Int.add_zero, Int32.toInt_ofInt, Int.ofNat_eq_natCast]
  have size : Int32.size = 2 ^ 32 := by decide
  rw [size, bmod32]
  split <;> omega

theorem iotaLaunchRef (n b : Nat) (hn : n ≤ 2 ^ 30) :
    launchRef vecAddKernel ((⟨.vecAdd, n, Int.ofNat, fun _ => 0, 1⟩ : VectorPlan).launch b) 1 =
      (List.range n).map Int.ofNat := by
  change (List.range n).map (vecAddAt _) = _
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  simp only [vecAddAt, VectorPlan.launch, Nat.zero_add]
  exact i32WrapNat i (by omega)

/-- Readback of an `i32` output vector as plan values. The D2H copy itself is external. -/
def hostVector (xs : List Int) : List UInt64 := xs.map fun x => UInt64.ofNat x.toNat

/-- Plan result when the map stage is taken from the launch reference of `v`. -/
def gpuStage (p : DataflowPlan) (v : VectorPlan) (block : Nat) : Result :=
  match p with
  | .rangeMap _ _ => .vector (hostVector (launchRef v.kernel (v.launch block) v.alpha))
  | .fusedMapReduce _ z _ op =>
    .scalar ((hostVector (launchRef v.kernel (v.launch block) v.alpha)).foldl op.eval z)
  | _ => evalPlan p

theorem autoVectorSound (p : DataflowPlan) (v : VectorPlan) (block : Nat)
    (auto : autoVector p = some v) (hn : v.n ≤ 2 ^ 30) : gpuStage p v block = evalPlan p := by
  have iota : ∀ n : Nat, hostVector ((List.range n).map Int.ofNat) =
      (List.range n).map (ScalarFn1.index.eval ∘ UInt64.ofNat) := by
    intro n
    simp [hostVector, List.map_map, Function.comp_def, ScalarFn1.eval]
  cases p <;> try contradiction
  · rename_i n f
    cases f <;> try contradiction
    obtain rfl := Option.some.inj auto
    simp only [gpuStage, evalPlan]
    rw [show (VectorPlan.kernel ⟨.vecAdd, n.toNat, Int.ofNat, fun _ => 0, 1⟩) = vecAddKernel from rfl,
      iotaLaunchRef _ _ hn, iota]
  · rename_i n z f op
    cases f <;> try contradiction
    obtain rfl := Option.some.inj auto
    simp only [gpuStage, evalPlan]
    rw [show (VectorPlan.kernel ⟨.vecAdd, n.toNat, Int.ofNat, fun _ => 0, 1⟩) = vecAddKernel from rfl,
      iotaLaunchRef _ _ hn, iota, MapReduceFusionLaw]

/-- Plan result when the map stage is read off a dependency expression at every launch element. -/
def depStage (p : DataflowPlan) (d : KExpr) (l : LaunchDesc) (alpha : Int) : Result :=
  match p with
  | .rangeMap _ _ => .vector (hostVector ((List.range l.out.len).map fun i =>
      d.eval (l.a.contents (l.a.offset + i)) (l.b.contents (l.b.offset + i)) 0 alpha))
  | .fusedMapReduce _ z _ op => .scalar ((hostVector ((List.range l.out.len).map fun i =>
      d.eval (l.a.contents (l.a.offset + i)) (l.b.contents (l.b.offset + i)) 0 alpha)).foldl
        op.eval z)
  | _ => evalPlan p

theorem depStageGpu (p : DataflowPlan) (v : VectorPlan) (block : Nat) :
    depStage p (kernelDeps v.kernel.op) (v.launch block) v.alpha = gpuStage p v block := by
  have r := kernelDepsRef v.kernel (v.launch block) v.alpha 0
  cases p <;> simp only [depStage, gpuStage, r]

/-! ## The gate -/

theorem gpuHostScheduleSupported (s : Schedule) :
    gpuHostSupported (gpuHostSchedule s) = true := by
  induction s <;> simp [gpuHostSchedule, gpuHostSupported, *]

theorem proposeGpuHostSupported (p : DataflowPlan) (h : HardwareProfile) (t : GpuTarget) :
    gpuHostSupported (proposeGpuSchedule p h t).host = true :=
  gpuHostScheduleSupported (proposeSchedule p h)

theorem gpuScheduleSound (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (c : GpuChoice) (legal : checkGpuScheduleLegal p facts h s = true)
    (gpu : s.gpu = some c) :
    execute p facts s.host = evalPlan p ∧
    ∃ v, autoVector p = some v ∧ admitGpu v h c = true ∧ gpuStage p v c.block = evalPlan p := by
  simp only [checkGpuScheduleLegal, gpu, Bool.and_eq_true] at legal
  refine ⟨legalSound p facts s.host legal.1.2, ?_⟩
  cases auto : autoVector p with
  | none => simp [auto] at legal
  | some v =>
    simp only [auto, Bool.and_eq_true] at legal
    exact ⟨v, rfl, legal.2.2, autoVectorSound p v c.block auto (admitGpuSound v h c legal.2.2).2.2.1⟩

theorem gpuCheckedCases (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) :
    (checkGpuScheduleLegal p facts h s = true ∧ gpuChecked p facts h s = s) ∨
    (checkGpuScheduleLegal p facts h s = false ∧ gpuChecked p facts h s = {}) := by
  change (_ ∧ ((if checkGpuScheduleLegal p facts h s then some s else none).getD {}) = s) ∨
    (_ ∧ ((if checkGpuScheduleLegal p facts h s then some s else none).getD {}) = {})
  cases checkGpuScheduleLegal p facts h s
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

theorem gpuCheckedSound (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) :
    execute p facts (gpuChecked p facts h s).host = evalPlan p ∧
    ∀ c, (gpuChecked p facts h s).gpu = some c →
      ∃ v, autoVector p = some v ∧ admitGpu v h c = true ∧ gpuStage p v c.block = evalPlan p := by
  rcases gpuCheckedCases p facts h s with ⟨legal, eq⟩ | ⟨_, eq⟩
  · rw [eq]
    constructor
    · have host : checkScheduleLegal p facts s.host = true := by
        simp only [checkGpuScheduleLegal, Bool.and_eq_true] at legal
        exact legal.1.2
      exact legalSound p facts s.host host
    · intro c gpu
      exact (gpuScheduleSound p facts h s c legal gpu).2
  · rw [eq]
    constructor
    · cases p <;> rfl
    · intro c gpu
      contradiction

/-! ## Rejected, unprofitable and unadmitted schedules emit no artifact -/

theorem emitGpuRejected (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (bad : checkGpuScheduleLegal p facts h s = false) :
    gpuChecked p facts h s = {} ∧ (emitGpu p facts h s).isNone = true := by
  rcases gpuCheckedCases p facts h s with ⟨legal, _⟩ | ⟨_, eq⟩
  · rw [bad] at legal
    contradiction
  · exact ⟨eq, by simp [emitGpu, eq]⟩

/-- Independent of whether a device choice was supplied. -/
theorem unsupportedGpuHostRejected (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : GpuSchedule) (bad : gpuHostSupported s.host = false) :
    checkGpuScheduleLegal p facts h s = false ∧ gpuChecked p facts h s = {} ∧
    (emitGpu p facts h s).isNone = true := by
  have reject : checkGpuScheduleLegal p facts h s = false := by
    simp [checkGpuScheduleLegal, bad]
  exact ⟨reject, emitGpuRejected p facts h s reject⟩

theorem vectorGpuHostRejected (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (gpu : Option GpuChoice) (k : Nat) :
    checkGpuScheduleLegal p facts h ⟨.gpuGrid k, gpu⟩ = false ∧
    checkGpuScheduleLegal p facts h ⟨.simd k, gpu⟩ = false :=
  ⟨(unsupportedGpuHostRejected p facts h ⟨.gpuGrid k, gpu⟩ rfl).1,
   (unsupportedGpuHostRejected p facts h ⟨.simd k, gpu⟩ rfl).1⟩

theorem emitGpuSound (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (e : GpuEmission) (ok : emitGpu p facts h s = some e) :
    checkGpuScheduleLegal p facts h s = true ∧ s.gpu = some e.choice ∧
    ∃ v, autoVector p = some v ∧ lowerGPUChecked v h e.choice = some e := by
  rcases gpuCheckedCases p facts h s with ⟨legal, eq⟩ | ⟨_, eq⟩
  · simp only [emitGpu, eq] at ok
    split at ok <;> try contradiction
    rename_i c v gpu auto
    obtain rfl := Option.some.inj ok
    have adm : admitGpu v h c = true := by
      simp only [checkGpuScheduleLegal, gpu, auto, Bool.and_eq_true] at legal
      exact legal.2.2
    exact ⟨legal, gpu, v, auto, by simp [lowerGPUChecked, adm]⟩
  · simp [emitGpu, eq] at ok

/-- Correspondence of the gate to the accepted map stage: an emitted artifact is the production
template, its own symbolic summary is the dependency expression of the plan's automatic
kernel, and that expression evaluated over the emitted launch gives the plan result. -/
theorem emitGpuMapStage (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (e : GpuEmission) (ok : emitGpu p facts h s = some e) :
    ∃ v d, autoVector p = some v ∧ e.kernel = v.kernel ∧ e.launch = v.launch e.choice.block ∧
      e.artifact = emitArtifact e.choice.target v.kernel v.alpha ∧
      validateKernel e.kernel v.alpha e.artifact = true ∧
      summarizeArtifact e.kernel v.alpha e.artifact = some d ∧
      depStage p d e.launch v.alpha = evalPlan p := by
  obtain ⟨_, _, v, auto, low⟩ := emitGpuSound p facts h s e ok
  have adm : admitGpu v h e.choice = true := by
    unfold lowerGPUChecked at low
    split at low <;> simp_all
  have art : e.artifact = emitArtifact e.choice.target v.kernel v.alpha := by
    unfold lowerGPUChecked at low
    simp only [adm, ite_true, Option.some.injEq] at low
    rw [← low]
  obtain ⟨hk, hl, _, _, hv⟩ := lowerGPUCheckedSound v h e.choice e low
  refine ⟨v, kernelDeps v.kernel.op, auto, hk, hl, art, hv, ?_, ?_⟩
  · rw [hk]
    exact (validateKernelSound v e.artifact (hk ▸ hv)).2
  · rw [hl, depStageGpu]
    exact autoVectorSound p v e.choice.block auto (admitGpuSound v h e.choice adm).2.2.1

/-- An emitted CUDA artifact runs as one block, so `%tid.x` is the element index. -/
theorem emitGpuCudaSingleBlock (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (e : GpuEmission) (ok : emitGpu p facts h s = some e)
    (cuda : e.choice.target = .cuda) : e.launch.gridDim = 1 := by
  obtain ⟨_, _, v, _, low⟩ := emitGpuSound p facts h s e ok
  have adm : admitGpu v h e.choice = true := by
    unfold lowerGPUChecked at low
    split at low <;> simp_all
  rw [(lowerGPUCheckedSound v h e.choice e low).2.1]
  exact (admitGpuSound v h e.choice adm).2.2.2.1 cuda

/-! ## The proposer only proposes admitted choices -/

theorem proposeGpuAdmitted (p : DataflowPlan) (h : HardwareProfile) (t : GpuTarget)
    (c : GpuChoice) (gpu : (proposeGpuSchedule p h t).gpu = some c) :
    ∃ v, autoVector p = some v ∧ c = ⟨t, gpuBlock t v.n⟩ ∧ admitGpu v h c = true ∧
      (t = .cuda → (v.launch c.block).gridDim = 1) := by
  unfold proposeGpuSchedule at gpu
  cases auto : autoVector p with
  | none => simp [auto] at gpu
  | some v =>
    simp only [auto] at gpu
    split at gpu
    · rename_i prop
      simp only [Option.some.injEq] at gpu
      subst gpu
      simp only [gpuProposable, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        Bool.not_eq_true'] at prop
      obtain ⟨⟨hp, hn⟩, hc⟩ := prop
      have big : v.n > 256 := by
        simp only [gpuProfitable, Bool.and_eq_true, decide_eq_true_eq] at hp
        exact hp.1.2
      have adm : admitGpu v h ⟨t, gpuBlock t v.n⟩ = true := by
        simp only [admitGpu, gpuIndexLegal, hp, validateKernelEmit, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq]
        cases t
        · simp only [GpuTarget.blockLocalIndex, gpuBlock, ite_true] at hc ⊢
          simp only [Bool.true_eq_false, false_or] at hc
          refine ⟨⟨by omega, hc, by omega, Nat.mod_self _⟩, hn, .inr (Nat.div_self (by omega))⟩
        all_goals
          simp only [GpuTarget.blockLocalIndex, gpuBlock, Bool.false_eq_true, ite_false]
          refine ⟨⟨Nat.gcd_pos_of_pos_right _ (by decide), Nat.gcd_le_right _ (by decide),
            by omega, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)⟩, hn, .inl trivial⟩
      refine ⟨v, rfl, rfl, adm, ?_⟩
      intro ht
      exact (admitGpuSound v h _ adm).2.2.2.1 ht
    · simp at gpu

theorem unprofitableRejected (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (c : GpuChoice) (v : VectorPlan) (gpu : s.gpu = some c)
    (auto : autoVector p = some v) (slow : gpuProfitable h v.n = false) :
    gpuChecked p facts h s = {} ∧ (emitGpu p facts h s).isNone = true := by
  apply emitGpuRejected
  simp [checkGpuScheduleLegal, gpu, auto, admitGpu, slow]

theorem illegalHostRejected (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (bad : checkScheduleLegal p facts s.host = false) :
    gpuChecked p facts h s = {} ∧ (emitGpu p facts h s).isNone = true := by
  apply emitGpuRejected
  simp [checkGpuScheduleLegal, bad]

theorem illegalGridRejected (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) (c : GpuChoice) (v : VectorPlan) (gpu : s.gpu = some c)
    (auto : autoVector p = some v) (bad : ¬ gridLegal v.n c.block) :
    gpuChecked p facts h s = {} ∧ (emitGpu p facts h s).isNone = true := by
  apply emitGpuRejected
  simp [checkGpuScheduleLegal, gpu, auto, admitGpu, bad]

theorem noEvidenceRejected (n z : UInt64) (f : ScalarFn1) (op : ReduceOp) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : GpuSchedule) (c : GpuChoice) (gpu : s.gpu = some c)
    (none : facts.lookup op = none) :
    gpuChecked (.fusedMapReduce n z f op) facts h s = {} ∧
    (emitGpu (.fusedMapReduce n z f op) facts h s).isNone = true := by
  apply emitGpuRejected
  cases auto : autoVector (.fusedMapReduce n z f op) <;>
    simp [checkGpuScheduleLegal, gpu, auto, gpuReduceLegal, none]

theorem unadmittedUnchanged (p : DataflowPlan) (facts : AlgebraicFacts) (h : HardwareProfile)
    (s : GpuSchedule) : gpuCheckedAdmitted false p facts h s = {} := rfl

/-! ## Mutated artifacts fail the agreement test -/

theorem cudaSubMutantRejected :
    validateKernel vecAddKernel 1 (.cuda cudaSubMutantKernel) = false := by
  decide +kernel

theorem metalSubMutantRejected :
    validateKernel vecAddKernel 1 (.metal metalSubMutantKernel) = false := by
  decide +kernel

theorem spirvSubMutantRejected :
    validateKernel vecAddKernel 1 (.spirv (SPIRV.encodeSPV spirvSubMutantModule)) = false := by
  decide +kernel

theorem amdgpuBadEntryMutantRejected :
    validateKernel vecAddKernel 1 (.amdgpu (amdgpuBadEntryMutant vecAddKernel)) = false := by
  decide +kernel

end LeanNative.Dataflow
