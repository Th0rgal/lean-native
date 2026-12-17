import LeanNative.GPU.Ref
import LeanNative.GPU.DSL
import LeanNative.SPIRV.Proofs

/-!
# `LeanNative.GPU.LaunchProofs` - Cross-backend launch agreement and launch-validity mutants

The unified `@[gpu_kernel]` DSL lowers one `GPUKernelDecl` to CUDA, Metal, SPIR-V and AMDGPU;
each lowered backend has an exact-integer evaluator (`LeanNative.GPU.DSL`). This module proves
cross-backend agreement with the host reference `launchRef` in two complementary strengths:

* **Parametric symbolic theorems** for the Metal artifact (`evalMetalBackend_vecAdd_eq_ref`,
  `evalMetalBackend_axpy_eq_ref`) hold for every `LaunchDesc` and every `alpha`, and the
  lowered SPIR-V word stream decodes back to the exact `lowerToSPIRV` module for both
  canonical kernels (`dec_vecAdd`, `dec_axpy`).
* **Kernel-certified concrete launches** (`vecAdd_crossBackend_agrees`,
  `axpy_i32_crossBackend_agrees`) show, by kernel reduction (`decide +kernel`), that the CUDA,
  Metal, SPIR-V and AMDGPU evaluators all equal `launchRef` on the closed canonical
  well-formed launches `vecAddLaunch` / `axpyLaunch`, whose heaps include negative `i32`
  inputs and a negative `alpha`.

It also refutes mutated artifacts (an `add`→`sub` artefact on CUDA/Metal/SPIR-V and a wrong
AMDGPU calling-convention tag) and aliased / out-of-bounds launch mutants that skip the
`wellFormedLaunch` disjointness and bounds side conditions.
-/

namespace LeanNative.GPU

open LeanNative.GPU.DSL LeanNative.SPIRV

/-! ## 1. Exact `i32` truncation round trip -/

/-- `Int.bmod` at the `i32` width, with the literal divisor/threshold exposed. -/
theorem bmod32 (x : Int) :
    x.bmod (2 ^ 32) =
      if x % 4294967296 < 2147483648 then x % 4294967296 else x % 4294967296 - 4294967296 := by
  unfold Int.bmod
  dsimp only
  have h1 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
  rw [h1]
  have h2 : (4294967296 + 1 : Int) / 2 = 2147483648 := by decide
  rw [h2]

/-- Encoding an exact `Int` into a 32-bit word and reading it back as signed `i32` is exactly
    `Int.bmod` at `2^32`. -/
theorem i32Signed_i32Bits_bmod (v : Int) : i32Signed (i32Bits v) = Int.bmod v (2 ^ 32) := by
  rw [bmod32]
  have hpowI : (2 ^ 32 : Int) = 4294967296 := by decide
  unfold i32Signed i32Bits
  have htoNat0 : (BitVec.ofInt 32 v).toNat = (v % (2 ^ 32 : Int)).toNat := BitVec.toNat_ofInt v
  have htoNat : (BitVec.ofInt 32 v).toNat = (v % 4294967296).toNat := by
    rw [htoNat0]; exact congrArg (fun x => x.toNat) (congrArg (fun m => v % m) hpowI)
  have hr0 : 0 ≤ v % (4294967296 : Int) := Int.emod_nonneg v (by decide)
  have hcast : Int.ofNat (BitVec.ofInt 32 v).toNat = v % 4294967296 := by
    rw [Int.ofNat_eq_natCast, htoNat]; exact Int.toNat_of_nonneg hr0
  rw [hcast, htoNat]
  by_cases h : v % (4294967296 : Int) < 2147483648
  · have hN : ((v % 4294967296).toNat) < 2 ^ 31 := by
      rw [show (2 ^ 31 : Nat) = 2147483648 from by decide]
      exact (Int.toNat_lt_toNat (by decide : (0 : Int) < 2147483648)).mpr h
    rw [ite_eq_left hN, ite_eq_left h]
  · have hN : ¬ ((v % 4294967296).toNat) < 2 ^ 31 := by
      rw [show (2 ^ 31 : Nat) = 2147483648 from by decide]
      exact fun hh => h ((Int.toNat_lt_toNat (by decide : (0 : Int) < 2147483648)).mp hh)
    rw [ite_eq_right hN, ite_eq_right h]
    simp only [hpowI]

/-- For an in-range `i32` (`-2^31 ≤ v < 2^31`), encoding and reading back is the identity. -/
theorem i32Signed_i32Bits (v : Int) (hlo : -(2 ^ 31) ≤ v) (hhi : v < 2 ^ 31) :
    i32Signed (i32Bits v) = v := by
  rw [i32Signed_i32Bits_bmod, bmod32]
  have h3 : v % 4294967296 = if 0 ≤ v then v else v + 4294967296 := by
    by_cases hv : 0 ≤ v
    · rw [ite_eq_left hv]; exact Int.emod_eq_of_lt hv (by omega)
    · rw [ite_eq_right hv]
      have h := Int.emod_nonneg v (by decide : (4294967296 : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos v (by decide : (0 : Int) < 4294967296)
      omega
  rw [h3]
  by_cases hv : 0 ≤ v
  · rw [ite_eq_left hv, ite_eq_left (by omega : v < 2147483648)]
  · rw [ite_eq_right hv, ite_eq_right (by omega : ¬ v + 4294967296 < 2147483648)]
    omega

/-! ## 2. SPIR-V decode round trip of the lowered word stream -/

/-- Decoding the encoded SPIR-V header from its concatenation with any suffix returns the
    header and the suffix unchanged. -/
theorem decodeHeader_append (h : SPIRVHeader) (rest : List UInt32) (hb : h.bound < 2 ^ 32) :
    decodeHeader (encodeHeader h ++ rest) = some (h, rest) := by
  unfold decodeHeader encodeHeader
  have hbn : (UInt32.ofNat h.bound).toNat = h.bound := UInt32.toNat_ofNat_of_lt hb
  simp [hbn]

/-- Decoding the encoded form of a module whose instructions decode cleanly returns its
    header, instructions and the empty entry-point-name field. -/
theorem decodeSPV_roundtrip (m : SPIRVModule)
    (hb : m.header.bound < 2 ^ 32)
    (hdec : ∀ i ∈ m.instrs, i.words.length + 1 < 2 ^ 16 ∧ i.op.word.toNat < 2 ^ 16 ∧
      SPIRVOpcode.ofWord? i.op.word = some i.op) :
    decodeSPV (encodeSPV m) = some { header := m.header, entryName := "", instrs := m.instrs } := by
  unfold decodeSPV encodeSPV
  show (match decodeHeader (encodeHeader m.header ++ encodeInstrs m.instrs).toArray.toList with
    | none => none
    | some (h, rest) =>
      match decodeInstrsAll rest with
      | none => none
      | some is => some (SPIRVModule.mk h "" is)) = _
  rw [List.toList_toArray]
  rw [decodeHeader_append m.header (encodeInstrs m.instrs) hb]
  dsimp only
  have hr : decodeInstrsAll (encodeInstrs m.instrs) = some m.instrs :=
    decodeInstrsAll_encodeInstrs m.instrs (fun i hi => by
      exact decodeInstr_encodeInstr i (hdec i hi).1 (hdec i hi).2.1 (hdec i hi).2.2)
  rw [hr]

/-- Decoding the lowered `.spv` word stream of a kernel returns the lowered module. -/
theorem decodeSPV_lower (k : GPUKernelDecl) (alpha : Int)
    (hbound : (lowerToSPIRV k alpha).header.bound < 2 ^ 32)
    (hdec : ∀ i ∈ (lowerToSPIRV k alpha).instrs, i.words.length + 1 < 2 ^ 16 ∧
      i.op.word.toNat < 2 ^ 16 ∧ SPIRVOpcode.ofWord? i.op.word = some i.op) :
    decodeSPV (lowerToSPVWords k alpha) =
      some { header := (lowerToSPIRV k alpha).header, entryName := "", instrs := (lowerToSPIRV k alpha).instrs } := by
  exact decodeSPV_roundtrip (lowerToSPIRV k alpha) hbound hdec

theorem lowerToSPIRV_vecAdd_checked : checkSPIRVModule (lowerToSPIRV vecAddKernel) = true := by
  decide +kernel

theorem lowerToSPIRV_axpy_checked (alpha : Int) :
    checkSPIRVModule (lowerToSPIRV axpyKernel alpha) = true := by
  rfl

theorem dec_vecAdd :
    decodeSPV (lowerToSPVWords vecAddKernel) =
      some { lowerToSPIRV vecAddKernel with entryName := "" } := by
  decide +kernel

theorem dec_axpy (alpha : Int) :
    decodeSPV (lowerToSPVWords axpyKernel alpha) =
      some { lowerToSPIRV axpyKernel alpha with entryName := "" } := by
  apply decodeSPV_lower axpyKernel alpha (by exact Nat.lt_of_succ_le (by decide : 65 ≤ 2 ^ 32))
  simp [lowerToSPIRV, axpyKernel, spvVectorModule, computePrologue, instrConstant]
  repeat' apply And.intro
  all_goals decide +kernel

/-! ## 3. Parametric Metal agreement (all launches, all `alpha`) -/

theorem mapM_some_map {α β : Type} (f : α → β) (xs : List α) :
    xs.mapM (fun x => some (f x)) = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem mapM_eq_of_pointwise {α β : Type} (f g : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

set_option maxHeartbeats 8000000 in
theorem metal_vecAdd_idx (l : LaunchDesc) (alpha : Int) (idx : Nat) (h : idx < l.out.len) :
    (match mslRunList vecAddKernel l (lowerToMetal vecAddKernel).body
        (mslBindings (lowerToMetal vecAddKernel) alpha idx) (initialOut l) with
     | some (_, o) => match o[idx]? with | some v => some v | none => none
     | none => none) = some (vecAddAt l idx) := by
  simp only [mslBindings, lowerToMetal, vecAddKernel, mslRunList, mslStep, mslEvalExpr]
  simp only [mslBufOf, mslBind, mslLookup, initialOut]
  simp [List.lookup, h, vecAddAt]

set_option maxHeartbeats 8000000 in
theorem metal_axpy_idx (l : LaunchDesc) (alpha : Int) (idx : Nat) (h : idx < l.out.len) :
    (match mslRunList axpyKernel l (lowerToMetal axpyKernel).body
        (mslBindings (lowerToMetal axpyKernel) alpha idx) (initialOut l) with
     | some (_, o) => match o[idx]? with | some v => some v | none => none
     | none => none) = some (axpyAt l alpha idx) := by
  simp only [mslBindings, lowerToMetal, axpyKernel, mslRunList, mslStep, mslEvalExpr]
  simp only [mslBufOf, mslBind, mslLookup, initialOut]
  simp [List.lookup, h, axpyAt]

theorem evalMetalArtifact_vecAdd_eq (l : LaunchDesc) (alpha : Int) :
    evalMetalArtifact vecAddKernel l alpha = some (launchRef vecAddKernel l alpha) := by
  unfold evalMetalArtifact launchRef indices
  dsimp only
  rw [mapM_eq_of_pointwise _ (fun idx => some (vecAddAt l idx))]
  · rw [mapM_some_map]; rfl
  · intro idx hidx
    simp only [List.mem_range] at hidx
    exact metal_vecAdd_idx l alpha idx hidx

theorem evalMetalArtifact_axpy_eq (l : LaunchDesc) (alpha : Int) :
    evalMetalArtifact axpyKernel l alpha = some (launchRef axpyKernel l alpha) := by
  unfold evalMetalArtifact launchRef indices
  dsimp only
  rw [mapM_eq_of_pointwise _ (fun idx => some (axpyAt l alpha idx))]
  · rw [mapM_some_map]; rfl
  · intro idx hidx
    simp only [List.mem_range] at hidx
    exact metal_axpy_idx l alpha idx hidx

theorem evalMetalBackend_vecAdd_eq_ref (l : LaunchDesc) (alpha : Int) :
    evalMetalBackend vecAddKernel l alpha = launchRef vecAddKernel l alpha := by
  unfold evalMetalBackend
  rw [evalMetalArtifact_vecAdd_eq l alpha]
  rfl

theorem evalMetalBackend_axpy_eq_ref (l : LaunchDesc) (alpha : Int) :
    evalMetalBackend axpyKernel l alpha = launchRef axpyKernel l alpha := by
  unfold evalMetalBackend
  rw [evalMetalArtifact_axpy_eq l alpha]
  rfl

/-! ## 4. Kernel-certified concrete canonical launches -/

/-- A two-element launch with negative `i32` inputs and `alpha = -3`. -/
def canonLaunch : LaunchDesc :=
  { gridDim := 1, blockDim := 2
  , a := { name := "a", offset := 0, len := 2,
           contents := fun i => match i with | 0 => 13 | 1 => -5 | _ => 0 }
  , b := { name := "b", offset := 2, len := 2,
           contents := fun i => match i with | 2 => 27 | 3 => -3 | _ => 0 }
  , out := { name := "out", offset := 4, len := 2, contents := fun _ => 0 } }

theorem canonLaunch_wellFormed : wellFormedLaunch vecAddKernel canonLaunch := by
  unfold wellFormedLaunch BufferBinding.disjoint canonLaunch
  decide

theorem canonLaunch_wellFormed_axpy : wellFormedLaunch axpyKernel canonLaunch :=
  canonLaunch_wellFormed

/-- Exercise both multiplication overflow and addition across the signed boundary. -/
def overflowLaunch : LaunchDesc :=
  { canonLaunch with
    a := { canonLaunch.a with contents := fun i => if i == 0 then 2147483647 else 1073741824 }
    b := { canonLaunch.b with contents := fun i => if i == 2 then 1 else -1 } }

set_option maxHeartbeats 8000000 in
theorem overflowLaunch_agrees :
    launchRef vecAddKernel overflowLaunch 2 = [-2147483648, 1073741823] ∧
    launchRef axpyKernel overflowLaunch 2 = [-1, 2147483647] ∧
    evalCudaBackend axpyKernel overflowLaunch 2 = [-1, 2147483647] ∧
    evalMetalBackend axpyKernel overflowLaunch 2 = [-1, 2147483647] ∧
    evalSpirvBackend axpyKernel overflowLaunch 2 = [-1, 2147483647] ∧
    evalAmdgpuBackend axpyKernel overflowLaunch 2 = [-1, 2147483647] := by
  decide +kernel

theorem metalMissingParam_rejected :
    let m := lowerToMetal axpyKernel
    mslRunList axpyKernel canonLaunch m.body
      (mslBindings { m with params := m.params.take 4 } (-3) 0) (initialOut canonLaunch) = none ∧
    mslRunList axpyKernel canonLaunch m.body
      (mslBindings { m with params := m.params.filter (·.name != "idx") } (-3) 0)
      (initialOut canonLaunch) = none := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_launchRef_vecAdd :
    launchRef vecAddKernel canonLaunch (-3) = [40, -8] := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_launchRef_axpy :
    launchRef axpyKernel canonLaunch (-3) = [-12, 12] := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_cuda_vecAdd : evalCudaBackend vecAddKernel canonLaunch (-3) = [40, -8] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_metal_vecAdd : evalMetalBackend vecAddKernel canonLaunch (-3) = [40, -8] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_spirv_vecAdd : evalSpirvBackend vecAddKernel canonLaunch (-3) = [40, -8] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_amdgpu_vecAdd : evalAmdgpuBackend vecAddKernel canonLaunch (-3) = [40, -8] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_cuda_axpy : evalCudaBackend axpyKernel canonLaunch (-3) = [-12, 12] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_metal_axpy : evalMetalBackend axpyKernel canonLaunch (-3) = [-12, 12] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_spirv_axpy : evalSpirvBackend axpyKernel canonLaunch (-3) = [-12, 12] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem canonLaunch_amdgpu_axpy : evalAmdgpuBackend axpyKernel canonLaunch (-3) = [-12, 12] := by
  decide +kernel

/-- All four backends agree with the host reference for the canonical `i32` vector-add kernel
    on the closed well-formed launch `canonLaunch` (which exercises negative `i32` lanes). -/
theorem vecAdd_crossBackend_agrees :
    wellFormedLaunch vecAddKernel canonLaunch ∧
    evalCudaBackend vecAddKernel canonLaunch (-3) = launchRef vecAddKernel canonLaunch (-3) ∧
    evalMetalBackend vecAddKernel canonLaunch (-3) = launchRef vecAddKernel canonLaunch (-3) ∧
    evalSpirvBackend vecAddKernel canonLaunch (-3) = launchRef vecAddKernel canonLaunch (-3) ∧
    evalAmdgpuBackend vecAddKernel canonLaunch (-3) = launchRef vecAddKernel canonLaunch (-3) := by
  exact ⟨canonLaunch_wellFormed,
    by rw [canonLaunch_launchRef_vecAdd]; exact canonLaunch_cuda_vecAdd,
    by rw [canonLaunch_launchRef_vecAdd]; exact canonLaunch_metal_vecAdd,
    by rw [canonLaunch_launchRef_vecAdd]; exact canonLaunch_spirv_vecAdd,
    by rw [canonLaunch_launchRef_vecAdd]; exact canonLaunch_amdgpu_vecAdd⟩

/-- All four backends agree with the host reference for the canonical `i32` axpy kernel on the
    closed well-formed launch `canonLaunch` with `alpha = -3` (negative `alpha` and inputs). -/
theorem axpy_i32_crossBackend_agrees :
    wellFormedLaunch axpyKernel canonLaunch ∧
    evalCudaBackend axpyKernel canonLaunch (-3) = launchRef axpyKernel canonLaunch (-3) ∧
    evalMetalBackend axpyKernel canonLaunch (-3) = launchRef axpyKernel canonLaunch (-3) ∧
    evalSpirvBackend axpyKernel canonLaunch (-3) = launchRef axpyKernel canonLaunch (-3) ∧
    evalAmdgpuBackend axpyKernel canonLaunch (-3) = launchRef axpyKernel canonLaunch (-3) := by
  exact ⟨canonLaunch_wellFormed_axpy,
    by rw [canonLaunch_launchRef_axpy]; exact canonLaunch_cuda_axpy,
    by rw [canonLaunch_launchRef_axpy]; exact canonLaunch_metal_axpy,
    by rw [canonLaunch_launchRef_axpy]; exact canonLaunch_spirv_axpy,
    by rw [canonLaunch_launchRef_axpy]; exact canonLaunch_amdgpu_axpy⟩

/-! ## 5. Mutated artifacts refuted -/

/-- The CUDA `add`→`sub` mutant: the vecAdd PTX body with the `i32` add replaced by a sub. -/
def cudaSubMutantKernel : LeanNative.CUDA.PTXKernel :=
  { lowerToCUDA vecAddKernel with
    body := (lowerToCUDA vecAddKernel).body.map fun s => match s with
      | .instr g (.add .rn .s32 d a b) => .instr g (.sub .s32 d a b)
      | s => s }

def evalCudaSubMutant (k : LeanNative.CUDA.PTXKernel) (l : LaunchDesc) (alpha : Int) :
    Option (List Int) :=
  match LeanNative.CUDA.evalPTXKernel (l.out.len * k.body.length + 16) k { x := 1, y := 1, z := 1 }
      { x := l.out.len, y := 1, z := 1 } (cudaGlobalMemory l) (cudaParams vecAddKernel l alpha) with
  | .ok m => (indices l).mapM fun i => cudaReadOut l m i
  | _ => none

/-- The CUDA `sub` mutant computes `b - a` (`[14, 2]`) instead of the reference `a + b`
    (`[40, -8]`) on the canonical launch. -/
theorem cudaSubMutant_disagrees :
    evalCudaSubMutant cudaSubMutantKernel canonLaunch (-3) = some [14, 2] ∧
    evalCudaSubMutant cudaSubMutantKernel canonLaunch (-3) ≠
      evalCudaArtifact vecAddKernel canonLaunch (-3) := by
  have h1 : evalCudaSubMutant cudaSubMutantKernel canonLaunch (-3) = some [14, 2] := by
    unfold evalCudaSubMutant cudaSubMutantKernel; decide +kernel
  have h2 : evalCudaArtifact vecAddKernel canonLaunch (-3) = some [40, -8] := by decide +kernel
  exact ⟨h1, by rw [h1, h2]; decide⟩

/-- The Metal `add`→`sub` mutant: the vecAdd MSL body with the `int` add replaced by a sub. -/
def metalSubMutantKernel : LeanNative.Metal.MSLKernelDecl :=
  { lowerToMetal vecAddKernel with
    body := (lowerToMetal vecAddKernel).body.map fun s => match s with
      | .varDecl .int "vo" (.add x y) => .varDecl .int "vo" (.sub x y)
      | s => s }

def evalMetalSubMutant (k : GPUKernelDecl) (body : List LeanNative.Metal.MSLStmt) (l : LaunchDesc)
    (alpha : Int) : Option (List Int) :=
  let runIdx (idx : Nat) : Option Int :=
    match mslRunList k l body (mslBindings (lowerToMetal k) alpha idx) (initialOut l) with
    | some (_, o) => match o[idx]? with | some v => some v | none => none
    | none => none
  (indices l).mapM runIdx

theorem metalSubMutant_disagrees :
    evalMetalSubMutant vecAddKernel metalSubMutantKernel.body canonLaunch (-3) = some [-14, -2] ∧
    evalMetalSubMutant vecAddKernel metalSubMutantKernel.body canonLaunch (-3) ≠
      evalMetalArtifact vecAddKernel canonLaunch (-3) := by
  have h1 : evalMetalSubMutant vecAddKernel metalSubMutantKernel.body canonLaunch (-3) =
      some [-14, -2] := by
    unfold evalMetalSubMutant metalSubMutantKernel; decide +kernel
  have h2 : evalMetalArtifact vecAddKernel canonLaunch (-3) = some [40, -8] := by decide +kernel
  exact ⟨h1, by rw [h1, h2]; decide⟩

/-- The SPIR-V `OpIAdd`→`OpISub` mutant: the lowered vecAdd module with the add replaced. -/
def spirvSubMutantModule : SPIRVModule :=
  { lowerToSPIRV vecAddKernel with
    instrs := (lowerToSPIRV vecAddKernel).instrs.map fun i =>
      if i.op == .opIAdd then instrISub 1 19 17 18 else i }

def evalSpirvSubMutant (l : LaunchDesc) : Option (List Int) :=
  match evalSPIRVKernel spirvSubMutantModule (spirvLaunchOfKernel l) with
  | .ok buf =>
    (indices l).mapM fun i => do
      let w ← buf.readU32Slot? (l.out.offset + i)
      some (i32Signed (BitVec.ofNat 32 w.toNat))
  | .error _ => none

theorem spirvSubMutant_disagrees :
    evalSpirvSubMutant canonLaunch = some [-14, -2] ∧
    evalSpirvSubMutant canonLaunch ≠ evalSpirvArtifact vecAddKernel canonLaunch (-3) := by
  have h1 : evalSpirvSubMutant canonLaunch = some [-14, -2] := by
    unfold evalSpirvSubMutant spirvSubMutantModule; decide +kernel
  have h2 : evalSpirvArtifact vecAddKernel canonLaunch (-3) = some [40, -8] := by decide +kernel
  exact ⟨h1, by rw [h1, h2]; decide⟩

/-- Mutate only the actual LLVM entry symbol, preserving its signature and body. -/
def amdgpuBadEntryMutant (k : GPUKernelDecl) : LeanNative.Backend.LLVMAst.LLVMFn :=
  { lowerToAMDGPU k with name := "host_entry" }

theorem amdgpuBadEntryMutant_rejected :
    isAmdgpuKernel vecAddKernel (amdgpuBadEntryMutant vecAddKernel) = false ∧
    isAmdgpuKernel vecAddKernel (lowerToAMDGPU vecAddKernel) = true := by
  decide +kernel

/-! ## 6. The aliased / out-of-bounds launch mutant -/

/-- A launch descriptor whose `out` binding aliases `a` (same offset and length). -/
def aliasedOutLaunch (a b : BufferBinding) : LaunchDesc :=
  { gridDim := 1, blockDim := a.len, a := a, b := b, out := a }

/-- A concrete aliased launch is not well-formed: `out` is `a` with offset `0` and length `4`,
    so the disjointness conjunct `l.a.disjoint l.out` is `4 ≤ 0 ∨ 4 ≤ 0`, false. -/
theorem aliasedOutLaunch_not_wellFormed :
    ¬ wellFormedLaunch vecAddKernel
      (aliasedOutLaunch ⟨"a", 0, 4, fun _ => 0⟩ ⟨"b", 4, 4, fun _ => 0⟩) := by
  intro h
  unfold wellFormedLaunch at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hAOut, _⟩
  unfold BufferBinding.disjoint at hAOut
  simp only [aliasedOutLaunch] at hAOut
  omega

def shapeMismatchLaunch : LaunchDesc :=
  { gridDim := 2, blockDim := 4,
        a := ⟨"a", 0, 4, fun _ => 0⟩, b := ⟨"b", 4, 4, fun _ => 0⟩,
        out := ⟨"out", 8, 4, fun _ => 0⟩ }

/-- A shape mismatch mutant: `gridDim * blockDim` does not equal `out.len`
    (`2 * 4 ≠ 4`), so the launch is not well-formed. -/
theorem oobLaunch_not_wellFormed :
    ¬ wellFormedLaunch vecAddKernel
      shapeMismatchLaunch := by
  intro h
  unfold wellFormedLaunch shapeMismatchLaunch at h
  rcases h with ⟨_, _, hlen, _⟩
  exact absurd hlen (by decide)

/-- The aliased launch mutant's rejection condition: `wellFormedLaunch` fails whenever the
    `out` and `a` intervals overlap. -/
theorem aliased_launch_rejected (k : GPUKernelDecl) (l : LaunchDesc)
    (h : ¬ l.a.disjoint l.out) : ¬ wellFormedLaunch k l := by
  intro hw
  unfold wellFormedLaunch at hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, hAOut, _⟩
  exact h hAOut

/-- The out-of-bounds launch mutant's rejection condition: `wellFormedLaunch` fails whenever the
    grid/block product does not cover `out.len`. -/
theorem oob_launch_rejected (k : GPUKernelDecl) (l : LaunchDesc)
    (h : l.gridDim * l.blockDim ≠ l.out.len) : ¬ wellFormedLaunch k l := by
  intro hw
  unfold wellFormedLaunch at hw
  rcases hw with ⟨_, _, hlen, _⟩
  exact h hlen

end LeanNative.GPU
