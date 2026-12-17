import LeanNative.AMDGPU.AMDGCNMachine
import LeanNative.AMDGPU.HsacoFixtures
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs

/-! Closed translation validation for two LLVM-emitted AMDHSA objects. The host
    supplies the same input buffers to the parsed kernel and the wavefront. -/
namespace LeanNative.AMDGPU.HsacoTV

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.AMDGPU.HsacoElf LeanNative.AMDGPU.AMDGCNMachine LeanNative.AMDGPU.HsacoFixtures

def hostDynamicLdsBytes : Nat := 64

/-- Both fixtures enable the kernarg pointer (bit 3). Only wave32 gfx1036 enables
    the preceding four private-buffer SGPRs (bit 0) and wave32 mode (bit 10). -/
def kernelLaunch (spec : TargetSpec) (bytes : List UInt8) (name : String) (lanes : Nat) :
    Option (WaveConfig × List UInt8) := do
  let h ← decodeHsaco spec bytes
  let [f] := h.functions.filter (·.name == name) | none
  let [kd] := h.descriptors.filter (·.name == name ++ ".kd") | none
  let desc ← parseKernelDesc h.rodata kd.value
  let props := desc.kernelCodeProperties
  guard ((spec == gfx1036Spec && props == 0x409) || (spec == gfx942Spec && props == 0x008))
  guard ((name == "vec_add_i32" && desc.kernargSize == 28) ||
         (name == "lds_barrier_i32" && desc.kernargSize == 16))
  let kernargSgpr := if props &&& 1 == 1 then 4 else 0
  let ldsBytes := Nat.max desc.groupSegmentFixedSize hostDynamicLdsBytes
  let arch := if spec == gfx1036Spec then "rdna2" else "cdna3"
  return ({ arch, workgroupSize := lanes, ldsSize := ldsBytes, kernargSgpr }, (h.text.drop f.value).take f.size)

def runHsaco (spec : TargetSpec) (bytes : List UInt8) (name : String) (lanes : Nat)
    (fill : ByteMem → ByteMem) : WaveOutcome :=
  match kernelLaunch spec bytes name lanes with
  | none => .fault "hsaco"
  | some (cfg, text) => runAMDGCNWavefront cfg text fill 16

def readWords (m : ByteMem) (base count : Nat) : Option (List Nat) :=
  (List.range count).mapM fun i =>
    (m.loadInt? (BitVec.ofNat 64 (base + 4*i)) .i32).map BitVec.toNat

def writeWords (base : Nat) : List Nat → ByteMem → ByteMem
  | [], m => m
  | v :: vs, m => writeWords (base + 4) vs (m.storeInt (BitVec.ofNat 64 base) .i32 (BitVec.ofNat 32 v))

def inputA := [1, 2, 3, 4]
def inputB := [10, 20, 30, 40]

def waveOutput (base count : Nat) : WaveOutcome → Option (List Nat)
  | .done m _ lanes => if lanes.length == count && lanes.all (·.ended) then readWords m base count else none
  | _ => none

def vectorOutput (spec : TargetSpec) (bytes : List UInt8) :=
  waveOutput 4224 4 (runHsaco spec bytes "vec_add_i32" 4 (writeWords 4096 inputA ∘ writeWords 4160 inputB))

def reversalOutput (spec : TargetSpec) (bytes : List UInt8) :=
  waveOutput 4160 16 (runHsaco spec bytes "lds_barrier_i32" 16
    (writeWords 4096 ((List.range 16).map (100 + ·))))

def vecAddFn : LLVMFn :=
  { name := "vec_add_i32", retTy := .void, cc := .amdgpu_kernel
    params := [{name := "a", ty := .ptr 1}, {name := "b", ty := .ptr 1},
               {name := "c", ty := .ptr 1}, {name := "n", ty := .int .i32}]
    blocks := [{ label := "entry", term := .ret none, body := [
      .call (some "tid") (.int .i32) "llvm.amdgcn.workitem.id.x" [] .ccc none [],
      .zext "tid64" .i32 (.reg "tid") .i64,
      .getelementptr "pa" false (.int .i32) (.reg "a") [(.i64, .reg "tid64")] 1,
      .getelementptr "pb" false (.int .i32) (.reg "b") [(.i64, .reg "tid64")] 1,
      .getelementptr "pc" false (.int .i32) (.reg "c") [(.i64, .reg "tid64")] 1,
      .load "va" false (.int .i32) (.reg "pa") 4 1,
      .load "vb" false (.int .i32) (.reg "pb") 4 1,
      .add "s" .none .i32 (.reg "va") (.reg "vb"),
      .store false (.int .i32) (.reg "s") (.reg "pc") 4 1] }] }

def source : LLVMModule :=
  { dataLayout := "", triple := "amdgcn-amd-amdhsa", globals := [], externs := [], fns := [vecAddFn] }

theorem parsed_source : parseModule (PP.ppModule source) = some source := by
  apply ppModule_roundtrip
  simp [WellFormed, source, vecAddFn, WellFormedFn, WellFormedParam, WellFormedBlock,
    WellFormedTerm, WellFormedInstr, WellFormedOp, WellFormedRawOp, KnownCallExtAttrs]
  unfold ValidHeaderStr ValidIdent ValidAlign
  repeat' apply And.intro
  all_goals decide +kernel

def buffer (name : String) (vs : List Nat) : LLVMGlobal :=
  { name, ty := .array 16 (.int .i32), linkage := .internal
    init := some (.constAgg ((vs ++ List.replicate (16 - vs.length) 0).map fun x =>
      .constInt .i32 (BitVec.ofNat 32 x))) }

def llvmOutput (mod? : Option LLVMModule) : Option (List Nat) := do
  let m ← mod?
  let fn ← m.fns.find? (fun f => f.name == "vec_add_i32" && f.cc == .amdgpu_kernel)
  let host := { m with globals := [buffer "A" inputA, buffer "B" inputB, buffer "C" []] }
  let args := fun (_ : Nat) => [LLVMVal.ptr 4096, .ptr 4160, .ptr 4224, .bits .i32 16#32]
  match execWorkgroupFn host fn ⟨4, 0⟩ 0 64 16 args 2 with
  | .done mem _ _ => readWords mem 4224 4
  | _ => none

theorem llvm_vec_add_i32 : llvmOutput (parseModule (PP.ppModule source)) = some [11,22,33,44] := by
  rw [parsed_source]
  decide +kernel

theorem hsaco_vec_add_gfx1036 : vectorOutput gfx1036Spec objGfx1036 = some [11,22,33,44] := by
  decide +kernel

theorem hsaco_vec_add_gfx942 : vectorOutput gfx942Spec objGfx942 = some [11,22,33,44] := by
  decide +kernel

theorem hsaco_vec_add_matches_llvm :
    vectorOutput gfx1036Spec objGfx1036 = llvmOutput (parseModule (PP.ppModule source)) ∧
    vectorOutput gfx942Spec objGfx942 = llvmOutput (parseModule (PP.ppModule source)) :=
  ⟨hsaco_vec_add_gfx1036.trans llvm_vec_add_i32.symm, hsaco_vec_add_gfx942.trans llvm_vec_add_i32.symm⟩

theorem hsaco_lds_barrier_gfx1036 :
    reversalOutput gfx1036Spec objGfx1036 = some ((List.range 16).map (115 - ·)) := by decide +kernel

theorem hsaco_lds_barrier_gfx942 :
    reversalOutput gfx942Spec objGfx942 = some ((List.range 16).map (115 - ·)) := by decide +kernel

def badEMachine := objGfx1036.set 18 0

theorem hsaco_bad_emachine_refuted : (decodeHsaco gfx1036Spec badEMachine).isNone = true ∧
    (decodeHsaco gfx942Spec objGfx1036).isNone = true ∧
    (decodeHsaco gfx1036Spec objGfx942).isNone = true := by decide +kernel

/-- Replace V_ADD by V_SUB in the executable section. -/
theorem hsaco_mutated_opcode_refuted :
    vectorOutput gfx1036Spec (objGfx1036.set 307 0x4c) = some [4294967287,4294967278,4294967269,4294967260] ∧
    vectorOutput gfx1036Spec (objGfx1036.set 307 0x4c) ≠ llvmOutput (parseModule (PP.ppModule source)) := by
  rw [llvm_vec_add_i32]
  decide +kernel

/-- Redirect the output pointer load from C to B. The C buffer remains unwritten. -/
theorem hsaco_corrupted_offset_refuted :
    vectorOutput gfx942Spec (objGfx942.set 268 8) ≠ llvmOutput (parseModule (PP.ppModule source)) := by
  rw [llvm_vec_add_i32]
  decide +kernel

/-- Clear the VGPR selector: `v_add_nc_u32 v1, s1, v2` reads the high word of A. -/
theorem hsaco_sgpr_operand_mutant_refuted :
    vectorOutput gfx1036Spec (objGfx1036.set 305 0x04) ≠ llvmOutput (parseModule (PP.ppModule source)) := by
  rw [llvm_vec_add_i32]
  decide +kernel

/-- Displace the DS write by 16 bytes, past the end of LDS for the last four lanes. -/
theorem hsaco_corrupted_ds_offset_refuted :
    reversalOutput gfx1036Spec (objGfx1036.set 548 16) ≠ some ((List.range 16).map (115 - ·)) := by
  decide +kernel

/-- The CDNA3 DS write starts at 548. Set ACC (bit 25) in its low DWORD. -/
theorem hsaco_cdna3_acc_mutant_refuted :
    reversalOutput gfx942Spec (objGfx942.set 551 (objGfx942[551]! ||| 0x02)) = none := by
  decide +kernel

def barrierCount (bytes : List UInt8) : Option Nat := do
  let (cfg, text) ← kernelLaunch gfx1036Spec bytes "lds_barrier_i32" 16
  let prog ← decodeProgram cfg.arch text
  return prog.countP (fun e => e.2.1 == .sBarrier)

/-- Lockstep data can agree even without the fence, so check the decoded instruction count. -/
theorem hsaco_dropped_barrier_refuted : barrierCount objGfx1036 = some 1 ∧
    barrierCount (objGfx1036.set 558 0x80) = some 0 := by decide +kernel

end LeanNative.AMDGPU.HsacoTV
