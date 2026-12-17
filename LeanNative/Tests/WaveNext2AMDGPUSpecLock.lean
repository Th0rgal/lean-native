import LeanNativeAMDGPU

namespace LeanNative.Tests.WaveNext2AMDGPU
open LeanNative.AMDGPU.HsacoTV LeanNative.AMDGPU.HsacoElf LeanNative.AMDGPU.HsacoFixtures
open LeanNative.Backend.LLVMAst

example : llvmOutput (parseModule (PP.ppModule source)) = some [11,22,33,44] ∧
    vectorOutput gfx1036Spec objGfx1036 = llvmOutput (parseModule (PP.ppModule source)) ∧
    vectorOutput gfx942Spec objGfx942 = llvmOutput (parseModule (PP.ppModule source)) :=
  ⟨llvm_vec_add_i32, hsaco_vec_add_matches_llvm⟩

example : (decodeHsaco gfx1036Spec (objGfx1036.set 18 0)).isNone = true ∧
    vectorOutput gfx1036Spec (objGfx1036.set 307 0x4c) ≠ llvmOutput (parseModule (PP.ppModule source)) ∧
    vectorOutput gfx942Spec (objGfx942.set 268 8) ≠ llvmOutput (parseModule (PP.ppModule source)) ∧
    barrierCount objGfx1036 = some 1 ∧ barrierCount (objGfx1036.set 558 0x80) = some 0 :=
  ⟨hsaco_bad_emachine_refuted.1, hsaco_mutated_opcode_refuted.2,
   hsaco_corrupted_offset_refuted, hsaco_dropped_barrier_refuted⟩

example : vectorOutput gfx1036Spec (objGfx1036.set 305 0x04) ≠ llvmOutput (parseModule (PP.ppModule source)) ∧
    reversalOutput gfx1036Spec (objGfx1036.set 548 16) ≠ some ((List.range 16).map (115 - ·)) :=
  ⟨hsaco_sgpr_operand_mutant_refuted, hsaco_corrupted_ds_offset_refuted⟩

example : reversalOutput gfx942Spec (objGfx942.set 551 (objGfx942[551]! ||| 0x02)) = none :=
  hsaco_cdna3_acc_mutant_refuted

open LeanNative.AMDGPU.AMDGCNMachine in
example : decodeAt "rdna2" objGfx1036 548 = some (.dsWriteB32 1 2 0, 8) ∧
    decodeAt "cdna3" objGfx942 548 = some (.dsWriteB32 1 2 0, 8) ∧
    decodeAt "rdna2" objGfx942 548 = none ∧ decodeAt "cdna3" objGfx1036 548 = none ∧
    decodeAt "cdna3" (objGfx942.set 551 0xda) 548 = none := by decide +kernel

open LeanNative.AMDGPU.AMDGCNMachine in
example : decodeAt "rdna2" [2,1,0x34,0xd8,1,2,0,0] 0 = some (.dsWriteB32 1 2 258, 8) ∧
    decodeAt "cdna3" [2,1,0x1a,0xd8,1,2,0,0] 0 = some (.dsWriteB32 1 2 258, 8) ∧
    decodeAt "cdna3" [2,1,0x1a,0xda,1,2,0,0] 0 = none := by decide +kernel

-- Removing the kernarg enable bit from vec_add_i32.kd prevents launch.
example : (kernelLaunch gfx1036Spec (objGfx1036.set (832 + 56) 1) "vec_add_i32" 4).isNone = true ∧
    (parseKernelDesc (List.replicate 63 0) 0).isNone = true := by decide +kernel

example : ([1,3,4,5].map fun n => PP.parseType 8 (PP.ppType (.ptr n)).toList) =
    [some (.ptr 1, []), some (.ptr 3, []), some (.ptr 4, []), some (.ptr 5, [])] := by decide +kernel

private def groupBarrier : Bool :=
  let lane : WgLane := { st := {}, lds := {}, pc := none, prev := none, done := false }
  let cfg : WgConfig := ⟨4, 7⟩
  match wgStepInstr cfg 2 lane (.call (some "g") (.int .i32) "llvm.amdgcn.workgroup.id.x" [] .ccc none []) with
  | .ok l false =>
    match wgStepInstr cfg 2 l (.call none .void "llvm.amdgcn.s.barrier" [] .ccc none []) with
    | .ok parked true => lookupReg parked.st "g" == some (.bits .i32 7#32)
    | _ => false
  | _ => false

example : groupBarrier = true := by decide +kernel

private def memorySpaces : Bool := Id.run do
  let cfg := WgConfig.mk 2 0
  let some lane := wgInitLane "entry" {} [] { vecAddFn with params := [] } 16 4 [] | return false
  let .ok allocated _ := wgStepInstr cfg 0 lane (.alloca "p" (.int .i32) 4) | return false
  let put := fun ptr as_ => LLVMInstr.store false (.int .i32) (.constInt .i32 9#32) ptr 4 as_
  let .ok written _ := wgStepInstr cfg 0 allocated (put (.reg "p") 5) | return false
  let .ok loaded _ := wgStepInstr cfg 0 written (.load "x" false (.int .i32) (.reg "p") 4 5) | return false
  let global := { loaded with st := { loaded.st with mem := loaded.scratch } }
  let atomic := fun as_ => wgStepInstr cfg 0 global
    (.atomicrmw "old" .add (.reg "p") (.int .i32) (.constInt .i32 1#32) .monotonic 4 as_)
  for as_ in [0, 1] do
    let .ok updated false := atomic as_ | return false
    if lookupReg updated.st "old" != some (.bits .i32 9#32) then return false
  for as_ in [3, 4, 5] do
    let .ub "unsupported atomicrmw address space" := atomic as_ | return false
  let .ub _ := wgStepInstr cfg 0 global (put (.reg "p") 4) | return false
  let .ok constant _ := wgStepInstr cfg 0 global (.load "y" false (.int .i32) (.reg "p") 4 4) | return false
  let localLane := { constant with st := bindReg constant.st "offset" (.ptr 0) }
  let .ok stored _ := wgStepInstr cfg 0 localLane (put (.reg "offset") 3) | return false
  let .ok result _ := wgStepInstr cfg 0 stored (.load "z" false (.int .i32) (.reg "offset") 4 3) | return false
  return loaded.st.mem.cells.isEmpty && ["x", "y", "z"].all fun r =>
    lookupReg result.st r == some (.bits .i32 9#32)

example : memorySpaces = true := by decide +kernel
end LeanNative.Tests.WaveNext2AMDGPU
