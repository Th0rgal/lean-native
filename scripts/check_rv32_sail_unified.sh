#!/usr/bin/env bash
set -euo pipefail
src_model=$(realpath "${1:?pass the generated Lean_RV32D directory}")
shift
reference=BareReference
if [[ ${1:-} == --full-fetch ]]; then reference=LeanRV32D.Fetch; shift; fi
if (( $# )); then
  [[ $1 == -- && $# -gt 1 ]] || { echo 'expected [--full-fetch] [-- command ...]' >&2; exit 1; }
  shift
fi
caller=$PWD
cd "$(dirname "$0")/.."
# shellcheck source=scripts/rv32_sail_common.sh
source scripts/rv32_sail_common.sh
sail_init_toolchain
sail_check_lean_files verification/rv32-sail/SignerConfig.lean verification/rv32-sail/SignerUnified.lean verification/rv32-sail/SignerStep.lean verification/rv32-sail/SignerMapped.lean verification/rv32-sail/SignerDecode.lean verification/rv32-sail/SignerFetch.lean verification/rv32-sail/SignerWindow.lean
extra_targets="LeanRV32D.VmemUtils"
if [[ $reference == LeanRV32D.Fetch ]]; then extra_targets="$extra_targets LeanRV32D.Fetch"; fi
sail_stage_model "$src_model" 1 "$extra_targets"
sail_build_base_slices
sail_build_ctrl_mem_slices

{
  cat <<'END'
import LeanRV32D.PmpControl
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions.StrictPmp
open pmpAddrMatch Register Privilege
local instance {width : Nat} : BEq (BitVec width) where beq lhs rhs := lhs.toNat == rhs.toNat
local instance : BEq Int where beq lhs rhs := @decide (lhs = rhs) (Int.decEq lhs rhs)
END
  sed -n '331,332p' "$model/LeanRV32D/PmpRegs.lean"
  sed -n '250,295p;359,411p' "$model/LeanRV32D/PmpControl.lean"
  cat <<'END'
end LeanRV32D.Functions.StrictPmp
end
open Lean in
run_cmd do
  for decl in [`pmpLocked, `pmpCheckRWX, `pmpCheck] do
    let original := mkConst (`LeanRV32D.Functions ++ decl)
    let projected := mkConst (`LeanRV32D.Functions.StrictPmp ++ decl)
    let .ok true := Kernel.isDefEq (← getEnv) {} original projected
      | throwError "PMP projection mismatch for {decl}"
    logInfo m!"kernel equality for generated PMP helper: {decl}"
END
} > "$work/PmpSlice.lean"
(cd "$work" && lean -DwarningAsError=true -o PmpSlice.olean PmpSlice.lean)

{
  cat <<'END'
import LeanRV32D.Mem
import PmpSlice
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions.StrictPma
open Register Splittability Reservability amoop
local instance {width : Nat} : BEq (BitVec width) where beq lhs rhs := lhs.toNat == rhs.toNat
local instance : BEq Int where beq lhs rhs := @decide (lhs = rhs) (Int.decEq lhs rhs)
END
  sed -n '244,248p;260,264p' "$model/LeanRV32D/MemUtils.lean"
  sed -n '246,248p' "$model/LeanRV32D/SplitAccessUtils.lean"
  sed -n '451,455p;458,470p' "$model/LeanRV32D/Pma.lean"
  sed -n '299,396p;410,419p;433,435p;444,451{s/(pmpCheck /(StrictPmp.pmpCheck /;p;}' "$model/LeanRV32D/Mem.lean"
  cat <<'END'
end LeanRV32D.Functions.StrictPma
end
open Lean in
run_cmd do
  for decl in [`access_within, `allowed_misaligned, `is_aligned_paddr, `within_pma_mag,
      `mag_pma_check, `pmaCheck, `check_pma_with_pmp_priority] do
    let original := mkConst (`LeanRV32D.Functions ++ decl)
    let projected := mkConst (`LeanRV32D.Functions.StrictPma ++ decl)
    let .ok true := Kernel.isDefEq (← getEnv) {} original projected
      | throwError "PMA projection mismatch for {decl}"
    logInfo m!"kernel equality for generated PMA helper: {decl}"
END
} > "$work/PmaSlice.lean"
(cd "$work" && lean -DwarningAsError=true -o PmaSlice.olean PmaSlice.lean)

cd verification/rv32-sail
for f in PmaFetch PmpFetch RamEffect Registers Words Body Clock Return Decode Fetch RamFetch RamRoute RamSplit PmpRead PmaRead CheckedPrefix; do
  lean -DwarningAsError=true -o "$work/${f}.olean" "${f}.lean"
done

{
  cat <<'END'
import CheckedPrefix
open Sail Sail.ArchSem
set_option linter.unusedVariables false
noncomputable section
namespace LeanRV32D.Functions.SingleChunk
open physaddr
abbrev Access := MemoryAccessType mem_payload
abbrev Outcome := LeanNative.RV32Sail.Checked.Outcome
abbrev Check := physaddr → Nat → Access → Privilege → SailM (Option ExceptionType)
abbrev IsIO := physaddr → Nat → SailM Bool
abbrev IORead := Access → physaddr → (width : Nat) → SailM (Result (BitVec (8 * width)) (physaddr × ExceptionType))
abbrev RamRead := read_kind → Access → physaddr → (width : Nat) → Bool → SailM (BitVec (8 * width) × Unit)
abbrev State (N split_width : Int) := BitVec ((8 *i N) *i split_width).toNat × Bool × Nat
def store (width : Nat) (N split_width last step : Int)
    (data : BitVec ((8 *i N) *i split_width).toNat) (finished : Bool) (i : Nat)
    (split_data : BitVec (8 * split_width.toNat)) : SailME (Outcome width) (State N split_width) := do
  let offset := i
END
  sed -n '493,504{s/^      //;p;}' "$model/LeanRV32D/Mem.lean"
  cat <<'END'
def tailRead (pmpCheck : Check) (within_mmio_readable : IsIO) (mmio_read : IORead) (read_ram : RamRead)
    (access : Access) (priv : Privilege) (paddr : physaddr) (width : Nat) (aq rl res meta' : Bool)
    (N split_width : Int) : SailME (Outcome width) (Outcome width) := do
END
  sed -n '465,492p' "$model/LeanRV32D/Mem.lean"
  echo '        store width N split_width last step data finished i split_data'
  sed -n '505,507p' "$model/LeanRV32D/Mem.lean"
  cat <<'END'
open LeanNative.RV32Sail
def route : IsIO := fun (.Physaddr addr) width => routeQuery addr width
def checked (device : IORead) (access : Access) (pbmt : page_based_mem_type) (priv : Privilege)
    (addr : physaddr) (width : Nat) (aq rl res metadata : Bool) : SailM (Outcome width) :=
  Checked.prefixRead addr width (StrictPma.check_pma_with_pmp_priority access pbmt priv addr width res)
    (tailRead StrictPmp.pmpCheck route device read_ram access priv addr width aq rl res metadata)
def replug := checked mmio_read
end LeanRV32D.Functions.SingleChunk
end
open Lean in
run_cmd do
  let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst ``LeanRV32D.Functions.checked_mem_read)
      (mkConst ``LeanRV32D.Functions.SingleChunk.replug) | throwError "checked_mem_read mismatch"
  logInfo "kernel equality for generated checked_mem_read"
END
} > "$work/ChunkSlice.lean"
(cd "$work" && lean -DwarningAsError=true -o ChunkSlice.olean ChunkSlice.lean)

for f in ChunkRead CheckedRead MemoryRead; do
  lean -DwarningAsError=true -o "$work/${f}.olean" "${f}.lean"
done
extractor="$PWD/../../scripts/rv32_sail_bare.py"
(cd "$model" && python3 -B "$extractor" > "$work/BareSlice.lean")
(cd "$work" && lean -DwarningAsError=true -o BareSlice.olean BareSlice.lean)
if [[ $reference == BareReference ]]; then
  (cd "$model" && python3 -B "$extractor" reference > "$work/BareReference.lean")
  (cd "$work" && lean -DwarningAsError=true -o BareReference.olean BareReference.lean)
fi
for f in BareRead BareMemory BareLinked; do
  lean -DwarningAsError=true -o "$work/${f}.olean" "${f}.lean"
done
extractor="$PWD/../../scripts/rv32_sail_scheduler.py"
(cd "$model" && python3 -B "$extractor" > "$work/SchedulerSlice.lean")
(cd "$work" && lean -DwarningAsError=true -o SchedulerSlice.olean SchedulerSlice.lean)
rvfi=''
if [[ $reference == BareReference ]]; then
  (cd "$model" && python3 -B "$extractor" reference > "$work/SchedulerReference.lean")
  (cd "$work" && lean -DwarningAsError=true -o SchedulerReference.olean SchedulerReference.lean)
  reference=SchedulerReference
else
  rvfi=rvfi_fetch
fi
for f in SchedulerTrace ScheduledMemory SchedulerProfile FetchExecution CompressedExec CompressedRefinement Refinement MixedCertificate ControlFlow DataMemory SignerConfig SignerUnified SignerStep SignerMapped SignerDecode SignerFetch SignerWindow; do
  lean -DwarningAsError=true -o "$work/${f}.olean" "${f}.lean"
done

sed "s/^import SchedulerReference$/import $reference/;s/exception_context$/exception_context $rvfi/" <<'END' | lean -DwarningAsError=true --stdin
import SignerWindow
import MixedCertificate
import SchedulerReference
import LeanNative.Proofs.AxiomCone

namespace LeanRV32D.Functions
noncomputable def originalZca := currentlyEnabled .Ext_Zca
noncomputable def originalZiccif := currentlyEnabled .Ext_Ziccif
noncomputable def projectedRVC := Scheduler.isRVC Scheduler.zcaModel
noncomputable def projectedFetch := Scheduler.fetch LeanNative.RV32Sail.Bare.original Scheduler.zcaModel Scheduler.ziccifModel exception_context
end LeanRV32D.Functions

open LeanNative.RV32Sail LeanNative.RV32Sail.DataMem LeanRV32D LeanRV32D.Functions in
noncomputable def origHooks : BusHooks :=
  ⟨Functions.translate_stage, Functions.translate_g_stage, Functions.build_exception_context,
   Functions.mmio_read, Functions.mmio_write, Functions.phys_access_check,
   _root_.load_reservation, _root_.match_reservation⟩
open LeanNative.RV32Sail LeanNative.RV32Sail.DataMem LeanRV32D LeanRV32D.Functions in
noncomputable def origBareTranslate := bareTranslate origHooks
open LeanNative.RV32Sail LeanNative.RV32Sail.DataMem LeanRV32D LeanRV32D.Functions in
noncomputable def origMemWriteValue := dataMemWriteValue origHooks
open LeanNative.RV32Sail LeanNative.RV32Sail.DataMem LeanRV32D LeanRV32D.Functions in
noncomputable def origPlainRead (acc : CtrlMem.Access) (pbmt : page_based_mem_type) (priv : Privilege) (addr : physaddr) (w : Nat) :=
  dataMemRead origHooks acc pbmt priv addr w false false false
open LeanNative.RV32Sail LeanNative.RV32Sail.DataMem LeanRV32D LeanRV32D.Functions in
noncomputable def genPlainRead (acc : CtrlMem.Access) (pbmt : page_based_mem_type) (priv : Privilege) (addr : physaddr) (w : Nat) :=
  Functions.mem_read acc pbmt priv addr w false false false

open Lean Elab Command LeanNative.RV32Sail LeanNative.RV32Sail.SignerSail LeanRV32D LeanRV32D.Functions in
run_cmd do
  let eqChecks : List (Name × Name) := [
    (``originalZca, ``Scheduler.zcaModel), (``originalZiccif, ``Scheduler.ziccifModel),
    (``is_aligned_vaddr, ``Scheduler.is_aligned_vaddr), (``isRVC, ``projectedRVC),
    (``LeanRV32D.Functions.fetch, ``projectedFetch), (``BareFetch.originalS, ``BareFetch.enabledS),
    (``effectivePrivilege, ``BareFetch.effectivePrivilege), (``LeanRV32D.Functions.satp_mode, ``BareFetch.satp_mode),
    (``is_svukte_qualified, ``BareFetch.is_svukte_qualified), (``translate_vs_stage, ``BareFetch.vsOriginal),
    (``translateAddr, ``BareFetch.addrOriginal), (``fetch_bytes, ``BareFetch.fetchOriginal),
    (``LeanRV32D.Functions.within_mmio_writable, ``DataMem.routeWrite),
    (``LeanRV32D.Functions.translateAddr, ``origBareTranslate),
    (``LeanRV32D.Functions.mem_write_ea, ``DataMem.dataMemWriteEA),
    (``LeanRV32D.Functions.mem_write_value, ``origMemWriteValue),
    (``genPlainRead, ``origPlainRead),
    (``LeanRV32D.Functions.pmpCheck, ``LeanRV32D.Functions.StrictPmp.pmpCheck),
    (``LeanRV32D.Functions.check_pma_with_pmp_priority, ``LeanRV32D.Functions.StrictPma.check_pma_with_pmp_priority),
    (``LeanRV32D.Functions.split_misaligned, ``Split.splitRead),
    (``LeanRV32D.Functions.checked_mem_read, ``LeanRV32D.Functions.SingleChunk.replug)
  ]
  for (lhs, rhs) in eqChecks do
    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst lhs) (mkConst rhs)
      | throwError "kernel equality failed between {lhs} and {rhs}"
    logInfo m!"kernel equality verified: {lhs} == {rhs}"
  let roots : List Name := [
    ``Bare.toSysConfig, ``toSysConfig_coherent,
    ``signerCaptureConfig, ``signerSealedConfig,
    ``signerCapture_profile, ``signerSealed_profile,
    ``signerCapture_coherent, ``signerSealed_coherent,
    ``capture_dataRegion, ``capture_rodataRegion,
    ``sealed_rwRegion, ``sealed_roSnapshotRegion, ``sealed_rodataRegion,
    ``store_denied_rx_on_capture, ``store_denied_rx_on_sealed, ``store_denied_snapshot_on_sealed,
    ``mDecodeProfile, ``signerDecode32, ``executeBase, ``SignerSail.Step, ``SignerSail.Retires, ``SignerSail.Retires.append, ``rtype_runs, ``MulKind, ``mul_runs,
    ``MapsBase, ``executeBase_maps, ``MapsMemBase, ``MapsStackRvc,
    ``CoveredBase32, ``CoveredRvc16, ``CoveredAt, ``DataBounds, ``RomBacked, ``RomBounds,
    ``ReadCover, ``readCover_of_region, ``sealed_readCover,
    ``refine_step, ``refine_run, ``refine_mappedStep, ``refine_mappedRun,
    ``scanPCsIn, ``scanPCsIn_covered,
    ``pureOpt, ``pureOpt_eq_some, ``decodePrefix37_tail, ``decodeCompressed_tail,
    ``sailDecode32, ``sailDecode16, ``regOf, ``index_regOf,
    ``checkBase32Inst, ``checkBase32Inst_sound, ``checkRvc16Inst, ``checkRvc16Inst_sound,
    ``checkAt, ``checkAt_sound,
    ``SubFetch, ``CodeSlice, ``slicesFetch, ``AllLoaded, ``slicesFetch_sub,
    ``CoveredAt.mono, ``step_mono, ``memU32, ``walkSlice, ``isStuck, ``isStuck_step,
    ``checkMainTarget, ``checkCalleeTarget, ``checkSlice, ``checkClosedSlices,
    ``InRegion, ``closed_refine_run
  ]
  for root in roots do
    let deps ← liftCoreM <| Lean.collectAxioms root
    for dep in deps do
      unless [``propext, ``Quot.sound].contains dep do
        throwError "unexpected axiom {dep} in {root}"
    logInfo m!"{root}: {deps}"
  let violations := LeanNative.Proofs.auditExecutableCone (← getEnv) roots
  unless violations.isEmpty do
    throwError "unexpected dependencies: {LeanNative.Proofs.renderConeViolations violations}"
  let patched := [``LeanRV32D.Functions.legalize_trigger_privilege_modes, ``LeanRV32D.Functions.match_mcontrol6]
  let reached := LeanNative.Proofs.coneViolations (← getEnv) (fun info =>
    if patched.any (·.isPrefixOf info.name) then some "patched trigger" else none) 1000000 roots {} []
  unless reached.isEmpty do
    throwError "trigger dependency: {LeanNative.Proofs.renderConeViolations reached}"
  logInfo "WS1C unified Sail verification passed: 0 unexpected axioms, 0 cone violations, 0 trigger violations."
END

sail_run_downstream "$@"
