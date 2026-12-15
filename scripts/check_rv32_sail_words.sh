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
extra_targets=""
if [[ $reference == LeanRV32D.Fetch ]]; then extra_targets="LeanRV32D.Fetch"; fi
sail_stage_model "$src_model" 0 "$extra_targets"
sail_build_base_slices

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
echo "fetch_bytes reference: $reference"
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
for f in SchedulerTrace ScheduledMemory SchedulerProfile FetchExecution CompressedExec CompressedRefinement Refinement MixedCertificate; do
  lean -DwarningAsError=true -o "$work/${f}.olean" "${f}.lean"
done

sed "s/^import SchedulerReference$/import $reference/;s/exception_context$/exception_context $rvfi/" <<'END' | lean -DwarningAsError=true --stdin
import MixedCertificate
import SchedulerReference
import LeanNative.Proofs.AxiomCone
namespace LeanRV32D.Functions
noncomputable def originalZca := currentlyEnabled .Ext_Zca
noncomputable def originalZiccif := currentlyEnabled .Ext_Ziccif
noncomputable def projectedRVC := Scheduler.isRVC Scheduler.zcaModel
noncomputable def projectedFetch := Scheduler.fetch LeanNative.RV32Sail.Bare.original Scheduler.zcaModel Scheduler.ziccifModel exception_context
end LeanRV32D.Functions
def generatedRoute (address : BitVec 34) (width : Nat) :=
  LeanRV32D.Functions.within_mmio_readable (.Physaddr address) width
open Lean Elab Command LeanNative.RV32Sail LeanRV32D.RamEffect LeanRV32D.Functions in
run_cmd do
  for (original, projected) in [(``originalZca, ``Scheduler.zcaModel), (``originalZiccif, ``Scheduler.ziccifModel),
      (``is_aligned_vaddr, ``Scheduler.is_aligned_vaddr), (``isRVC, ``projectedRVC),
      (``LeanRV32D.Functions.fetch, ``projectedFetch), (``BareFetch.originalS, ``BareFetch.enabledS),
      (``effectivePrivilege, ``BareFetch.effectivePrivilege), (``satp_mode, ``BareFetch.satp_mode),
      (``is_svukte_qualified, ``BareFetch.is_svukte_qualified), (``translate_vs_stage, ``BareFetch.vsOriginal),
      (``translateAddr, ``BareFetch.addrOriginal), (``fetch_bytes, ``BareFetch.fetchOriginal)] do
    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst original) (mkConst projected)
      | throwError "Bare projection mismatch for {original}"
    logInfo m!"kernel equality for generated Bare helper: {original}"
  let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst ``generatedRoute) (mkConst ``routeQuery)
    | throwError "MMIO route differs from generated within_mmio_readable"
  logInfo "kernel equality for generated MMIO route"
  for (original, projected) in [(``LeanRV32D.Functions.access_within, ``Split.withinRegion),
      (``LeanRV32D.Functions.allowed_misaligned, ``Split.allowed),
      (``LeanRV32D.Functions.split_misaligned, ``Split.splitRead)] do
    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst original) (mkConst projected)
      | throwError "split projection mismatch for {original}"
    logInfo m!"kernel equality for generated split helper: {original}"
  for feature in [``LeanRV32D.extension.Ext_Zicbop, ``LeanRV32D.extension.Ext_Zihintntl,
      ``LeanRV32D.extension.Ext_Zihintpause] do
    let original := mkApp (mkConst ``LeanRV32D.Functions.currentlyEnabled) (mkConst feature)
    let projected := mkApp (mkConst ``decodeProfile) (mkConst feature)
    let .ok true := Kernel.isDefEq (← getEnv) {} original projected
      | throwError "decoder profile mismatch for {feature}"
    logInfo m!"kernel equality for decoder feature: {feature}"
  let roots := [``ports, ``distinct, ``Runs.bind, ``Runs.deterministic, ``LeanNative.RV32Sail.read,
    ``LeanNative.RV32Sail.write, ``binary, ``alu_registers, ``immediate, ``complement,
    ``shifts, ``xor_chain, ``or_not_xor, ``dispatch_correct, ``actions_correct, ``linked,
    ``Cell.unique, ``Runs.liftClock, ``prepare, ``commitPC, ``clocked_correct, ``wrong_stride, ``linked_clock,
    ``jump_aligned, ``return_correct, ``misaligned_jump, ``misaligned_rejected, ``mask_required, ``linked_return,
    ``execute_expected, ``run_expected, ``schedule_eq, ``linked_decoded, ``high_shift_falls_through,
    ``DecodedResult.agree, ``truncated_rejected, ``fetch_one, ``fetched_run, ``linked_fetched,
    ``compressed_rejected, ``misaligned_word, ``missing_byte, ``missing_high_byte, ``loaded_view,
    ``FetchedResult.live, ``FetchedResult.agree,
    ``writable_byte, ``writable_high_byte, ``fetchFlags, ``flaggedRead, ``rawRead, ``denied, ``round1, ``round2, ``round4,
    ``LeanRV32D.RamEffect.success, ``fetchRead, ``xorBytes, ``xorResponse,
    ``read_response, ``read_half, ``read_word, ``denied_high, ``wrong_kind, ``reserved_denied, ``coherent_witness,
    ``ram_decode_eq, ``split_return, ``ram_fetched_eq, ``FetchedResult.ram,
    ``AtWords.all, ``linked_driven, ``Coherent.window, ``window_decode_eq, ``divergent_reads,
    ``split_window, ``window_reads, ``linked_local_ram, ``route_ram, ``route_devices,
    ``routed_response, ``htif_denied, ``ordinary_bits, ``routed_decode, ``upper_ordinary,
    ``upper_address, ``upper_coherent, ``routed_reads, ``linked_schedule, ``linked_routed, ``Split.aligned, ``Split.order,
    ``Split.single, ``Split.boundaries, ``Split.planned_eq, ``Split.planned_response, ``Split.split_denied,
    ``Split.bits_eq, ``Split.upper_aligned, ``Split.decode_eq, ``Split.reads, ``Split.linked,
    ``Split.bits_denied, ``Split.shifted_return, ``StrictPmp.pmpLocked, ``StrictPmp.pmpCheckRWX,
    ``StrictPmp.pmpCheck, ``StrictPmp.region, ``StrictPmp.allow, ``StrictPmp.deny, ``StrictPmp.crossing,
    ``StrictPmp.bounds, ``StrictPmp.lastHalf, ``StrictPmp.machineDenied, ``StrictPmp.ReadThen.expose,
    ``StrictPmp.response, ``StrictPmp.permits_iff, ``Split.onSingle_eq, ``Protected.no_execute,
    ``Protected.bits_eq, ``Protected.decode_eq, ``Protected.reads, ``Protected.identity_address,
    ``Protected.flat_window, ``Protected.flat_words, ``Protected.byte_count, ``Protected.linked,
    ``Protected.revoked_read, ``Protected.revoked_fetch, ``StrictPma.pmaCheck,
    ``StrictPma.check_pma_with_pmp_priority, ``StrictPma.alignedMag, ``StrictPma.permit,
    ``StrictPma.deny, ``StrictPma.miss, ``StrictPma.pageHit, ``StrictPma.pagePermit,
    ``StrictPma.pageDeny, ``StrictPma.linkedWord, ``StrictPma.lastHalf, ``StrictPma.noExec,
    ``StrictPma.crossing, ``StrictPma.misaligned, ``Attributes.result_iff, ``Attributes.dispatch,
    ``Attributes.respond, ``Attributes.fault_priority, ``Attributes.denied, ``Attributes.revoked, ``Attributes.bits_eq,
    ``Attributes.decode_eq, ``Attributes.reads, ``Attributes.linked, ``Checked.grant_step,
    ``Checked.enter, ``SingleChunk.store, ``SingleChunk.tailRead, ``SingleChunk.checked,
    ``SingleChunk.fullUpdate, ``SingleChunk.stored, ``SingleChunk.singleFuel, ``SingleChunk.singleRead,
    ``Checked.permissions_bind, ``Checked.routing_bind, ``Checked.issued_eq, ``Checked.revoked, ``Checked.bus_eq,
    ``Checked.bits_eq, ``Checked.missing_high, ``Checked.decode_eq, ``Checked.reads,
    ``Checked.link_reader, ``Checked.linked, ``MemoryRead.identity_bind, ``MemoryRead.plain_eq,
    ``MemoryRead.post_bind, ``MemoryRead.issued_eq, ``MemoryRead.revoked, ``MemoryRead.bus_eq,
    ``MemoryRead.bits_eq, ``BareFetch.enabledS, ``BareFetch.effectivePrivilege, ``BareFetch.satp_mode,
    ``BareFetch.is_svukte_qualified, ``BareFetch.translate_vs_stage, ``BareFetch.translateAddr,
    ``BareFetch.tailFetch, ``BareFetch.fetch_bytes, ``BareFetch.Reads, ``BareFetch.implicitPrivilege,
    ``BareFetch.machineReads, ``BareFetch.machineTranslation, ``BareFetch.machineFetch,
    ``BareFetch.lowerReads, ``BareFetch.lowerFetch, ``BareFetch.tailSuccess, ``Bare.append, ``Bare.through,
    ``Bare.route_reads, ``Bare.memory, ``Bare.done_of_eq, ``Bare.tail, ``Bare.consume_reads,
    ``Bare.missing_misa, ``Bare.transaction, ``Bare.bits_eq, ``Bare.windows, ``Bare.flat, ``Bare.linked,
    ``Scheduler.zcaModel, ``Scheduler.ziccifModel, ``Scheduler.is_aligned_vaddr, ``Scheduler.isRVC,
    ``Scheduler.fetch, ``Scheduler.Runs, ``Scheduler.via, ``Scheduler.reg, ``Scheduler.headReads,
    ``Scheduler.valid, ``Scheduler.base, ``Scheduler.rvcBase, ``Scheduler.wide, ``Scheduler.split,
    ``Scheduler.zcaRead, ``Scheduler.ziccifRead, ``Bare.resume, ``Bare.granule, ``Bare.wideTrace, ``Bare.splitTrace,
    ``Bare.WordTraces, ``Bare.ImageTraces, ``Bare.splitExample, ``Scheduler.wideProfile,
    ``Scheduler.splitProfile, ``Scheduler.baseProfile, ``Bare.noCompressed, ``Bare.Retires,
    ``Bare.fetchLoaded, ``Bare.runBlock, ``Bare.Execution, ``Bare.execution, ``Bare.replyUnique,
    ``Bare.Retires.deterministic, ``Bare.rejecting, ``Bare.Execution.agree, ``Bare.fetchReplies,
    ``Bare.compressedOn, ``Bare.fetchBase, ``Bare.Maps, ``Bare.Covered, ``Bare.refineStep, ``Bare.refineRun,
    ``Bare.Listing, ``Bare.listedPrefix, ``Bare.Certificate, ``Bare.refineListed, ``Bare.splitCertificate,
    ``Bare.DualExecution, ``Bare.Execution.dual,
    ``StrictPmp.signerBounds, ``StrictPma.segment, ``StrictPma.signerSegment,
    ``StrictPma.segmentHit, ``StrictPma.segmentPermit, ``StrictPma.segmentDeny,
    ``Attributes.region_bits_eq, ``Checked.region_issued_eq, ``Checked.region_bus_eq,
    ``Checked.region_bits_eq, ``MemoryRead.region_issued_eq, ``MemoryRead.region_bus_eq,
    ``MemoryRead.region_bits_eq, ``Bare.regionMemory, ``Bare.regionTail,
    ``Bare.regionTransaction, ``Bare.region_bits_eq,
    ``Scheduler.rvcTrue, ``Scheduler.rvcWide, ``Scheduler.rvcNarrow, ``Scheduler.rvcTag,
    ``Bare.zcaEnabled, ``Bare.rvcWideTrace, ``Bare.rvcNarrowTrace, ``Bare.signerCodeConfig,
    ``Bare.RetiresAny, ``Bare.RetiresAny.deterministic, ``Bare.runs_prefix_ne,
    ``Bare.signerCompressedOn, ``Bare.fetchBaseRegion, ``Bare.fetchRvc,
    ``Bare.prepareHalfRuns, ``Bare.utypeLui, ``Bare.jrRuns, ``Bare.jalZeroRuns, ``Bare.btypeZeroRuns,
    ``Bare.creg_index, ``Bare.MapsRvc, ``Bare.executeRvc, ``Bare.CoveredRvc, ``Bare.refineRvcStep,
    ``Bare.CoveredBase, ``Bare.CoveredAny, ``Bare.refineBaseStep, ``Bare.refineStepAny,
    ``Bare.refineRunAny, ``Bare.MixedListing, ``Bare.MixedCertificate,
    ``Bare.mixedListedPrefix, ``Bare.refineMixedListed,
    ``Bare.signerMixedCertificate, ``Bare.signerMixedRetires,
    ``Bare.negative_odd_pc, ``Bare.negative_signer_upper_bound,
    ``Bare.negative_pmp_signer_nonexec, ``Bare.negative_pma_nonexec, ``Bare.negative_pma_signer_oob]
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
END
cd ../..
PYTHONPATH=scripts python3 -B - <<'PY'
from check_rv32_crypto_words import replay
from pathlib import Path
import os, tempfile
with tempfile.TemporaryDirectory() as scratch:
    replay(Path(scratch), os.environ.pop('LEAN_PATH'))
PY
sail_run_downstream "$@"
