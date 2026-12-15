#!/usr/bin/env bash
set -euo pipefail
model=$(realpath "${1:?pass the generated Lean_RV32D directory}")
shift
reference=BareReference
if [[ ${1:-} == --full-fetch ]]; then reference=LeanRV32D.Fetch; shift; fi
if (( $# )); then
  [[ $1 == -- && $# -gt 1 ]] || { echo 'expected [--full-fetch] [-- command ...]' >&2; exit 1; }
  shift
fi
caller=$PWD
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN="$(<lean-toolchain)"
[[ $(lean --version) == "Lean (version ${ELAN_TOOLCHAIN##*:v},"* ]] || {
  echo "Replay requires $ELAN_TOOLCHAIN in both checkouts" >&2
  exit 1
}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
(
  cd "$model"
  test "$(git -C .lake/packages/Sail rev-parse HEAD)" = c816ea7ad03cce98d51acee252540fd4215fede8
  export LC_ALL=C
  tree_hash=$({
    find LeanRV32D .lake/packages/Sail/Sail -name '*.lean' -print0
    printf '%s\0' LeanRV32D.lean .lake/packages/Sail/Sail.lean {,.lake/packages/Sail/}{lakefile.toml,lake-manifest.json,lean-toolchain}
  } | sort -z | xargs -0 sha256sum | sha256sum)
  [[ ${tree_hash%% *} == a9c7a42d1bc3d131e4b2042a5493708f106a8ea1b82f683491f1396ff7e20599 ]] || {
    echo "Unexpected RV32D/Sail source or Lake input: $tree_hash" >&2
    exit 1
  }
  sha256sum -c <<'END'
bd4877931ee554d3e999b9311761df0a2e74f48612130b21b65f6e694cbffb79  .lake/packages/Sail/Sail/ArchSemSequential.lean
eb9ec1b112a99133f6f628a22c896a135a1e7738fa3eae6852f65bd7722f4fa3  LeanRV32D/Defs.lean
1cac9fd148fb69874573b044682517f1307774a46e17495ef2fa8ab23b5b32e6  LeanRV32D/Regs.lean
d3a0ab4036f549faf3784f8f322efb974709bb9ce53dd5bb3e250dc3de63517f  LeanRV32D/BaseInsts.lean
fe5e2ccf946adc68c540a8233bec92e789ed528ea3bac58c47524654d8446ab7  LeanRV32D/PlatformConfig.lean
bfe4b51e8f799bb03cdc4aa83af2f2b005c14cbfb801749d58d3b12c6572c68a  LeanRV32D/ZicbopInsts.lean
c3678e18ca3b7ed863109f73f4ac9d28bf4ca75d44214612562fe4caa1d54460  LeanRV32D/ZihintntlTypes.lean
e5bf1378558f223db0e1059d14c1f37d7cb96dab012e771bda33978117639a25  LeanRV32D/InstsEnd.lean
478045e21e3421c8d1f70bb732fd68fb230122d26b3a4f5797a8e312842f3fff  LeanRV32D/PcAccess.lean
95a22352e93f01cb8aeafd8ed25d6c1f881f47220f68a519fc1d8e671e26c12b  LeanRV32D/Step.lean
0d19af9bd1edd5f8b4165c8fe8dfa142759f76ff5c264994837f4cdb6d0311f4  LeanRV32D/ZicfilpRegs.lean
51f3cd7405ad1ee046dd1dd587f812039a952d2884ec4a8a6de383d2946cba55  LeanRV32D/AddrChecks.lean
END
)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/model/.lake/packages"
sail="$work/model/.lake/packages/Sail"
git clone -q --no-hardlinks --no-checkout "$model/.lake/packages/Sail" "$sail"
git -C "$sail" remote set-url origin https://github.com/rems-project/lean-sail
git -C "$sail" checkout -q --detach c816ea7ad03cce98d51acee252540fd4215fede8
cp "$model/.lake/packages/Sail/Sail/ArchSemSequential.lean" "$sail/Sail/"
cp -R "$model"/{LeanRV32D,LeanRV32D.lean,lakefile.toml,lake-manifest.json,lean-toolchain} "$work/model/"
model="$work/model"
(
  cd "$model"
  sed -i 's/{ modes with vs :=/{ modes with\n    vs :=/' LeanRV32D/SdtrigConfig.lean
  sed -i 's/compare_value t.t_match t.size/compare_value (k_width := width.toNat) t.t_match t.size/g' LeanRV32D/SdtrigControl.lean
  sha256sum -c <<'END'
cb0e7b37817b2f702a779ad5f7bee91cbfe7ff1ecc88e547380714c0b391a8dd  LeanRV32D/SdtrigConfig.lean
b16655afea56e9c1ffb010a513f089d77bc1e8324e7c49d3d1318a9512e23dd2  LeanRV32D/SdtrigControl.lean
END
  lake build LeanRV32D.BaseInsts LeanRV32D.ZicfilpRegs LeanRV32D.ZicbopInsts LeanRV32D.ZihintntlTypes LeanRV32D.Mem LeanRV32D.Vmem
  if [[ $reference == LeanRV32D.Fetch ]]; then lake build LeanRV32D.Fetch; fi
)
lake build LeanNative.Proofs.RV32Words LeanNative.Proofs.AxiomCone LeanNative.Semantics.RV32MemoryLocality LeanNative.Semantics.RV32ScalarLoaded LeanNative.Semantics.RV32Permissions
export LEAN_PATH="$work:$model/.lake/build/lib/lean:$model/.lake/packages/Sail/.lake/build/lib/lean:$PWD/.lake/build/lib/lean"
python3 - "$model/LeanRV32D/InstsEnd.lean" > "$work/SailWordOps.lean" <<'PY'
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
print('''import LeanRV32D.BaseInsts
import LeanRV32D.ZicfilpRegs
import Lean
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions
open ExecutionResult instruction rop iop sop regidx Register''')
for name in ['RTYPE', 'ITYPE', 'SHIFTIOP']:
    marker = f'\ndef execute_{name} '
    if source.count(marker) != 1:
        raise ValueError(f'expected unique {name} clause')
    start = source.index(marker)
    print(source[start:source.index('\n\n', start)])
step = Path(sys.argv[1]).with_name('Step.lean').read_text().splitlines()
prepare, = [line.strip() for line in step if line.strip() == 'writeReg nextPC (BitVec.addInt (← readReg PC) 4)']
print('def prepareWord : SailM Unit := do\n  ' + prepare + '\n  pure ()')
print('open extension ExceptionType')
clauses = []
for filename, name, replacement in [
    ('Fetch', 'isRVC', 'rvcProfile (currentlyEnabled : extension → SailM Bool)'),
    ('BaseInsts', 'jump_to', 'jumpProfile (currentlyEnabled : extension → SailM Bool)'),
    ('ZicfilpRegs', 'update_elp_state', 'updateProfile (currentlyEnabled : extension → SailM Bool)'),
    ('InstsEnd', 'execute_JALR', 'jalrProfile (jump_to : BitVec 32 → SailM ExecutionResult) '
     '(update_elp_state : regidx → SailM Unit)'),
]:
    text = source if filename == 'InstsEnd' else Path(sys.argv[1]).with_name(filename + '.lean').read_text()
    marker = f'\ndef {name} '
    if text.count(marker) != 1:
        raise ValueError(f'expected unique {name} clause')
    start = text.index(marker) + len(marker)
    clauses.append(f'def {replacement} ' + text[start:text.index('\n\n', start)])
    if name in ('execute_JALR', 'isRVC'):
        print(text[start-len(marker):text.index('\n\n', start)].replace('def isRVC ', 'def wordIsRVC '))
print('''
local instance {width : Nat} : BEq (BitVec width) := ⟨fun left right => left.toNat == right.toNat⟩
local instance : BEq regidx := ⟨fun left right => match left, right with
  | .Regidx lhs, .Regidx rhs => lhs.toNat == rhs.toNat⟩''')
print('\n'.join(clauses))
print('''open Lean Elab Command in
run_cmd do
  let jump := mkApp (mkConst ``jumpProfile) (mkConst ``currentlyEnabled)
  let update := mkApp (mkConst ``updateProfile) (mkConst ``currentlyEnabled)
  let jalr := mkApp2 (mkConst ``jalrProfile) jump update
  let rvc := mkApp (mkConst ``rvcProfile) (mkConst ``currentlyEnabled)
  for (original, strict) in [(``wordIsRVC, rvc), (``jump_to, jump), (``update_elp_state, update), (``execute_JALR, jalr)] do
    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst original) strict
      | throwError "kernel equality failed for {original}"
    logInfo m!"kernel equality with generated lookup: {original}"''')
print('end LeanRV32D.Functions')
PY
(cd "$work" && lean -DwarningAsError=true -o SailWordOps.olean SailWordOps.lean)
python3 -B scripts/extract_rv32_sail_decoder.py "$model/LeanRV32D" > "$work/SailDecode.lean"
(cd "$work" && lean -DwarningAsError=true -o SailDecode.olean SailDecode.lean)
python3 -B scripts/extract_rv32_sail_rvc.py "$model/LeanRV32D" > "$work/SailRvc.lean"
(cd "$work" && lean -DwarningAsError=true -o SailRvc.olean SailRvc.lean)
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
lean -DwarningAsError=true -o "$work/PmaFetch.olean" PmaFetch.lean
lean -DwarningAsError=true -o "$work/PmpFetch.olean" PmpFetch.lean
lean -DwarningAsError=true -o "$work/RamEffect.olean" RamEffect.lean
lean -DwarningAsError=true -o "$work/Registers.olean" Registers.lean
lean -DwarningAsError=true -o "$work/Words.olean" Words.lean
lean -DwarningAsError=true -o "$work/Body.olean" Body.lean
lean -DwarningAsError=true -o "$work/Clock.olean" Clock.lean
lean -DwarningAsError=true -o "$work/Return.olean" Return.lean
lean -DwarningAsError=true -o "$work/Decode.olean" Decode.lean
lean -DwarningAsError=true -o "$work/Fetch.olean" Fetch.lean
lean -DwarningAsError=true -o "$work/RamFetch.olean" RamFetch.lean
lean -DwarningAsError=true -o "$work/RamRoute.olean" RamRoute.lean
lean -DwarningAsError=true -o "$work/RamSplit.olean" RamSplit.lean
lean -DwarningAsError=true -o "$work/PmpRead.olean" PmpRead.lean
lean -DwarningAsError=true -o "$work/PmaRead.olean" PmaRead.lean
lean -DwarningAsError=true -o "$work/CheckedPrefix.olean" CheckedPrefix.lean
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
lean -DwarningAsError=true -o "$work/ChunkRead.olean" ChunkRead.lean
lean -DwarningAsError=true -o "$work/CheckedRead.olean" CheckedRead.lean
lean -DwarningAsError=true -o "$work/MemoryRead.olean" MemoryRead.lean
extractor="$PWD/../../scripts/rv32_sail_bare.py"
(cd "$model" && python3 -B "$extractor" > "$work/BareSlice.lean")
(cd "$work" && lean -DwarningAsError=true -o BareSlice.olean BareSlice.lean)
if [[ $reference == BareReference ]]; then
  (cd "$model" && python3 -B "$extractor" reference > "$work/BareReference.lean")
  (cd "$work" && lean -DwarningAsError=true -o BareReference.olean BareReference.lean)
fi
echo "fetch_bytes reference: $reference"
lean -DwarningAsError=true -o "$work/BareRead.olean" BareRead.lean
lean -DwarningAsError=true -o "$work/BareMemory.olean" BareMemory.lean
lean -DwarningAsError=true -o "$work/BareLinked.olean" BareLinked.lean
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
lean -DwarningAsError=true -o "$work/SchedulerTrace.olean" SchedulerTrace.lean
lean -DwarningAsError=true -o "$work/ScheduledMemory.olean" ScheduledMemory.lean
lean -DwarningAsError=true -o "$work/SchedulerProfile.olean" SchedulerProfile.lean
lean -DwarningAsError=true -o "$work/FetchExecution.olean" FetchExecution.lean
lean -DwarningAsError=true -o "$work/CompressedExec.olean" CompressedExec.lean
lean -DwarningAsError=true -o "$work/CompressedRefinement.olean" CompressedRefinement.lean
lean -DwarningAsError=true -o "$work/Refinement.olean" Refinement.lean
lean -DwarningAsError=true -o "$work/MixedCertificate.olean" MixedCertificate.lean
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
import os
import tempfile

with tempfile.TemporaryDirectory() as scratch:
    replay(Path(scratch), os.environ.pop('LEAN_PATH'))
PY
if (( $# )); then
  cd "$caller"
  export RV32_SAIL_PATH="$LEAN_PATH"
  unset LEAN_PATH
  "$@"
fi
