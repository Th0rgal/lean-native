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
for f in verification/rv32-sail/SignerUnified.lean verification/rv32-sail/SignerStep.lean verification/rv32-sail/SignerDecode.lean verification/rv32-sail/SignerFetch.lean verification/rv32-sail/SignerWindow.lean; do
  lines=$(wc -l < "$f")
  (( lines <= 350 )) || { echo "$f exceeds 350 LOC ($lines)" >&2; exit 1; }
  ! grep -Eq '\b(sorry|native_decide)\b' "$f" || { echo "Forbidden sorry/native_decide in $f" >&2; exit 1; }
done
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
a53618a59a3bec4611aa19390359919ec9da0dead2aeac3473d13728f609e718  LeanRV32D/Mem.lean
f502f09d09c1c3b0e7bbb5acfc588a92a4a65deb6d2f555b3a083905eafbc025  LeanRV32D/Vmem.lean
581553a4a9fe4367d336b140dac61a435b11d9e64cf4972ec0c559921c7a66f0  LeanRV32D/VmemUtils.lean
21c7bd6497335416c815476edcfa3eee31818671ac9a2f3f77d63af69e95d542  LeanRV32D/SysControl.lean
38378a9f611c0702bf58cc0c54597a9a5eb8e74b9b5cbb0fae0f3bd8f8142f48  LeanRV32D/PmUtils.lean
3eb68da04ab77284dce42894857b4195fcb1481578a01b9a98ef633acc7afa92  LeanRV32D/SplitAccessUtils.lean
d95cf054d057e9dc6d02c6d0a1bea7b42a9c7b272fad9e6efc25691b72b96fa2  LeanRV32D/PmpControl.lean
a48267bf7e74b834396d330aa352d416bdb05e7579417ef725b89f64e566fabe  LeanRV32D/PmpRegs.lean
26ae82512c51f8cbe4e3e686b729a9f2ca6c4f9d8f336b5b74f4856203cffc61  LeanRV32D/Pma.lean
21631459881474673aead71c1933d945f4901e6e9490172125e4c2124f93c0ca  LeanRV32D/MemUtils.lean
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
  lake build LeanRV32D.BaseInsts LeanRV32D.ZicfilpRegs LeanRV32D.ZicbopInsts LeanRV32D.ZihintntlTypes LeanRV32D.Mem LeanRV32D.Vmem LeanRV32D.VmemUtils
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
python3 -B scripts/extract_rv32_sail_ctrl_mem.py "$model/LeanRV32D" > "$work/SailCtrlMem.lean"
(cd "$work" && lean -DwarningAsError=true -o SailCtrlMem.olean SailCtrlMem.lean)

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
for f in SchedulerTrace ScheduledMemory SchedulerProfile FetchExecution CompressedExec CompressedRefinement Refinement MixedCertificate ControlFlow DataMemory SignerUnified SignerStep SignerDecode SignerFetch SignerWindow; do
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
    ``executeBase, ``SignerSail.Step, ``SignerSail.Retires, ``SignerSail.Retires.append, ``rtype_runs,
    ``MapsBase, ``executeBase_maps, ``MapsMemBase, ``MapsStackRvc,
    ``CoveredBase32, ``CoveredRvc16, ``CoveredAt, ``DataBounds,
    ``refine_step, ``refine_run,
    ``pureOpt, ``pureOpt_eq_some, ``decodePrefix22_tail, ``decodeCompressed_tail,
    ``sailDecode32, ``sailDecode16, ``regOf, ``index_regOf,
    ``checkBase32Inst, ``checkBase32Inst_sound, ``checkRvc16Inst, ``checkRvc16Inst_sound,
    ``checkAt, ``checkAt_sound,
    ``signerDataConfig, ``signerDataWindow, ``signerDataWritable,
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

if (( $# )); then
  cd "$caller"
  export RV32_SAIL_PATH="$LEAN_PATH"
  unset LEAN_PATH
  "$@"
fi
