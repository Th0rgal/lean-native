"""Extract Sail virtual-memory and data-write helper slices into LeanRV32D.Functions.CtrlMem."""

from pathlib import Path
import sys


def unique_block(text: str, marker: str) -> str:
    if text.count(marker) != 1:
        raise ValueError(f"expected unique {marker!r}, found {text.count(marker)}")
    start = text.index(marker)
    return text[start:text.index("\n\n", start)]


def main() -> None:
    model = Path(sys.argv[1])
    mem = (model / "Mem.lean").read_text()
    vmem = (model / "Vmem.lean").read_text()
    vmem_utils = (model / "VmemUtils.lean").read_text()
    sys_control = (model / "SysControl.lean").read_text()
    pm_utils = (model / "PmUtils.lean").read_text()
    split_utils = (model / "SplitAccessUtils.lean").read_text()

    mem_blocks = {
        name: unique_block(mem, f"\ndef {name} ").lstrip("\n")
        for name in ["mem_write_ea", "checked_mem_write", "mem_write_value_priv_meta", "mem_write_value"]
    }
    vmem_names = [
        "default_access_info", "is_vmem_active", "transform_effective_address",
        "get_transformed_data_addr", "exception_vaddr", "translate_and_read_value",
        "vmem_read_addr", "vmem_read_explicit", "vmem_read",
        "translate_and_write_value", "vmem_write_addr", "vmem_write_explicit", "vmem_write",
    ]
    vmem_blocks = {n: unique_block(vmem_utils, f"\ndef {n} ").lstrip("\n") for n in vmem_names}
    satp_mode_blk = unique_block(vmem, "\ndef satp_mode ").lstrip("\n")
    eff_priv_blk = unique_block(sys_control, "\ndef effectivePrivilege ").lstrip("\n")
    get_pmm_blk = unique_block(pm_utils, "\ndef get_pmm ").lstrip("\n")
    pmm_app_blk = unique_block(pm_utils, "\ndef is_pmm_applicable ").lstrip("\n")
    get_pmlen_blk = unique_block(pm_utils, "\ndef get_pmlen ").lstrip("\n")
    aligned_blk = unique_block(split_utils, "\ndef is_aligned_vaddr ").lstrip("\n")
    split_page_blk = unique_block(split_utils, "\ndef split_on_page_boundary ").lstrip("\n")

    print(
        """import SailCtrl
import Lean

set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions.CtrlMem
open ExecutionResult instruction regidx extension
open Register ExceptionType MemoryAccessType page_based_mem_type mem_payload
open Splittability physaddr virtaddr AccessInfo MemoryTriggerPayload trigger_addr_type write_kind
open SATPMode HGATPMode Privilege Architecture Ext_DataAddr_Check

section
local instance {width : Nat} : BEq (BitVec width) := ⟨fun left right => left.toNat == right.toNat⟩
local instance : BEq regidx := ⟨fun left right => match left, right with
  | .Regidx lhs, .Regidx rhs => lhs.toNat == rhs.toNat⟩
local instance : BEq Int := ⟨fun left right => @decide (left = right) (Int.decEq left right)⟩
local instance : BEq physaddr := ⟨fun left right => match left, right with
  | .Physaddr lhs, .Physaddr rhs => lhs == rhs⟩

abbrev Access := MemoryAccessType mem_payload
abbrev Check := physaddr → Nat → Access → Privilege → SailM (Option ExceptionType)
abbrev CheckPmaPmp := Access → page_based_mem_type → Privilege → physaddr → Nat → Bool →
  SailM (Result Phys_Mem_Access_Info ExceptionType)
abbrev SplitFn := physaddr → Nat → Nat → Splittability → SailM (Int × Int)
abbrev IsIO := physaddr → Nat → SailM Bool
abbrev IOWrite := physaddr → (width : Nat) → BitVec (8 * width) → SailM (Result Bool (physaddr × ExceptionType))
abbrev RamWrite := write_kind → Access → physaddr → (width : Nat) → BitVec (8 * width) → Unit → SailM Bool
abbrev RamWriteEA := write_kind → Access → physaddr → Nat → SailM Unit
abbrev TriggerBefore := Privilege → MemoryTriggerPayload → Bool →
  SailM (Option (Trig_Action × Nat × BitVec 32 × Bool))
abbrev TriggerAfter := Privilege → MemoryTriggerPayload → Bool → SailM Unit
abbrev LoadRes := BitVec 34 → Nat → SailM Unit
abbrev MatchRes := BitVec 34 → Bool
abbrev Translate := virtaddr → Access → Privilege →
  SailM (Result (physaddr × page_based_mem_type × Unit) (ExceptionContext × Unit))
abbrev MemReadFn := Access → page_based_mem_type → Privilege → physaddr → (width : Nat) → Bool → Bool → Bool →
  SailM (Result (BitVec (8 * width)) (physaddr × ExceptionType))
abbrev MemWriteEAFn := physaddr → Nat → Privilege → Access → page_based_mem_type → Bool → Bool → Bool →
  SailM (Result Unit (physaddr × ExceptionType))
abbrev MemWriteFn := physaddr → (width : Nat) → BitVec (8 * width) → Privilege → Access →
  page_based_mem_type → Bool → Bool → Bool → SailM (Result Bool (physaddr × ExceptionType))

def enabledS : SailM Bool := do
  pure (true && (((_get_Misa_S (← readReg misa)) == 1#1) && true))"""
    )

    print(eff_priv_blk.replace("def effectivePrivilege ", "def strictEffectivePrivilege "))
    print(get_pmm_blk.replace("def get_pmm ", "def strictGetPmm ").replace("(currentlyEnabled Ext_S)", "enabledS"))
    print(pmm_app_blk.replace("def is_pmm_applicable ", "def strictIsPmmApplicable "))
    print(get_pmlen_blk.replace("def get_pmlen ", "def strictGetPmlen ").replace("(is_pmm_applicable ", "(strictIsPmmApplicable ").replace("(get_pmm ", "(strictGetPmm "))
    print(vmem_blocks["default_access_info"].replace("def default_access_info ", "def strictDefaultAccessInfo ").replace("(effectivePrivilege ", "(strictEffectivePrivilege ").replace("(get_pmlen ", "(strictGetPmlen "))
    print(satp_mode_blk.replace("def satp_mode ", "def strictSatpMode ").replace("(currentlyEnabled Ext_S)", "enabledS"))
    print(vmem_blocks["is_vmem_active"].replace("def is_vmem_active ", "def strictIsVmemActive ").replace("(satp_mode ", "(strictSatpMode "))
    print(vmem_blocks["transform_effective_address"].replace("def transform_effective_address ", "def strictTransformEA ").replace("(satp_mode ", "(strictSatpMode "))
    print(vmem_blocks["get_transformed_data_addr"].replace("def get_transformed_data_addr ", "def strictGetTransformedDataAddr ").replace("(transform_effective_address ", "(strictTransformEA "))
    print(vmem_blocks["exception_vaddr"].replace("def exception_vaddr ", "def strictExceptionVaddr ").replace("(is_vmem_active ", "(strictIsVmemActive "))
    print(aligned_blk.replace("def is_aligned_vaddr ", "def strictIsAlignedVaddr "))
    print(split_page_blk.replace("def split_on_page_boundary ", "def strictSplitOnPage "))

    mw_args = "(check_pma_with_pmp_priority : CheckPmaPmp) (split_misaligned : SplitFn) (pmpCheck : Check) (within_mmio_writable : IsIO) "
    print(mem_blocks["mem_write_ea"].replace("def mem_write_ea ", f"def memWriteEA {mw_args}(write_ram_ea : RamWriteEA) "))
    print(mem_blocks["checked_mem_write"].replace("def checked_mem_write ", f"def checkedMemWrite {mw_args}(mmio_write : IOWrite) (write_ram : RamWrite) "))
    cmw_ty = "physaddr → (width : Nat) → BitVec (8 * width) → Access → page_based_mem_type → Privilege → Unit → Bool → Bool → Bool → SailM (Result Bool (physaddr × ExceptionType))"
    print(mem_blocks["mem_write_value_priv_meta"].replace("def mem_write_value_priv_meta ", f"def memWriteValuePrivMeta (checked_mem_write : {cmw_ty}) "))
    print(
        mem_blocks["mem_write_value"]
        .replace("def mem_write_value ", f"def memWriteValue (checked_mem_write : {cmw_ty}) ")
        .replace("(mem_write_value_priv_meta ", "(memWriteValuePrivMeta checked_mem_write ")
    )

    vr_sig = "(triggerBefore : TriggerBefore) (triggerAfter : TriggerAfter) (load_reservation : LoadRes) (translateAddr : Translate) (mem_read : MemReadFn) "
    vr_call = "triggerBefore triggerAfter load_reservation translateAddr mem_read "
    print(
        vmem_blocks["translate_and_read_value"]
        .replace("def translate_and_read_value ", "def translateAndRead (translateAddr : Translate) (mem_read : MemReadFn) ")
        .replace("(exception_vaddr ", "(strictExceptionVaddr ")
    )
    print(
        vmem_blocks["vmem_read_addr"]
        .replace("def vmem_read_addr ", f"def vmemReadAddr {vr_sig}")
        .replace("match_memory_trigger_before ", "triggerBefore ")
        .replace("match_memory_trigger_after ", "triggerAfter ")
        .replace("(is_aligned_vaddr ", "(strictIsAlignedVaddr ")
        .replace("(split_on_page_boundary ", "(strictSplitOnPage ")
        .replace("(is_vmem_active ", "(strictIsVmemActive ")
        .replace("(transform_effective_address ", "(strictTransformEA ")
        .replace("(translate_and_read_value ", "(translateAndRead translateAddr mem_read ")
    )
    print(
        vmem_blocks["vmem_read_explicit"]
        .replace("def vmem_read_explicit ", f"def vmemReadExplicit {vr_sig}")
        .replace("(get_transformed_data_addr ", "(strictGetTransformedDataAddr ")
        .replace("(transform_effective_address ", "(strictTransformEA ")
        .replace("(vmem_read_addr ", f"(vmemReadAddr {vr_call}")
    )
    print(
        vmem_blocks["vmem_read"]
        .replace("def vmem_read ", f"def vmemRead {vr_sig}")
        .replace("(default_access_info ", "(strictDefaultAccessInfo ")
        .replace("(vmem_read_explicit ", f"(vmemReadExplicit {vr_call}")
    )

    vw_sig = "(triggerBefore : TriggerBefore) (match_reservation : MatchRes) (translateAddr : Translate) (phys_access_check : CheckPmaPmp) (mem_write_ea : MemWriteEAFn) (mem_write_value : MemWriteFn) "
    vw_call = "triggerBefore match_reservation translateAddr phys_access_check mem_write_ea mem_write_value "
    print(
        vmem_blocks["translate_and_write_value"]
        .replace("def translate_and_write_value ", "def translateAndWrite (match_reservation : MatchRes) (translateAddr : Translate) (phys_access_check : CheckPmaPmp) (mem_write_ea : MemWriteEAFn) (mem_write_value : MemWriteFn) ")
        .replace("(exception_vaddr ", "(strictExceptionVaddr ")
    )
    print(
        vmem_blocks["vmem_write_addr"]
        .replace("def vmem_write_addr ", f"def vmemWriteAddr {vw_sig}")
        .replace("match_memory_trigger_before ", "triggerBefore ")
        .replace("(is_aligned_vaddr ", "(strictIsAlignedVaddr ")
        .replace("(split_on_page_boundary ", "(strictSplitOnPage ")
        .replace("(is_vmem_active ", "(strictIsVmemActive ")
        .replace("(transform_effective_address ", "(strictTransformEA ")
        .replace("(translate_and_write_value ", "(translateAndWrite match_reservation translateAddr phys_access_check mem_write_ea mem_write_value ")
    )
    print(
        vmem_blocks["vmem_write_explicit"]
        .replace("def vmem_write_explicit ", f"def vmemWriteExplicit {vw_sig}")
        .replace("(get_transformed_data_addr ", "(strictGetTransformedDataAddr ")
        .replace("(transform_effective_address ", "(strictTransformEA ")
        .replace("(vmem_write_addr ", f"(vmemWriteAddr {vw_call}")
    )
    print(
        vmem_blocks["vmem_write"]
        .replace("def vmem_write ", f"def vmemWrite {vw_sig}")
        .replace("(default_access_info ", "(strictDefaultAccessInfo ")
        .replace("(vmem_write_explicit ", f"(vmemWriteExplicit {vw_call}")
    )

    print(
        """end

def memWriteEAOrig := memWriteEA Functions.check_pma_with_pmp_priority Functions.split_misaligned
  Functions.pmpCheck Functions.within_mmio_writable Functions.write_ram_ea
def checkedMemWriteOrig := checkedMemWrite Functions.check_pma_with_pmp_priority Functions.split_misaligned
  Functions.pmpCheck Functions.within_mmio_writable Functions.mmio_write Functions.write_ram
def memWriteValueOrig := memWriteValue (checkedMemWrite Functions.check_pma_with_pmp_priority
  Functions.split_misaligned Functions.pmpCheck Functions.within_mmio_writable Functions.mmio_write Functions.write_ram)
def vmemReadOrig := vmemRead Functions.match_memory_trigger_before Functions.match_memory_trigger_after
  _root_.load_reservation Functions.translateAddr Functions.mem_read
def vmemWriteOrig := vmemWrite Functions.match_memory_trigger_before _root_.match_reservation
  Functions.translateAddr Functions.phys_access_check Functions.mem_write_ea Functions.mem_write_value

open Lean Elab Command in
run_cmd do
  let checks := [
    (``Functions.effectivePrivilege, ``strictEffectivePrivilege),
    (``Functions.get_pmm, ``strictGetPmm),
    (``Functions.get_pmlen, ``strictGetPmlen),
    (``Functions.default_access_info, ``strictDefaultAccessInfo),
    (``Functions.satp_mode, ``strictSatpMode),
    (``Functions.is_vmem_active, ``strictIsVmemActive),
    (``Functions.get_transformed_data_addr, ``strictGetTransformedDataAddr),
    (``Functions.is_aligned_vaddr, ``strictIsAlignedVaddr),
    (``Functions.split_on_page_boundary, ``strictSplitOnPage),
    (``Functions.mem_write_ea, ``memWriteEAOrig),
    (``Functions.checked_mem_write, ``checkedMemWriteOrig),
    (``Functions.mem_write_value, ``memWriteValueOrig),
    (``Functions.vmem_read, ``vmemReadOrig),
    (``Functions.vmem_write, ``vmemWriteOrig)
  ]
  for (lhs, rhs) in checks do
    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst lhs) (mkConst rhs)
      | throwError "kernel equality failed between {lhs} and {rhs}"
    logInfo m!"kernel equality verified: {lhs} == {rhs}"

end LeanRV32D.Functions.CtrlMem"""
    )


if __name__ == "__main__":
    main()
