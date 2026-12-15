"""Extract Sail base control-flow, immediate ALU, load/store, and decoder prefix slices."""

from pathlib import Path
import re
import sys


def unique_block(text: str, marker: str) -> str:
    if text.count(marker) != 1:
        raise ValueError(f"expected unique {marker!r}, found {text.count(marker)}")
    start = text.index(marker)
    return text[start:text.index("\n\n", start)]


def main() -> None:
    model = Path(sys.argv[1])
    insts = (model / "InstsEnd.lean").read_text()
    step = (model / "Step.lean").read_text()
    mem = (model / "Mem.lean").read_text()
    vmem = (model / "Vmem.lean").read_text()
    vmem_utils = (model / "VmemUtils.lean").read_text()
    sys_control = (model / "SysControl.lean").read_text()
    pm_utils = (model / "PmUtils.lean").read_text()
    split_utils = (model / "SplitAccessUtils.lean").read_text()
    platform_cfg = (model / "PlatformConfig.lean").read_text()
    regs = (model / "Regs.lean").read_text()

    reg_backwards = unique_block(platform_cfg, "\ndef encdec_reg_backwards ").lstrip("\n")
    reg_matches = unique_block(regs, "\ndef encdec_reg_backwards_matches ").lstrip("\n")

    dec_start = insts.index(
        "noncomputable def encdec_backwards (arg_ : (BitVec 32)) : SailM instruction := do\n"
    )
    dec_body_start = insts.index("\n", dec_start)
    store_pos = insts.index("(STORE\n", dec_body_start)
    dec_end = insts.index("| none =>", store_pos) + len("| none =>")
    dec_clauses = insts[dec_body_start:dec_end]
    if dec_clauses.count("match (← do") != 22 or dec_clauses.count("| none =>") != 22:
        raise ValueError(
            f"unexpected decoder prefix counts: match={dec_clauses.count('match (← do')}, "
            f"none={dec_clauses.count('| none =>')}"
        )

    exec_names = [
        "execute_UTYPE",
        "execute_ITYPE",
        "execute_BTYPE",
        "execute_JAL",
        "execute_JALR",
        "execute_LOAD",
        "execute_STORE",
    ]
    exec_blocks = {name: unique_block(insts, f"\ndef {name} ").lstrip("\n") for name in exec_names}

    prepare_lines = [
        line.strip()
        for line in step.splitlines()
        if line.strip() == "writeReg nextPC (BitVec.addInt (← readReg PC) 4)"
    ]
    if len(prepare_lines) != 1:
        raise ValueError("expected unique nextPC prepare line in Step.lean")

    mem_blocks = {
        name: unique_block(mem, f"\ndef {name} ").lstrip("\n")
        for name in ["mem_write_ea", "checked_mem_write", "mem_write_value_priv_meta", "mem_write_value"]
    }
    vmem_blocks = {
        name: unique_block(vmem_utils, f"\ndef {name} ").lstrip("\n")
        for name in [
            "default_access_info",
            "is_vmem_active",
            "transform_effective_address",
            "get_transformed_data_addr",
            "exception_vaddr",
            "translate_and_read_value",
            "vmem_read_addr",
            "vmem_read_explicit",
            "vmem_read",
            "translate_and_write_value",
            "vmem_write_addr",
            "vmem_write_explicit",
            "vmem_write",
        ]
    }
    satp_mode_blk = unique_block(vmem, "\ndef satp_mode ").lstrip("\n")
    eff_priv_blk = unique_block(sys_control, "\ndef effectivePrivilege ").lstrip("\n")
    get_pmm_blk = unique_block(pm_utils, "\ndef get_pmm ").lstrip("\n")
    pmm_app_blk = unique_block(pm_utils, "\ndef is_pmm_applicable ").lstrip("\n")
    get_pmlen_blk = unique_block(pm_utils, "\ndef get_pmlen ").lstrip("\n")
    aligned_blk = unique_block(split_utils, "\ndef is_aligned_vaddr ").lstrip("\n")
    split_page_blk = unique_block(split_utils, "\ndef split_on_page_boundary ").lstrip("\n")

    print(
        """import LeanRV32D.BaseInsts
import LeanRV32D.ZicfilpRegs
import LeanRV32D.ZicbopInsts
import LeanRV32D.ZihintntlTypes
import LeanRV32D.Mem
import LeanRV32D.VmemUtils
import Lean

set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions.CtrlMem
open ExecutionResult instruction rop iop sop bop uop regidx extension
open Register ExceptionType MemoryAccessType page_based_mem_type mem_payload
open Splittability physaddr virtaddr AccessInfo MemoryTriggerPayload trigger_addr_type write_kind
open SATPMode HGATPMode Privilege Architecture Ext_DataAddr_Check"""
    )

    print("namespace Orig")
    for name in exec_names:
        print(exec_blocks[name])
    print(
        "def decodePrefix22 (currentlyEnabled : extension → SailM Bool) "
        "(tail : SailM instruction) (arg_ : BitVec 32) : SailM instruction := do"
        + dec_clauses
        + " tail"
        + ")" * 21
    )
    print("def prepare4 : SailM Unit := do\n  " + prepare_lines[0] + "\n  pure ()")
    print("end Orig\n")

    print(
        """section
local instance {width : Nat} : BEq (BitVec width) := ⟨fun left right => left.toNat == right.toNat⟩
local instance : BEq regidx := ⟨fun left right => match left, right with
  | .Regidx lhs, .Regidx rhs => lhs.toNat == rhs.toNat⟩
local instance : BEq Int := ⟨fun left right => @decide (left = right) (Int.decEq left right)⟩
local instance : BEq physaddr := ⟨fun left right => match left, right with
  | .Physaddr lhs, .Physaddr rhs => lhs == rhs⟩"""
    )

    print(reg_backwards.replace("def encdec_reg_backwards ", "def strict_encdec_reg_backwards "))
    print(reg_matches.replace("def encdec_reg_backwards_matches ", "def strict_encdec_reg_backwards_matches "))
    strict_dec = re.sub(
        r"\bencdec_reg_backwards_matches\b", "strict_encdec_reg_backwards_matches", dec_clauses
    )
    strict_dec = re.sub(r"\bencdec_reg_backwards\b", "strict_encdec_reg_backwards", strict_dec)
    print(
        "def decodePrefix22 (currentlyEnabled : extension → SailM Bool) "
        "(tail : SailM instruction) (arg_ : BitVec 32) : SailM instruction := do"
        + strict_dec
        + " tail"
        + ")" * 21
    )

    print(
        """def prepareStep (stride : Int) : SailM Unit := do
  writeReg nextPC (BitVec.addInt (← readReg PC) stride)
  pure ()"""
    )

    print(exec_blocks["execute_UTYPE"])
    print(exec_blocks["execute_ITYPE"])
    print(
        exec_blocks["execute_BTYPE"].replace(
            "def execute_BTYPE ", "def btypeProfile (jump_to : BitVec 32 → SailM ExecutionResult) "
        )
    )
    print(
        exec_blocks["execute_JAL"].replace(
            "def execute_JAL ", "def jalProfile (jump_to : BitVec 32 → SailM ExecutionResult) "
        )
    )
    print(
        exec_blocks["execute_JALR"].replace(
            "def execute_JALR ",
            "def jalrProfile (jump_to : BitVec 32 → SailM ExecutionResult) "
            "(update_elp_state : regidx → SailM Unit) ",
        )
    )
    print(
        exec_blocks["execute_LOAD"].replace(
            "def execute_LOAD ",
            "def loadProfile (vmem_read : regidx → BitVec 32 → (width : Nat) → "
            "MemoryAccessType mem_payload → Bool → Bool → Bool → "
            "SailM (Result (BitVec (8 * width)) ExecutionResult)) ",
        )
    )
    print(
        exec_blocks["execute_STORE"].replace(
            "def execute_STORE ",
            "def storeProfile (vmem_write : regidx → BitVec 32 → (width : Nat) → "
            "BitVec (8 * width) → MemoryAccessType mem_payload → Bool → Bool → Bool → "
            "SailM (Result Bool ExecutionResult)) ",
        )
    )

    print(
        """abbrev Access := MemoryAccessType mem_payload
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
    print(
        get_pmm_blk.replace("def get_pmm ", "def strictGetPmm ").replace(
            "(currentlyEnabled Ext_S)", "enabledS"
        )
    )
    print(
        pmm_app_blk.replace("def is_pmm_applicable ", "def strictIsPmmApplicable ")
    )
    print(
        get_pmlen_blk.replace("def get_pmlen ", "def strictGetPmlen ")
        .replace("(is_pmm_applicable ", "(strictIsPmmApplicable ")
        .replace("(get_pmm ", "(strictGetPmm ")
    )
    print(
        vmem_blocks["default_access_info"]
        .replace("def default_access_info ", "def strictDefaultAccessInfo ")
        .replace("(effectivePrivilege ", "(strictEffectivePrivilege ")
        .replace("(get_pmlen ", "(strictGetPmlen ")
    )
    print(
        satp_mode_blk.replace("def satp_mode ", "def strictSatpMode ").replace(
            "(currentlyEnabled Ext_S)", "enabledS"
        )
    )
    print(
        vmem_blocks["is_vmem_active"]
        .replace("def is_vmem_active ", "def strictIsVmemActive ")
        .replace("(satp_mode ", "(strictSatpMode ")
    )
    print(
        vmem_blocks["transform_effective_address"]
        .replace("def transform_effective_address ", "def strictTransformEA ")
        .replace("(satp_mode ", "(strictSatpMode ")
    )
    print(
        vmem_blocks["get_transformed_data_addr"]
        .replace("def get_transformed_data_addr ", "def strictGetTransformedDataAddr ")
        .replace("(transform_effective_address ", "(strictTransformEA ")
    )
    print(
        vmem_blocks["exception_vaddr"]
        .replace("def exception_vaddr ", "def strictExceptionVaddr ")
        .replace("(is_vmem_active ", "(strictIsVmemActive ")
    )
    print(aligned_blk.replace("def is_aligned_vaddr ", "def strictIsAlignedVaddr "))
    print(split_page_blk.replace("def split_on_page_boundary ", "def strictSplitOnPage "))

    print(
        mem_blocks["mem_write_ea"]
        .replace(
            "def mem_write_ea ",
            "def memWriteEA (check_pma_with_pmp_priority : CheckPmaPmp) (split_misaligned : SplitFn) "
            "(pmpCheck : Check) (within_mmio_writable : IsIO) (write_ram_ea : RamWriteEA) ",
        )
    )
    print(
        mem_blocks["checked_mem_write"]
        .replace(
            "def checked_mem_write ",
            "def checkedMemWrite (check_pma_with_pmp_priority : CheckPmaPmp) (split_misaligned : SplitFn) "
            "(pmpCheck : Check) (within_mmio_writable : IsIO) (mmio_write : IOWrite) (write_ram : RamWrite) ",
        )
    )
    print(
        mem_blocks["mem_write_value_priv_meta"].replace(
            "def mem_write_value_priv_meta ",
            "def memWriteValuePrivMeta (checked_mem_write : physaddr → (width : Nat) → BitVec (8 * width) → "
            "Access → page_based_mem_type → Privilege → Unit → Bool → Bool → Bool → "
            "SailM (Result Bool (physaddr × ExceptionType))) ",
        )
    )
    print(
        mem_blocks["mem_write_value"]
        .replace(
            "def mem_write_value ",
            "def memWriteValue (checked_mem_write : physaddr → (width : Nat) → BitVec (8 * width) → "
            "Access → page_based_mem_type → Privilege → Unit → Bool → Bool → Bool → "
            "SailM (Result Bool (physaddr × ExceptionType))) ",
        )
        .replace("(mem_write_value_priv_meta ", "(memWriteValuePrivMeta checked_mem_write ")
    )

    print(
        vmem_blocks["translate_and_read_value"]
        .replace(
            "def translate_and_read_value ",
            "def translateAndRead (translateAddr : Translate) (mem_read : MemReadFn) ",
        )
        .replace("(exception_vaddr ", "(strictExceptionVaddr ")
    )
    print(
        vmem_blocks["vmem_read_addr"]
        .replace(
            "def vmem_read_addr ",
            "def vmemReadAddr (triggerBefore : TriggerBefore) (triggerAfter : TriggerAfter) "
            "(load_reservation : LoadRes) (translateAddr : Translate) (mem_read : MemReadFn) ",
        )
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
        .replace(
            "def vmem_read_explicit ",
            "def vmemReadExplicit (triggerBefore : TriggerBefore) (triggerAfter : TriggerAfter) "
            "(load_reservation : LoadRes) (translateAddr : Translate) (mem_read : MemReadFn) ",
        )
        .replace("(get_transformed_data_addr ", "(strictGetTransformedDataAddr ")
        .replace("(transform_effective_address ", "(strictTransformEA ")
        .replace("(vmem_read_addr ", "(vmemReadAddr triggerBefore triggerAfter load_reservation translateAddr mem_read ")
    )
    print(
        vmem_blocks["vmem_read"]
        .replace(
            "def vmem_read ",
            "def vmemRead (triggerBefore : TriggerBefore) (triggerAfter : TriggerAfter) "
            "(load_reservation : LoadRes) (translateAddr : Translate) (mem_read : MemReadFn) ",
        )
        .replace("(default_access_info ", "(strictDefaultAccessInfo ")
        .replace("(vmem_read_explicit ", "(vmemReadExplicit triggerBefore triggerAfter load_reservation translateAddr mem_read ")
    )

    print(
        vmem_blocks["translate_and_write_value"]
        .replace(
            "def translate_and_write_value ",
            "def translateAndWrite (match_reservation : MatchRes) (translateAddr : Translate) "
            "(phys_access_check : CheckPmaPmp) (mem_write_ea : MemWriteEAFn) (mem_write_value : MemWriteFn) ",
        )
        .replace("(exception_vaddr ", "(strictExceptionVaddr ")
    )
    print(
        vmem_blocks["vmem_write_addr"]
        .replace(
            "def vmem_write_addr ",
            "def vmemWriteAddr (triggerBefore : TriggerBefore) (match_reservation : MatchRes) "
            "(translateAddr : Translate) (phys_access_check : CheckPmaPmp) "
            "(mem_write_ea : MemWriteEAFn) (mem_write_value : MemWriteFn) ",
        )
        .replace("match_memory_trigger_before ", "triggerBefore ")
        .replace("(is_aligned_vaddr ", "(strictIsAlignedVaddr ")
        .replace("(split_on_page_boundary ", "(strictSplitOnPage ")
        .replace("(is_vmem_active ", "(strictIsVmemActive ")
        .replace("(transform_effective_address ", "(strictTransformEA ")
        .replace(
            "(translate_and_write_value ",
            "(translateAndWrite match_reservation translateAddr phys_access_check mem_write_ea mem_write_value ",
        )
    )
    print(
        vmem_blocks["vmem_write_explicit"]
        .replace(
            "def vmem_write_explicit ",
            "def vmemWriteExplicit (triggerBefore : TriggerBefore) (match_reservation : MatchRes) "
            "(translateAddr : Translate) (phys_access_check : CheckPmaPmp) "
            "(mem_write_ea : MemWriteEAFn) (mem_write_value : MemWriteFn) ",
        )
        .replace("(get_transformed_data_addr ", "(strictGetTransformedDataAddr ")
        .replace("(transform_effective_address ", "(strictTransformEA ")
        .replace(
            "(vmem_write_addr ",
            "(vmemWriteAddr triggerBefore match_reservation translateAddr phys_access_check mem_write_ea mem_write_value ",
        )
    )
    print(
        vmem_blocks["vmem_write"]
        .replace(
            "def vmem_write ",
            "def vmemWrite (triggerBefore : TriggerBefore) (match_reservation : MatchRes) "
            "(translateAddr : Translate) (phys_access_check : CheckPmaPmp) "
            "(mem_write_ea : MemWriteEAFn) (mem_write_value : MemWriteFn) ",
        )
        .replace("(default_access_info ", "(strictDefaultAccessInfo ")
        .replace(
            "(vmem_write_explicit ",
            "(vmemWriteExplicit triggerBefore match_reservation translateAddr phys_access_check mem_write_ea mem_write_value ",
        )
    )

    print(
        """end

def prepare4Orig := prepareStep 4
def btypeOrig := btypeProfile Functions.jump_to
def jalOrig := jalProfile Functions.jump_to
def jalrOrig := jalrProfile Functions.jump_to Functions.update_elp_state
def loadOrig := loadProfile Functions.vmem_read
def storeOrig := storeProfile Functions.vmem_write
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
    (``Functions.encdec_reg_backwards, ``strict_encdec_reg_backwards),
    (``Functions.encdec_reg_backwards_matches, ``strict_encdec_reg_backwards_matches),
    (``Orig.decodePrefix22, ``decodePrefix22),
    (``Orig.prepare4, ``prepare4Orig),
    (``Orig.execute_UTYPE, ``execute_UTYPE),
    (``Orig.execute_ITYPE, ``execute_ITYPE),
    (``Orig.execute_BTYPE, ``btypeOrig),
    (``Orig.execute_JAL, ``jalOrig),
    (``Orig.execute_JALR, ``jalrOrig),
    (``Orig.execute_LOAD, ``loadOrig),
    (``Orig.execute_STORE, ``storeOrig),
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
