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
    mul_pos = insts.index("(MUL\n", dec_body_start)
    dec37_end = insts.index("| none =>", mul_pos) + len("| none =>")
    dec_clauses37 = insts[dec_body_start:dec37_end]
    if dec_clauses37.count("match (← do") != 37 or dec_clauses37.count("| none =>") != 37:
        raise ValueError("unexpected 37-clause MUL decoder prefix counts")

    exec_names = [
        "execute_UTYPE",
        "execute_ITYPE",
        "execute_BTYPE",
        "execute_JAL",
        "execute_JALR",
        "execute_LOAD",
        "execute_STORE",
        "execute_MUL",
    ]
    exec_blocks = {name: unique_block(insts, f"\ndef {name} ").lstrip("\n") for name in exec_names}

    prepare_lines = [
        line.strip()
        for line in step.splitlines()
        if line.strip() == "writeReg nextPC (BitVec.addInt (← readReg PC) 4)"
    ]
    if len(prepare_lines) != 1:
        raise ValueError("expected unique nextPC prepare line in Step.lean")

    print(
        """import LeanRV32D.BaseInsts
import LeanRV32D.ZicfilpRegs
import LeanRV32D.ZicbopInsts
import LeanRV32D.ZihintntlTypes
import LeanRV32D.ZaamoInsts
import LeanRV32D.MextInsts
import LeanRV32D.Mem
import LeanRV32D.VmemUtils
import Lean

set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions.CtrlMem
open ExecutionResult instruction rop ropw iop sop sopw bop uop regidx extension
open Register ExceptionType MemoryAccessType page_based_mem_type mem_payload"""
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
    print(
        "def decodePrefix37 (currentlyEnabled : extension → SailM Bool) "
        "(tail : SailM instruction) (arg_ : BitVec 32) : SailM instruction := do"
        + dec_clauses37
        + " tail"
        + ")" * 36
    )
    print("def prepare4 : SailM Unit := do\n  " + prepare_lines[0] + "\n  pure ()")
    print("end Orig\n")

    print(
        """section
local instance {width : Nat} : BEq (BitVec width) := ⟨fun left right => left.toNat == right.toNat⟩
local instance : BEq regidx := ⟨fun left right => match left, right with
  | .Regidx lhs, .Regidx rhs => lhs.toNat == rhs.toNat⟩
local instance : BEq Int := ⟨fun left right => @decide (left = right) (Int.decEq left right)⟩"""
    )

    print(reg_backwards.replace("def encdec_reg_backwards ", "def strict_encdec_reg_backwards "))
    print(reg_matches.replace("def encdec_reg_backwards_matches ", "def strict_encdec_reg_backwards_matches "))
    strict_dec = re.sub(
        r"\bencdec_reg_backwards_matches\b", "strict_encdec_reg_backwards_matches", dec_clauses
    )
    strict_dec = re.sub(r"\bencdec_reg_backwards\b", "strict_encdec_reg_backwards", strict_dec)
    strict_dec37 = re.sub(
        r"\bencdec_reg_backwards_matches\b", "strict_encdec_reg_backwards_matches", dec_clauses37
    )
    strict_dec37 = re.sub(r"\bencdec_reg_backwards\b", "strict_encdec_reg_backwards", strict_dec37)
    print(
        "def decodePrefix22 (currentlyEnabled : extension → SailM Bool) "
        "(tail : SailM instruction) (arg_ : BitVec 32) : SailM instruction := do"
        + strict_dec
        + " tail"
        + ")" * 21
    )
    print(
        "def decodePrefix37 (currentlyEnabled : extension → SailM Bool) "
        "(amo_encoding_valid : Nat → amoop → regidx → regidx → SailM Bool) "
        "(virtual_memory_supported : Unit → SailM Bool) "
        "(tail : SailM instruction) (arg_ : BitVec 32) : SailM instruction := do"
        + strict_dec37
        + " tail"
        + ")" * 36
    )

    print(
        """def prepareStep (stride : Int) : SailM Unit := do
  writeReg nextPC (BitVec.addInt (← readReg PC) stride)
  pure ()"""
    )

    print(exec_blocks["execute_UTYPE"])
    print(exec_blocks["execute_ITYPE"])
    print(exec_blocks["execute_MUL"])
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
        """end

def prepare4Orig := prepareStep 4
def decodePrefix37Orig (currentlyEnabled : extension → SailM Bool) :=
  decodePrefix37 currentlyEnabled Functions.amo_encoding_valid Functions.virtual_memory_supported
def btypeOrig := btypeProfile Functions.jump_to
def jalOrig := jalProfile Functions.jump_to
def jalrOrig := jalrProfile Functions.jump_to Functions.update_elp_state
def loadOrig := loadProfile Functions.vmem_read
def storeOrig := storeProfile Functions.vmem_write

open Lean Elab Command in
run_cmd do
  let checks := [
    (``Functions.encdec_reg_backwards, ``strict_encdec_reg_backwards),
    (``Functions.encdec_reg_backwards_matches, ``strict_encdec_reg_backwards_matches),
    (``Orig.decodePrefix22, ``decodePrefix22),
    (``Orig.decodePrefix37, ``decodePrefix37Orig),
    (``Orig.prepare4, ``prepare4Orig),
    (``Orig.execute_UTYPE, ``execute_UTYPE),
    (``Orig.execute_ITYPE, ``execute_ITYPE),
    (``Orig.execute_MUL, ``execute_MUL),
    (``Orig.execute_BTYPE, ``btypeOrig),
    (``Orig.execute_JAL, ``jalOrig),
    (``Orig.execute_JALR, ``jalrOrig),
    (``Orig.execute_LOAD, ``loadOrig),
    (``Orig.execute_STORE, ``storeOrig)
  ]
  for (lhs, rhs) in checks do
    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst lhs) (mkConst rhs)
      | throwError "kernel equality failed between {lhs} and {rhs}"
    logInfo m!"kernel equality verified: {lhs} == {rhs}"

end LeanRV32D.Functions.CtrlMem"""
    )


if __name__ == "__main__":
    main()
