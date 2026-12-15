"""Extract the pinned Sail RV32C decoder prefix, prepareHalf, execute_C_*, and branch/jump executors."""

from pathlib import Path
import re
import sys

C_OPS = [
    'C_ADDI', 'C_LI', 'C_ADDI16SP', 'C_LUI', 'C_SRLI', 'C_ANDI',
    'C_SUB', 'C_XOR', 'C_OR', 'C_AND', 'C_J', 'C_BEQZ', 'C_BNEZ',
    'C_SLLI', 'C_LWSP', 'C_SWSP', 'C_LW', 'C_SW', 'C_JR', 'C_MV', 'C_ADD',
]


def unique_block(text: str, marker: str) -> str:
    if text.count(marker) != 1:
        raise ValueError(f'expected unique {marker.strip()}')
    start = text.index(marker)
    return text[start:text.index('\n\n', start)]


def main() -> None:
    model = Path(sys.argv[1])
    source = (model / 'InstsEnd.lean').read_text()
    step = (model / 'Step.lean').read_text().splitlines()

    start = source.index('noncomputable def encdec_compressed_backwards (arg_ : (BitVec 16)) : SailM instruction := do\n')
    start = source.index('\n', start)
    cmv = source.index('(C_MV', start)
    cadd = source.index('(C_ADD\n', cmv)
    end = source.index('| none =>', cadd) + len('| none =>')
    body = source[start:end]
    if body.count('match (← do') != 30 or body.count('| none =>') != 30:
        raise ValueError('unexpected Sail compressed decoder prefix')

    strict_body = re.sub(r'\bencdec_reg_backwards_matches\b', 'strict_encdec_reg_backwards_matches', body)
    strict_body = re.sub(r'\bencdec_reg_backwards\b', 'strict_encdec_reg_backwards', strict_body)

    prepare_lines = [line.strip() for line in step if line.strip() == 'writeReg nextPC (BitVec.addInt (← readReg PC) 2)']
    if len(prepare_lines) != 1:
        raise ValueError('expected unique prepareHalf line in Step.lean')

    print('''import LeanRV32D.BaseInsts
import LeanRV32D.Types
import LeanRV32D.ZicbopInsts
import LeanRV32D.ZihintntlTypes
import SailDecode
import Lean
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions
open ExecutionResult Register instruction rop iop sop uop bop regidx cregidx extension
section
local instance {width : Nat} : BEq (BitVec width) := ⟨fun left right => left.toNat == right.toNat⟩
local instance : BEq regidx := ⟨fun left right => match left, right with
  | .Regidx lhs, .Regidx rhs => lhs.toNat == rhs.toNat⟩''')

    def emit_decoder(name: str, clauses: str) -> None:
        print(f'''set_option linter.unusedVariables false in
def {name} (currentlyEnabled : extension → SailM Bool)
    (tail : SailM instruction) (arg_ : BitVec 16) : SailM instruction := do''', end='')
        print(clauses + ' tail' + ')' * 29)

    emit_decoder('decodeCompressedPrefix', strict_body)
    print(unique_block(source, '\ndef execute_UTYPE '))
    for name in ['JAL', 'BTYPE']:
        blk = unique_block(source, f'\ndef execute_{name} ')
        head = f'\ndef execute_{name} '
        rest = blk[len(head):]
        prof = 'jalProfile' if name == 'JAL' else 'btypeProfile'
        print(f'\ndef {prof} (jump_to : BitVec 32 → SailM ExecutionResult) ' + rest)

    print('end')
    emit_decoder('originalCompressedPrefix', body)
    for name in ['JAL', 'BTYPE']:
        blk = unique_block(source, f'\ndef execute_{name} ')
        print(blk.replace(f'def execute_{name} ', f'def original_execute_{name} '))

    print(f'''def prepareHalf : SailM Unit := do
  {prepare_lines[0]}
  pure ()''')

    for op in C_OPS:
        print(unique_block(source, f'\ndef execute_{op} '))

    print('''
def spec_C_ADDI (imm : BitVec 6) (rsd : regidx) : ExecutionResult :=
  .ExecuteAs (.ITYPE (sign_extend (m := 12) imm, rsd, rsd, .ADDI))
def spec_C_LI (imm : BitVec 6) (rd : regidx) : ExecutionResult :=
  .ExecuteAs (.ITYPE (sign_extend (m := 12) imm, zreg, rd, .ADDI))
def spec_C_ADDI16SP (imm : BitVec 6) : ExecutionResult :=
  .ExecuteAs (.ITYPE (sign_extend (m := 12) (imm +++ 0x0#4), sp, sp, .ADDI))
def spec_C_LUI (imm : BitVec 6) (rd : regidx) : ExecutionResult :=
  .ExecuteAs (.UTYPE (sign_extend (m := 20) imm, rd, .LUI))
def spec_C_SRLI (shamt : BitVec 6) (rsd : cregidx) : ExecutionResult :=
  .ExecuteAs (.SHIFTIOP (shamt, creg2reg_idx rsd, creg2reg_idx rsd, .SRLI))
def spec_C_ANDI (imm : BitVec 6) (rsd : cregidx) : ExecutionResult :=
  .ExecuteAs (.ITYPE (sign_extend (m := 12) imm, creg2reg_idx rsd, creg2reg_idx rsd, .ANDI))
def spec_C_SUB (rsd rs2 : cregidx) : ExecutionResult :=
  .ExecuteAs (.RTYPE (creg2reg_idx rs2, creg2reg_idx rsd, creg2reg_idx rsd, .SUB))
def spec_C_XOR (rsd rs2 : cregidx) : ExecutionResult :=
  .ExecuteAs (.RTYPE (creg2reg_idx rs2, creg2reg_idx rsd, creg2reg_idx rsd, .XOR))
def spec_C_OR (rsd rs2 : cregidx) : ExecutionResult :=
  .ExecuteAs (.RTYPE (creg2reg_idx rs2, creg2reg_idx rsd, creg2reg_idx rsd, .OR))
def spec_C_AND (rsd rs2 : cregidx) : ExecutionResult :=
  .ExecuteAs (.RTYPE (creg2reg_idx rs2, creg2reg_idx rsd, creg2reg_idx rsd, .AND))
def spec_C_J (imm : BitVec 11) : ExecutionResult :=
  .ExecuteAs (.JAL (sign_extend (m := 21) (imm +++ 0#1), zreg))
def spec_C_BEQZ (imm : BitVec 8) (rs : cregidx) : ExecutionResult :=
  .ExecuteAs (.BTYPE (sign_extend (m := 13) (imm +++ 0#1), zreg, creg2reg_idx rs, .BEQ))
def spec_C_BNEZ (imm : BitVec 8) (rs : cregidx) : ExecutionResult :=
  .ExecuteAs (.BTYPE (sign_extend (m := 13) (imm +++ 0#1), zreg, creg2reg_idx rs, .BNE))
def spec_C_SLLI (shamt : BitVec 6) (rsd : regidx) : ExecutionResult :=
  .ExecuteAs (.SHIFTIOP (shamt, rsd, rsd, .SLLI))
def spec_C_LWSP (uimm : BitVec 6) (rd : regidx) : ExecutionResult :=
  .ExecuteAs (.LOAD (zero_extend (m := 12) (uimm +++ 0b00#2), sp, rd, false, 4))
def spec_C_SWSP (uimm : BitVec 6) (rs2 : regidx) : ExecutionResult :=
  .ExecuteAs (.STORE (zero_extend (m := 12) (uimm +++ 0b00#2), rs2, sp, 4))
def spec_C_LW (uimm : BitVec 5) (rsc rdc : cregidx) : ExecutionResult :=
  .ExecuteAs (.LOAD (zero_extend (m := 12) (uimm +++ 0b00#2), creg2reg_idx rsc, creg2reg_idx rdc, false, 4))
def spec_C_SW (uimm : BitVec 5) (rsc1 rsc2 : cregidx) : ExecutionResult :=
  .ExecuteAs (.STORE (zero_extend (m := 12) (uimm +++ 0b00#2), creg2reg_idx rsc2, creg2reg_idx rsc1, 4))
def spec_C_JR (rs1 : regidx) : ExecutionResult :=
  .ExecuteAs (.JALR (zeros (n := 12), rs1, zreg))
def spec_C_MV (rd rs2 : regidx) : ExecutionResult :=
  .ExecuteAs (.RTYPE (rs2, zreg, rd, .ADD))
def spec_C_ADD (rsd rs2 : regidx) : ExecutionResult :=
  .ExecuteAs (.RTYPE (rs2, rsd, rsd, .ADD))

def executeCompressed : instruction → ExecutionResult
  | .C_ADDI (imm, rsd) => execute_C_ADDI imm rsd
  | .C_LI (imm, rd) => execute_C_LI imm rd
  | .C_ADDI16SP imm => execute_C_ADDI16SP imm
  | .C_LUI (imm, rd) => execute_C_LUI imm rd
  | .C_SRLI (shamt, rsd) => execute_C_SRLI shamt rsd
  | .C_ANDI (imm, rsd) => execute_C_ANDI imm rsd
  | .C_SUB (rsd, rs2) => execute_C_SUB rsd rs2
  | .C_XOR (rsd, rs2) => execute_C_XOR rsd rs2
  | .C_OR (rsd, rs2) => execute_C_OR rsd rs2
  | .C_AND (rsd, rs2) => execute_C_AND rsd rs2
  | .C_J imm => execute_C_J imm
  | .C_BEQZ (imm, rs) => execute_C_BEQZ imm rs
  | .C_BNEZ (imm, rs) => execute_C_BNEZ imm rs
  | .C_SLLI (shamt, rsd) => execute_C_SLLI shamt rsd
  | .C_LWSP (uimm, rd) => execute_C_LWSP uimm rd
  | .C_SWSP (uimm, rs2) => execute_C_SWSP uimm rs2
  | .C_LW (uimm, rsc, rdc) => execute_C_LW uimm rsc rdc
  | .C_SW (uimm, rsc1, rsc2) => execute_C_SW uimm rsc1 rsc2
  | .C_JR rs1 => execute_C_JR rs1
  | .C_MV (rd, rs2) => execute_C_MV rd rs2
  | .C_ADD (rsd, rs2) => execute_C_ADD rsd rs2
  | _ => .Illegal_Instruction ()

open Lean Elab Command in
run_cmd do
  let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst ``originalCompressedPrefix) (mkConst ``decodeCompressedPrefix)
    | throwError "kernel equality failed for compressed decoder prefix"
  logInfo "kernel equality with generated register selectors and bit comparisons: compressed decoder prefix"
  for (orig, prof) in [(``original_execute_JAL, ``jalProfile), (``original_execute_BTYPE, ``btypeProfile)] do
    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst orig) (mkApp (mkConst prof) (mkConst ``jump_to))
      | throwError "kernel equality failed for {orig}"
    logInfo m!"kernel equality with generated lookup: {orig}"''')

    checks = ', '.join(f'(``execute_{op}, ``spec_{op})' for op in C_OPS)
    print(f'''  for (extracted, expected) in [{checks}] do
    let .ok true := Kernel.isDefEq (← getEnv) {{}} (mkConst extracted) (mkConst expected)
      | throwError "kernel equality failed for {{extracted}}"
  logInfo "kernel equality for 21 execute_C_* ExecuteAs expansions"
end LeanRV32D.Functions''')


if __name__ == '__main__':
    main()
