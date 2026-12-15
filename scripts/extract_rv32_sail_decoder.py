"""Extract the pinned, ordered Sail decoder prefix through SUB, with an explicit tail."""

from pathlib import Path
import sys


model = Path(sys.argv[1])
print('''import LeanRV32D.BaseInsts
import LeanRV32D.ZicbopInsts
import LeanRV32D.ZihintntlTypes
import Lean
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions
open instruction rop sop regidx extension
section
local instance {width : Nat} : BEq (BitVec width) := ⟨fun left right => left.toNat == right.toNat⟩''')
for filename, name in [('PlatformConfig', 'encdec_reg_backwards'), ('Regs', 'encdec_reg_backwards_matches')]:
    text = (model / (filename + '.lean')).read_text()
    marker = f'\ndef {name} '
    if text.count(marker) != 1:
        raise ValueError(f'expected unique {name}')
    start = text.index(marker) + len(marker)
    print(f'def strict_{name} ' + text[start:text.index('\n\n', start)])
    print(f'''open Lean Elab Command in
run_cmd do
  let .ok true := Kernel.isDefEq (← getEnv) {{}} (mkConst ``{name}) (mkConst ``strict_{name})
    | throwError "kernel equality failed for {name}"''')

source = (model / 'InstsEnd.lean').read_text()
start = source.index('noncomputable def encdec_backwards (arg_ : (BitVec 32)) : SailM instruction := do\n')
start = source.index('\n', start)
end = source.index('| none =>', source.index('(rs2, rs1, rd, SUB)))))', start)) + len('| none =>')
body = source[start:end]
if body.count('match (← do') != 19 or body.count('| none =>') != 19:
    raise ValueError('unexpected Sail decoder prefix')
def emit(name, clauses):
    print(f'''set_option linter.unusedVariables false in
def {name} (currentlyEnabled : extension → SailM Bool)
    (tail : SailM instruction) (arg_ : BitVec 32) : SailM instruction := do''', end='')
    print(clauses + ' tail' + ')' * 18)


emit('decodePrefix', body.replace('encdec_reg_backwards', 'strict_encdec_reg_backwards'))
print('end')
emit('originalPrefix', body)
print('''open Lean Elab Command in
run_cmd do
  let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst ``originalPrefix) (mkConst ``decodePrefix)
    | throwError "kernel equality failed for decoder prefix"
  logInfo "kernel equality with generated register selectors and bit comparisons: decoder prefix"''')
print('end LeanRV32D.Functions')
