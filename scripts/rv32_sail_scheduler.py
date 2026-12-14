from pathlib import Path
import sys

def block(module, name):
    text = Path(f'LeanRV32D/{module}.lean').read_text()
    return text[text.index(f'def {name} '):].split('\n\n')[0].rstrip()

reference = sys.argv[1:] == ['reference']
print('import BareReference' if reference else 'import LeanRV32D.AddrChecks\nimport LeanRV32D.SplitAccessUtils')
print('''open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions
open Register extension virtaddr ExceptionType FetchResult FetchBytes_Result''')
rvc = block('Fetch', 'isRVC')
fetch = block('Fetch', 'fetch')
if reference:
    print(rvc)
    print('variable (rvfi_fetch : Unit → SailM FetchResult)')
    print(fetch)
else:
    print('''namespace Scheduler
local instance : BEq Int where beq lhs rhs := @decide (lhs = rhs) (Int.decEq lhs rhs)
local instance {width : Nat} : BEq (BitVec width) := ⟨fun lhs rhs => lhs.toNat == rhs.toNat⟩
abbrev Bytes := BitVec 32 → BitVec 32 → (width : Nat) → SailM (FetchBytes_Result width)
abbrev Fault := ExceptionType → BitVec 32 → SailM ExceptionContext
abbrev External := Unit → SailM FetchResult
def zcaModel : SailM Bool := do
  pure (true && ((← (do pure (true && ((_get_Misa_C (← readReg misa)) == 1#1)))) || (not true)))
def ziccifModel : SailM Bool := pure true''')
    print(block('SplitAccessUtils', 'is_aligned_vaddr'))
    print(rvc.replace('def isRVC ', 'def isRVC (zca : SailM Bool) ').replace('(currentlyEnabled Ext_Zca)', 'zca'))
    print(fetch.replace('def fetch ', '''def fetch (fetch_bytes : Bytes) (zca ziccif : SailM Bool)
    (exception_context : Fault) (rvfi_fetch : External) ''').replace('(currentlyEnabled Ext_Zca)', 'zca').replace('(currentlyEnabled Ext_Ziccif)', 'ziccif').replace('(isRVC ', '(isRVC zca '))
    print('end Scheduler')
print('end LeanRV32D.Functions')
