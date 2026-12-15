from pathlib import Path
import sys

def block(module, name):
    text = Path(f'LeanRV32D/{module}.lean').read_text()
    start = text.index(f'def {name} ')
    return text[start:text.index('\n\n', start)]

header = '''import LeanRV32D.Vmem
import LeanRV32D.Mem
import LeanRV32D.AddrChecks
import LeanRV32D.SyncException
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D.Functions.BareFetch
open Register Privilege SATPMode Architecture TranslationStage extension physaddr virtaddr
open MemoryAccessType page_based_mem_type PTW_Error ExceptionType FetchBytes_Result'''
if sys.argv[1:] == ['reference']:
    print(header.replace('Functions.BareFetch', 'Functions'))
    print(block('Fetch', 'fetch_bytes'))
    print('end LeanRV32D.Functions')
    sys.exit(0)
print(header)
print('''local instance {width : Nat} : BEq (BitVec width) := ⟨fun lhs rhs => lhs.toNat == rhs.toNat⟩
local instance : BEq physaddr := ⟨fun lhs rhs => match lhs, rhs with
  | .Physaddr left, .Physaddr right => left == right⟩
abbrev Access := MemoryAccessType mem_payload
abbrev StageResult := SailM (Result (BitVec 34 × page_based_mem_type × Unit) (PTW_Error × Unit))
abbrev Walk := Nat → BitVec 32 → Access → Privilege → TranslationStage → StageResult
abbrev Guest := BitVec 34 → Access → StageResult
abbrev Fault := virtaddr → BitVec 34 → Access → PTW_Error → TranslationStage → SailM ExceptionContext
abbrev Reader := Access → page_based_mem_type → Privilege → physaddr → (width : Nat) → Bool → Bool → Bool →
  SailM (Result (BitVec (8 * width)) (physaddr × ExceptionType))
def enabledS : SailM Bool := do
  pure (true && (((_get_Misa_S (← readReg misa)) == 1#1) && true))
def originalS := currentlyEnabled Ext_S''')
print(block('SysControl', 'effectivePrivilege'))
print(block('Vmem', 'satp_mode').replace('(currentlyEnabled Ext_S)', 'enabledS'))
print(block('Vmem', 'is_svukte_qualified'))
print(block('Vmem', 'translate_vs_stage').replace('def translate_vs_stage ', 'def translate_vs_stage (translate_stage : Walk) '))
print(block('Vmem', 'translateAddr').replace('def translateAddr ', 'def translateAddr (walk : Walk) (translate_g_stage : Guest) (build_exception_context : Fault) ').replace('translate_vs_stage gva', 'translate_vs_stage walk gva'))
fetch = block('Fetch', 'fetch_bytes')
prefix, suffix = fetch.split('  match (← (mem_read')
print('''def tailFetch (mem_read : Reader) (granule_start : BitVec 32) (width : Nat) (access : Access)
    (eff_priv : Privilege) (paddr : physaddr) (pbmt : page_based_mem_type) :
    SailME (FetchBytes_Result width) (FetchBytes_Result width) := do''')
print('  match (← (mem_read' + suffix)
print(prefix.replace('def fetch_bytes ', 'def fetch_bytes (walk : Walk) (guest : Guest) (fault : Fault) (reader : Reader) ').replace('translateAddr (Virtaddr', 'translateAddr walk guest fault (Virtaddr'), end='')
print('''  tailFetch reader granule_start width access eff_priv paddr pbmt
def vsOriginal := translate_vs_stage Functions.translate_stage
def addrOriginal := translateAddr Functions.translate_stage Functions.translate_g_stage Functions.build_exception_context
def fetchOriginal := fetch_bytes Functions.translate_stage Functions.translate_g_stage Functions.build_exception_context Functions.mem_read
end LeanRV32D.Functions.BareFetch''')
