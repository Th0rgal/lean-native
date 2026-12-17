import LeanNative.Backend.LLVMAst

/-!
# AMDGPU HSACO ELF64 decoder (`LeanNative.AMDGPU.HsacoElf`)

A pure decoder for the ELF64 containers emitted by LLVM's `amdgcn-amd-amdhsa` backend
(`llc -filetype=obj`, "HSACO" objects) for the RDNA2 `gfx1036` and CDNA3 `gfx942` targets.

The decoder reads only the standard ELF64 header, the section-header table and the
`.symtab`/`.strtab` pair (no relocation, no notes):

* `EI_CLASS = ELFCLASS64`, `EI_DATA = ELFDATA2LSB`, `EI_OSABI = 0x40` (ELFOSABI_AMDGPU_HSA),
* `e_machine = 224` (`EM_AMDGPU`), `e_version = 1`, `e_shentsize = 64`,
* `e_flags` pinned per target (`0x45` for `gfx1036`, `0x54c` for `gfx942`),
* the section header string table is the SHT_STRTAB whose name is `.strtab`,
* `.text` (SHT_PROGBITS with `SHF_EXECINSTR`), `.rodata` (the 64-byte AMDHSA kernel
  descriptors) and `.symtab` (function symbols with `STT_FUNC` in `.text`) are extracted.

All functions are total and pure; decoding failures return `none`.
-/

namespace LeanNative.AMDGPU.HsacoElf

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-- Target-specific pins derived from the GPUOpen XML and the LLVM emitter. -/
structure TargetSpec where
  /-- Human-readable target name (`gfx1036`, `gfx942`). -/
  name : String
  /-- Exact `e_flags` word. -/
  eFlags : Nat
  /-- Required wavefront size in lanes (32 or 64). -/
  waveSize : Nat
  deriving Repr, DecidableEq, Inhabited

def gfx1036Spec : TargetSpec := { name := "gfx1036", eFlags := 0x45, waveSize := 32 }
def gfx942Spec : TargetSpec := { name := "gfx942", eFlags := 0x54c, waveSize := 64 }

def elfClass64 : Nat := 2
def elfDataLSB : Nat := 1
def elfOsAbiAmdgpuHsa : Nat := 0x40
def emAmdgpu : Nat := 224
def shTypeProgbits : Nat := 1
def shTypeSymtab : Nat := 2
def shTypeStrtab : Nat := 3
def shFlagExecinstr : Nat := 4
def stTypeFunc : Nat := 2
def stShnUndef : Nat := 0

def u8At (b : List UInt8) (i : Nat) : Option UInt8 := (b.drop i).head?
def u16LE (b : List UInt8) (i : Nat) : Option Nat :=
  match b.drop i with
  | a :: c :: _ => some (a.toNat + (c.toNat <<< 8))
  | _ => none
def u32LE (b : List UInt8) (i : Nat) : Option Nat :=
  match b.drop i with
  | a :: c :: d :: e :: _ =>
    some (a.toNat + (c.toNat <<< 8) + (d.toNat <<< 16) + (e.toNat <<< 24))
  | _ => none
def u64LE (b : List UInt8) (i : Nat) : Option Nat :=
  match u32LE b i, u32LE b (i + 4) with
  | some lo, some hi => some (lo + hi * 4294967296)
  | _, _ => none

/-- Read `n` bytes starting at `off` (clamped to the end of `b`). -/
def slice (b : List UInt8) (off n : Nat) : List UInt8 :=
  (b.drop off).take n

/-- Read a NUL-terminated string starting at `off` of a string table. -/
def readStr (tbl : List UInt8) (off : Nat) : String :=
  let rest := tbl.drop off
  let cs := (rest.takeWhile (fun x => x != 0)).map (fun x => Char.ofNat x.toNat)
  String.ofList cs

structure SecHdr where
  nameOff : Nat
  shType : Nat
  flags : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  entsize : Nat
  deriving Repr, DecidableEq, Inhabited

def parseSecHdr (b : List UInt8) (off : Nat) : Option SecHdr := do
  let nameOff ← u32LE b off
  let shType ← u32LE b (off + 4)
  let _shFlags ← u64LE b (off + 8)
  let _addr ← u64LE b (off + 16)
  let offset ← u64LE b (off + 24)
  let size ← u64LE b (off + 32)
  let link ← u32LE b (off + 40)
  let info ← u32LE b (off + 44)
  let _align ← u64LE b (off + 48)
  let entsize ← u64LE b (off + 56)
  some { nameOff := nameOff, shType := shType, flags := _shFlags, offset := offset, size := size
         , link := link, info := info, entsize := entsize }

structure ElfHeader where
  osabi : Nat
  machine : Nat
  version : Nat
  flags : Nat
  shoff : Nat
  shentsize : Nat
  shnum : Nat
  shstrndx : Nat
  deriving Repr, DecidableEq, Inhabited

def parseElfHeader (b : List UInt8) : Option ElfHeader := do
  if b.take 4 != [127, 69, 76, 70] || b[6]? != some 1 then none else
  let cls ← u8At b 4
  let data ← u8At b 5
  let osabi ← u8At b 7
  if cls.toNat != elfClass64 then none else
  if data.toNat != elfDataLSB then none else
  let machine ← u16LE b 18
  let version ← u32LE b 20
  let flags ← u32LE b 48
  let shoff ← u64LE b 40
  let shentsize ← u16LE b 58
  let shnum ← u16LE b 60
  let shstrndx ← u16LE b 62
  some { osabi := osabi.toNat, machine := machine, version := version, flags := flags
         , shoff := shoff, shentsize := shentsize, shnum := shnum, shstrndx := shstrndx }

structure SectionSym where
  name : String
  value : Nat
  size : Nat
  deriving Repr, DecidableEq, Inhabited

structure Hsaco where
  spec : TargetSpec
  header : ElfHeader
  text : List UInt8
  rodata : List UInt8
  functions : List SectionSym
  descriptors : List SectionSym
  deriving Repr, DecidableEq, Inhabited

/-- Decode an ELF64 HSACO object for `spec`. Fails closed on any header mismatch. -/
def decodeHsaco (spec : TargetSpec) (bytes : List UInt8) : Option Hsaco := do
  let hdr ← parseElfHeader bytes
  if hdr.osabi != elfOsAbiAmdgpuHsa then none else
  if hdr.machine != emAmdgpu then none else
  if hdr.version != 1 then none else
  if hdr.flags != spec.eFlags then none else
  if hdr.shentsize != 64 then none else
  if hdr.shnum == 0 || hdr.shoff + hdr.shnum * hdr.shentsize > bytes.length then none else
  let table := bytes.drop hdr.shoff
  let secs ← (List.range hdr.shnum).mapM fun i =>
    parseSecHdr (table.drop (i * hdr.shentsize)) 0
  match secs[hdr.shstrndx]? with
  | none => none
  | some strSec =>
    if strSec.shType != shTypeStrtab then none else
    let strTab := slice bytes strSec.offset strSec.size
    let named := secs.map fun s => (readStr strTab s.nameOff, s)
    let textSec? : Option SecHdr := (named.find? fun p => p.1 == ".text" && p.2.shType == shTypeProgbits).map Prod.snd
    let roSec? : Option SecHdr := (named.find? fun p => p.1 == ".rodata" && p.2.shType == shTypeProgbits).map Prod.snd
    let symSec? : Option SecHdr := (named.find? fun p => p.1 == ".symtab" && p.2.shType == shTypeSymtab).map Prod.snd
    let textSec ← textSec?
    let roSec ← roSec?
    let symSec ← symSec?
    if textSec.offset + textSec.size > bytes.length then none else
    if (textSec.flags &&& shFlagExecinstr) == 0 then none else
    if roSec.offset + roSec.size > bytes.length then none else
    if strSec.offset + strSec.size > bytes.length || symSec.offset + symSec.size > bytes.length ||
        symSec.entsize != 24 || symSec.size % 24 != 0 then none else
    let symBytes := slice bytes symSec.offset symSec.size
    match secs[symSec.link]? with
    | none => none
    | some symStrSec =>
      if symStrSec.shType != shTypeStrtab || symStrSec.offset + symStrSec.size > bytes.length then none else
      let symStr := slice bytes symStrSec.offset symStrSec.size
      let nSyms := symSec.size / 24
      let syms ← (List.range nSyms).mapM fun k => do
        let symBytes := symBytes.drop (k * 24)
        let off := 0
        let stName ← u32LE symBytes off
        let stInfo ← u8At symBytes (off + 4)
        let stShndx ← u16LE symBytes (off + 6)
        let stValue ← u64LE symBytes (off + 8)
        let stSize ← u64LE symBytes (off + 16)
        let isFunc := (stInfo.toNat &&& 15) == stTypeFunc
        let sym : SectionSym := ⟨readStr symStr stName, stValue, stSize⟩
        if stShndx == stShnUndef then some none
        else if !isFunc then
          if (stInfo.toNat &&& 15) == 1 && secs[stShndx]? == some roSec && sym.name.endsWith ".kd" then
            if stSize == 64 && stValue % 64 == 0 && stValue + stSize ≤ roSec.size then
              some (some (false, sym))
            else none
          else some none
        else if secs[stShndx]? == some textSec && stValue + stSize ≤ textSec.size then
          some (some (true, sym))
        else none
      let (functions, descriptors) := (syms.filterMap id).partition (·.1)
      some { spec := spec, header := hdr, text := slice bytes textSec.offset textSec.size
             , rodata := slice bytes roSec.offset roSec.size, functions := functions.map Prod.snd
             , descriptors := descriptors.map Prod.snd }

/-- Decode a little-endian 32-bit word at byte offset `off` of `text`. -/
def textWord? (text : List UInt8) (off : Nat) : Option (BitVec 32) :=
  match u32LE text off with
  | some w => some (BitVec.ofNat 32 w)
  | none => none

/-- A 64-bit instruction needs a second 32-bit word (`off + 4`). -/
def textWord64? (text : List UInt8) (off : Nat) : Option (BitVec 64) :=
  match u32LE text off, u32LE text (off + 4) with
  | some lo, some hi => some (BitVec.ofNat 64 (lo + hi * 4294967296))
  | _, _ => none

/-- Launch fields of the 64-byte AMDHSA kernel descriptor. -/
structure KernelDesc where
  groupSegmentFixedSize : Nat
  kernargSize : Nat
  kernelCodeProperties : Nat
  deriving Repr, DecidableEq, Inhabited

def parseKernelDesc (rodata : List UInt8) (off : Nat) : Option KernelDesc := do
  guard (off % 64 == 0 && off + 64 ≤ rodata.length)
  let groupSegmentFixedSize ← u32LE rodata off
  let privateSize ← u32LE rodata (off + 4)
  let kernargSize ← u32LE rodata (off + 8)
  let kernelCodeProperties ← u16LE rodata (off + 56)
  guard (privateSize == 0 && groupSegmentFixedSize ≤ 65536)
  return { groupSegmentFixedSize, kernargSize, kernelCodeProperties }

end LeanNative.AMDGPU.HsacoElf
