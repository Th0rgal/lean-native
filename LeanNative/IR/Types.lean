import LeanSys.Par

namespace LeanNative.IR

open LeanSys.Par
export LeanSys.Par (ArmBase IsaLevel CoreCluster CoreTopology WorkerBudget)

/-- Carryless product, low 64 bits. One definition for Eval, LLVM, Metal and PTX. -/
def clmul64 (a b : UInt64) : UInt64 :=
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    if _ : i < 64 then let iu := i.toUInt64; go (i + 1) (if ((b >>> iu) &&& 1) == 1 then acc ^^^ (a <<< iu) else acc) else acc
  go 0 0
/-- Carryless product, high 64 bits of the 128-bit polynomial product. -/
def clmul64Hi (a b : UInt64) : UInt64 :=
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    if _ : i < 64 then let iu := i.toUInt64; go (i + 1) (if ((b >>> iu) &&& 1) == 1 then acc ^^^ (a >>> (64 - iu)) else acc) else acc
  go 1 0
/-- Parity of the low 8 bits: 1 if odd, 0 if even. -/
def gf2Dot8 (row x : UInt64) : UInt64 :=
  let rec go (j : Nat) (s : UInt64) : UInt64 :=
    if _ : j < 8 then let ju := j.toUInt64; go (j + 1) (s ^^^ (((row >>> ju) &&& 1) &&& ((x >>> ju) &&& 1))) else s &&& 1
  go 0 0

/-- SSA/ANF variable identifier in `LNIR0`. -/
abbrev VarId := Nat

/-- Scoped join-point identifier in `LNIR0`. -/
abbrev JoinPointId := Nat

/-- Heap object cell address in `OmniEval`. -/
abbrev Addr := Nat

/-- Fixed-width CPU scalar types in `LNIR0` (hosted 64-bit `usize` = 64 bits; zero EVM U256 bloat). -/
inductive ScalarTy where
  | i1
  | i8
  | i16
  | i32
  | i64
  | usize
  deriving Repr, DecidableEq, Inhabited, BEq

namespace ScalarTy

def bits : ScalarTy → Nat
  | .i1    => 1
  | .i8    => 8
  | .i16   => 16
  | .i32   => 32
  | .i64   => 64
  | .usize => 64

theorem bits_pos (t : ScalarTy) : 0 < t.bits := by
  cases t <;> decide

theorem bits_le_64 (t : ScalarTy) : t.bits ≤ 64 := by
  cases t <;> decide

/-- Bitmask clamping a 64-bit container word to `t.bits`. -/
def mask64 : ScalarTy → BitVec 64
  | .i1    => 0x1#64
  | .i8    => 0xFF#64
  | .i16   => 0xFFFF#64
  | .i32   => 0xFFFFFFFF#64
  | .i64   => 0xFFFFFFFFFFFFFFFF#64
  | .usize => 0xFFFFFFFFFFFFFFFF#64

/-- Shift-amount mask (`bits - 1`) avoiding LLVM overshift poison. -/
def shiftMask64 : ScalarTy → BitVec 64
  | .i1    => 0x0#64
  | .i8    => 0x7#64
  | .i16   => 0xF#64
  | .i32   => 0x1F#64
  | .i64   => 0x3F#64
  | .usize => 0x3F#64

def clamp (t : ScalarTy) (w : BitVec 64) : BitVec 64 :=
  w &&& t.mask64

/-- Byte size occupied by scalar `t` in constructor scalar payloads (`Bool`/`.i1`/`.i8` = 1B). -/
def byteSize : ScalarTy → Nat
  | .i1    => 1
  | .i8    => 1
  | .i16   => 2
  | .i32   => 4
  | .i64   => 8
  | .usize => 8

/-- Signed minimum (`-2^(t.bits - 1)`) stored in the low `t.bits` of a 64-bit word. -/
def intMin64 (t : ScalarTy) : BitVec 64 :=
  1#64 <<< (BitVec.ofNat 64 (t.bits - 1))

/-- Sign-extend a `t`-width value stored in the low `t.bits` of a 64-bit word to 64 bits. -/
def signExtendTo64 (t : ScalarTy) (w : BitVec 64) : BitVec 64 :=
  let v := t.clamp w
  let signBit := (v >>> (BitVec.ofNat 64 (t.bits - 1))) &&& 1#64
  if t.bits == 64 || signBit == 0#64 then v
  else v ||| (0xFFFFFFFFFFFFFFFF#64 <<< (BitVec.ofNat 64 t.bits))

end ScalarTy

/-- Clean-room `LNIR0` value types: unboxed CPU scalars, reference-counted `HeapObj` pointers, and erased/unit values. -/
inductive LNIRType where
  | scalar (s : ScalarTy)
  | obj
  | unit
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Hosted 64-bit CPU target architectures supported by Core `LeanNative` (GPU/TPU/32-bit MCU live in opt-in targets). -/
inductive TargetArch where
  | x86_64
  | arm64
  | riscv64
  | macosArm64
  | macosX86_64
  /-- Host whose LLVM triple is not recognised: its narrow-integer extension convention is unknown, so
      native LLVM emission (`ExtAttrs.emitModuleLLVMExtAttr?`) fails closed with `none`. -/
  | hostUnknown
  deriving Repr, DecidableEq, Inhabited, BEq

namespace TargetArch

def triple : TargetArch → String
  | .x86_64      => "x86_64-unknown-linux-gnu"
  | .arm64       => "aarch64-unknown-linux-gnu"
  | .riscv64     => "riscv64-unknown-linux-gnu"
  | .macosArm64  => "arm64-apple-macosx"
  | .macosX86_64 => "x86_64-apple-macosx"
  | .hostUnknown => ""

def dataLayout : TargetArch → String
  | .x86_64      => "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
  | .arm64       => "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128"
  | .riscv64     => "e-m:e-p:64:64-i64:64-i128:128-n32:64-S128"
  | .macosArm64  => "e-m:o-i64:64-i128:128-n32:64-S128"
  | .macosX86_64 => "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
  | .hostUnknown => ""

def isDarwin : TargetArch → Bool
  | .macosArm64 | .macosX86_64 => true
  | .x86_64 | .arm64 | .riscv64 | .hostUnknown => false

def parse? : String → Option TargetArch
  | "x86_64" | "x86_64-unknown-linux-gnu" => some .x86_64
  | "arm64" | "aarch64" | "aarch64-unknown-linux-gnu" => some .arm64
  | "riscv64" | "riscv64-unknown-linux-gnu" => some .riscv64
  | "macos-arm64" | "arm64-apple-macosx" => some .macosArm64
  | "macos-x86_64" | "x86_64-apple-macosx" => some .macosX86_64
  | _ => none

/-- Target for a Lean runtime LLVM triple `t` (`System.Platform.target`): Darwin keeps `.macosArm64`;
    otherwise `x86_64-*` → `.x86_64`, `aarch64-*`/`arm64-*` → `.arm64`, `riscv64-*` → `.riscv64`, and any
    other triple → `.hostUnknown` (never an x86-64 guess; native emission then refuses with `none`). -/
def ofPlatformTarget (isOSX : Bool) (t : String) : TargetArch :=
  if isOSX then .macosArm64
  else if t.startsWith "x86_64" then .x86_64
  else if t.startsWith "aarch64" || t.startsWith "arm64" then .arm64
  else if t.startsWith "riscv64" then .riscv64
  else .hostUnknown

/-- Host target, from the Lean runtime's LLVM triple via `ofPlatformTarget`. -/
def hostDefault : TargetArch :=
  ofPlatformTarget System.Platform.isOSX System.Platform.target

end TargetArch

end LeanNative.IR
