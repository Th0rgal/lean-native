import Lean

/-!
# x86-64 Scalar Machine: Variable-Length Byte Decoder & Fuel-Bounded Evaluator (`X86Machine`)

A minimal but genuine instruction-by-instruction x86-64 scalar model used for pure-kernel
translation validation of emitted `.text` byte streams:

* architectural 64-bit GPR file (`rax..rdi`), `zf` flag, program counter `pc`, call stack;
* variable-length byte decoder `decodeX86At` reading starting at `bytes.drop pc` for a single
  instruction and returning `(instr, nextPc)` with the exact instruction length;
* fuel-bounded multi-function evaluator with direct `call rel32` / `ret` and conditional
  `je`/`jne rel8` branches.

All types live here (never inside `LeanNative/Proofs/**`).
-/

namespace LeanNative.Semantics.X86Machine

/-- Architectural 64-bit general-purpose registers (Intel encoding order low 3 bits of ModRM). -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  deriving DecidableEq, Repr, Inhabited

/-- Architectural machine state: GPR file, zero flag, program counter, return-address stack. -/
structure X86State where
  regs : Reg → BitVec 64
  zf : Bool
  pc : Nat
  callStack : List Nat

/-- Decomposed scalar x86-64 instruction set (no memory operands; mod = 3 / RIP-relative branches). -/
inductive X86Instr where
  /-- `mov r/m, reg` (`0x89 /r`): destination is the ModRM `r/m`, source the ModRM `reg`. -/
  | movRM (is64 : Bool) (rm reg : Reg)
  /-- `lea reg, [base + index*1]` (`0x8d /r` with SIB `scale = 0`). -/
  | leaSib (is64 : Bool) (reg base index : Reg)
  /-- `add r/m, reg` (`0x01 /r`). -/
  | addRM (is64 : Bool) (rm reg : Reg)
  /-- `xor r/m, reg` (`0x31 /r`). -/
  | xorRM (is64 : Bool) (rm reg : Reg)
  /-- `cmp r/m, reg` (`0x39 /r`): sets `zf`. -/
  | cmpRM (is64 : Bool) (rm reg : Reg)
  /-- `rol r/m, imm8` (`0xc1 /0 ib`). -/
  | rolImm (is64 : Bool) (rm : Reg) (imm : UInt8)
  /-- `rol r/m, %cl` (`0xd3 /0`). -/
  | rolCl (is64 : Bool) (rm : Reg)
  /-- `test r/m8, imm8` (`0xf6 /0 ib`). -/
  | testImm8 (rm : Reg) (imm : UInt8)
  /-- `cmove reg, r/m` (`0x0f 0x44 /r`): condition `zf`. -/
  | cmove (is64 : Bool) (reg rm : Reg)
  /-- `cmovne reg, r/m` (`0x0f 0x45 /r`): condition `!zf`. -/
  | cmovne (is64 : Bool) (reg rm : Reg)
  /-- `je rel8` (`0x74 cb`). -/
  | jeRel8 (disp : Int8)
  /-- `jne rel8` (`0x75 cb`). -/
  | jneRel8 (disp : Int8)
  /-- `call rel32` (`0xe8 cd`). -/
  | callRel32 (disp : Int32)
  /-- `ret` (`0xc3`). -/
  | ret
  deriving DecidableEq, Repr

/-! ## Decoder helpers -/

/-- Decode a ModRM low 3-bit register field. -/
def regOf (v : UInt8) : Reg :=
  match v &&& 7 with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | _ => .rdi

/-- Decode a little-endian signed 8-bit displacement. -/
def s8Of (b : UInt8) : Int8 :=
  b.toInt8

/-- Decode a little-endian signed 32-bit displacement from four bytes. -/
def s32Of (b0 b1 b2 b3 : UInt8) : Int32 :=
  (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toInt32

/-- Decode the opcode byte `op` and its ModRM/immediate operands after an optional REX prefix.
    `pcOp` is the byte offset just past `op`. -/
def decodeRex (is64 : Bool) (op : UInt8) (rest : List UInt8) (pcOp : Nat) :
    Option (X86Instr × Nat) :=
  match op, rest with
  | 0x89, m :: _ =>
    if (m >>> 6) != 3 then none
    else some (X86Instr.movRM is64 (regOf m) (regOf (m >>> 3)), pcOp + 1)
  | 0x8d, m :: sib :: _ =>
    if (m >>> 6) != 0 || (m &&& 7) != 4 || (sib >>> 6) != 0 ||
        (sib &&& 7) == 5 || ((sib >>> 3) &&& 7) == 4 then none
    else some (X86Instr.leaSib is64 (regOf (m >>> 3)) (regOf sib) (regOf (sib >>> 3)), pcOp + 2)
  | 0x01, m :: _ =>
    if (m >>> 6) != 3 then none
    else some (X86Instr.addRM is64 (regOf m) (regOf (m >>> 3)), pcOp + 1)
  | 0x31, m :: _ =>
    if (m >>> 6) != 3 then none
    else some (X86Instr.xorRM is64 (regOf m) (regOf (m >>> 3)), pcOp + 1)
  | 0x39, m :: _ =>
    if (m >>> 6) != 3 then none
    else some (X86Instr.cmpRM is64 (regOf m) (regOf (m >>> 3)), pcOp + 1)
  | 0xc1, m :: imm :: _ =>
    if (m >>> 6) != 3 || ((m >>> 3) &&& 7) != 0 then none
    else some (X86Instr.rolImm is64 (regOf m) imm, pcOp + 2)
  | 0xd3, m :: _ =>
    if (m >>> 6) != 3 || ((m >>> 3) &&& 7) != 0 then none
    else some (X86Instr.rolCl is64 (regOf m), pcOp + 1)
  | 0xf6, m :: imm :: _ =>
    if (m >>> 6) != 3 || ((m >>> 3) &&& 7) != 0 || (!is64 && (m &&& 7) >= 4) then none
    else some (X86Instr.testImm8 (regOf m) imm, pcOp + 2)
  | 0x0f, 0x44 :: m :: _ =>
    if (m >>> 6) != 3 then none
    else some (X86Instr.cmove is64 (regOf (m >>> 3)) (regOf m), pcOp + 2)
  | 0x0f, 0x45 :: m :: _ =>
    if (m >>> 6) != 3 then none
    else some (X86Instr.cmovne is64 (regOf (m >>> 3)) (regOf m), pcOp + 2)
  | 0x74, cb :: _ => some (X86Instr.jeRel8 (s8Of cb), pcOp + 1)
  | 0x75, cb :: _ => some (X86Instr.jneRel8 (s8Of cb), pcOp + 1)
  | 0xe8, b0 :: b1 :: b2 :: b3 :: _ =>
    some (X86Instr.callRel32 (s32Of b0 b1 b2 b3), pcOp + 4)
  | 0xc3, _ => some (X86Instr.ret, pcOp)
  | _, _ => none

/-- Decode a single x86-64 instruction starting at `bytes.drop pc`.
    Returns `(instr, pc + instrLen)`. Invalid opcodes like `ud2` (`0x0f 0x0b`) return `none`. -/
def decodeX86At (bytes : List UInt8) (pc : Nat) : Option (X86Instr × Nat) :=
  match bytes.drop pc with
  | [] => none
  | 0x48 :: b1 :: rest => decodeRex true b1 rest (pc + 2)
  | b0 :: tl => decodeRex false b0 tl (pc + 1)


/-! ## Pure-kernel BitVec semantics of decoded instructions -/

/-- 64-bit rotate-left with masked count (`cnt &&& 63`), matching `ROL r/m64`. -/
def rol64 (dst cnt : BitVec 64) : BitVec 64 :=
  let c := cnt &&& 63#64
  if c == 0#64 then dst else (dst <<< c) ||| (dst >>> (64#64 - c))

/-- 32-bit rotate-left with masked count (`cnt &&& 31`), matching `ROL r/m32`. -/
def rol32 (dst cnt : BitVec 32) : BitVec 32 :=
  let c := cnt &&& 31#32
  if c == 0#32 then dst else (dst <<< c) ||| (dst >>> (32#32 - c))

/-- Read a GPR as 64-bit. -/
def read64 (s : X86State) (r : Reg) : BitVec 64 := s.regs r

/-- Read a GPR as 32-bit (low half). -/
def read32 (s : X86State) (r : Reg) : BitVec 32 := (s.regs r).truncate 32

/-- Functional register-file update: set register `r` to `v`, leaving all others unchanged. -/
def setReg (regs : Reg → BitVec 64) (r : Reg) (v : BitVec 64) : Reg → BitVec 64 :=
  match r with
  | .rax => fun r' => match r' with | .rax => v | _ => regs r'
  | .rcx => fun r' => match r' with | .rcx => v | _ => regs r'
  | .rdx => fun r' => match r' with | .rdx => v | _ => regs r'
  | .rbx => fun r' => match r' with | .rbx => v | _ => regs r'
  | .rsp => fun r' => match r' with | .rsp => v | _ => regs r'
  | .rbp => fun r' => match r' with | .rbp => v | _ => regs r'
  | .rsi => fun r' => match r' with | .rsi => v | _ => regs r'
  | .rdi => fun r' => match r' with | .rdi => v | _ => regs r'

/-- Write a GPR as 64-bit. -/
def write64 (s : X86State) (r : Reg) (v : BitVec 64) : X86State :=
  { s with regs := setReg s.regs r v }

/-- Write a GPR as 32-bit: x86-64 32-bit GPR writes zero-extend to 64 bits. -/
def write32 (s : X86State) (r : Reg) (v : BitVec 32) : X86State :=
  { s with regs := setReg s.regs r (v.zeroExtend 64) }

/-- Execute one decoded non-control-flow instruction. Returns `none` only if a decoder
    precondition (e.g. `mod = 3`) is violated by a crafted instruction. -/
def stepInstr (s : X86State) (i : X86Instr) : X86State :=
  match i with
  | X86Instr.movRM true rm reg => write64 s rm (read64 s reg)
  | X86Instr.movRM false rm reg => write32 s rm (read32 s reg)
  | X86Instr.leaSib true reg base idx =>
      write64 s reg (read64 s base + read64 s idx)
  | X86Instr.leaSib false reg base idx =>
      write32 s reg ((read32 s base) + (read32 s idx))
  | X86Instr.addRM true rm reg =>
      let res := read64 s rm + read64 s reg
      { write64 s rm res with zf := (res == 0#64) }
  | X86Instr.addRM false rm reg =>
      let res := read32 s rm + read32 s reg
      { write32 s rm res with zf := (res == 0#32) }
  | X86Instr.xorRM true rm reg =>
      let res := read64 s rm ^^^ read64 s reg
      { write64 s rm res with zf := (res == 0#64) }
  | X86Instr.xorRM false rm reg =>
      let res := read32 s rm ^^^ read32 s reg
      { write32 s rm res with zf := (res == 0#32) }
  | X86Instr.cmpRM true rm reg => { s with zf := read64 s rm == read64 s reg }
  | X86Instr.cmpRM false rm reg => { s with zf := read32 s rm == read32 s reg }
  | X86Instr.rolImm true rm imm =>
      write64 s rm (rol64 (read64 s rm) (BitVec.ofNat 64 imm.toNat))
  | X86Instr.rolImm false rm imm =>
      write32 s rm (rol32 (read32 s rm) (BitVec.ofNat 32 imm.toNat))
  | X86Instr.rolCl true rm =>
      write64 s rm (rol64 (read64 s rm) (read64 s .rcx))
  | X86Instr.rolCl false rm =>
      write32 s rm (rol32 (read32 s rm) (read32 s .rcx))
  | X86Instr.testImm8 rm imm =>
      let low8 : BitVec 8 := (read64 s rm).truncate 8
      let m : BitVec 8 := BitVec.ofNat 8 imm.toNat
      { s with zf := (low8 &&& m) == 0#8 }
  | X86Instr.cmove true reg rm =>
      if s.zf then write64 s reg (read64 s rm) else s
  | X86Instr.cmove false reg rm =>
      if s.zf then write32 s reg (read32 s rm) else write32 s reg (read32 s reg)
  | X86Instr.cmovne true reg rm =>
      if s.zf then s else write64 s reg (read64 s rm)
  | X86Instr.cmovne false reg rm =>
      if s.zf then write32 s reg (read32 s reg) else write32 s reg (read32 s rm)
  | X86Instr.jeRel8 _ => s
  | X86Instr.jneRel8 _ => s
  | X86Instr.callRel32 _ => s
  | X86Instr.ret => s

/-- Resolve a signed RIP-relative displacement, returning `none` on negative target PC underflow. -/
def resolveRelPc (nextPc : Nat) (disp : Int) : Option Nat :=
  let target : Int := Int.ofNat nextPc + disp
  if target < 0 then none else some target.toNat

/-- Next-PC resolution for conditional and direct branches; returns `none` on negative target PC. -/
def branchTarget (s : X86State) (i : X86Instr) (nextPc : Nat) : Option Nat :=
  match i with
  | X86Instr.jeRel8 disp =>
      if s.zf then resolveRelPc nextPc disp.toInt else some nextPc
  | X86Instr.jneRel8 disp =>
      if !s.zf then resolveRelPc nextPc disp.toInt else some nextPc
  | _ => some nextPc

/-- Fuel-bounded multi-step evaluator. Returns `some finalRax` when execution halts on `ret`
    with an empty call stack, or `none` when fuel runs out, an opcode does not decode, or a
    relative branch/call underflows below offset `0`. -/
def runFuel (bytes : List UInt8) (fuel : Nat) (s : X86State) : Option (BitVec 64) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match decodeX86At bytes s.pc with
    | none => none
    | some (i, nextPc) =>
      match i with
      | X86Instr.ret =>
        match s.callStack with
        | [] => some (read64 s .rax)
        | retPc :: rest =>
          runFuel bytes fuel { s with pc := retPc, callStack := rest }
      | X86Instr.callRel32 disp =>
        match resolveRelPc nextPc disp.toInt with
        | none => none
        | some target =>
          runFuel bytes fuel { s with pc := target, callStack := nextPc :: s.callStack }
      | _ =>
        let s' := stepInstr s i
        match branchTarget s i nextPc with
        | none => none
        | some tgt =>
          runFuel bytes fuel { s' with pc := tgt }

/-- Initial machine state with `rdi = a`, `rsi = b`, all other GPRs `0`, `zf = false`,
    `pc = entryPc`, empty call stack. -/
def initState (entryPc : Nat) (a b : BitVec 64) : X86State :=
  { regs := fun r =>
      match r with
      | .rdi => a
      | .rsi => b
      | _ => 0#64
    zf := false
    pc := entryPc
    callStack := [] }

/-- Fuel-bounded two-argument evaluation of a linked `.text` image, returning final `rax`. -/
def execX86TwoArg64 (bytes : List UInt8) (fuel : Nat) (entryPc : Nat)
    (rdi rsi : BitVec 64) : Option (BitVec 64) :=
  runFuel bytes fuel (initState entryPc rdi rsi)

/-- 32-bit entry variant: arguments `edi`, `esi` zero-extend to 64-bit registers and the
    returned `rax` truncates to 32 bits. -/
def execX86TwoArg32 (bytes : List UInt8) (fuel : Nat) (entryPc : Nat)
    (edi esi : BitVec 32) : Option (BitVec 32) :=
  (execX86TwoArg64 bytes fuel entryPc (edi.zeroExtend 64) (esi.zeroExtend 64)).map (·.truncate 32)

end LeanNative.Semantics.X86Machine
