import Lean
import LeanNative.Semantics.X86Machine
import LeanNative.Semantics.RV32Scalar

/-!
# Multi-ISA CFG & Direct Call-Relocation ELF Translation Validation (`MultiIsaReloc`)

Symbolic relocation applicators and a small decoded ARM64 A64 stepper shared by the
multi-ISA CFG/direct-call translation-validation proofs in
`LeanNative/Proofs/Continuity/MultiIsaCFGTV.lean`:

* `RelocKind`: the symbolic relocation classes (`x86_plt32`, `x86_pc32`,
  `aarch64_call26`, `aarch64_condbr19`, `riscv_jal`, `riscv_branch`) with their
  site-relative delta formulas (`RelocKind.delta`);
* little-endian / branch-field encoders (`leBytes`, `relocField`, `encodeJal`,
  `encodeBranch`, `encodeAddi`, `encodeJalr`, `encodeBl`, `encodeBCond`, `encodeCbz`,
  `encodeCbnz`, `encodeMovz`, `encodeCmp`, `encodeRet`) used to assemble linked images
  from the symbolic applicator rather than hard-coded magic numbers;
* `A64State` / `A64Inst` / `decodeA64` / `runA64`: a decoded A64 stepper
  with direct `BL imm26`, conditional `B.cond imm19`, compare-and-branch `CBZ`/`CBNZ`,
  `CMP`, `MOVZ` and `RET`, matching the `X86Machine` fuel-bounded design.
-/

namespace LeanNative.Semantics.MultiIsaReloc

open LeanNative.Semantics.X86Machine

/-! ## Symbolic relocation applicator -/

/-- Relocation classes emitted for direct-call and conditional-branch sites. -/
inductive RelocKind where
  | x86_plt32
  | x86_pc32
  | aarch64_call26
  | aarch64_condbr19
  | riscv_jal
  | riscv_branch
  deriving DecidableEq, Repr, Inhabited

/-- Site-relative relocation delta (signed, before field-width masking). `sitePc` is the
    offset of the instruction (`E8`/`E9` rel32 site: the displacement is relative to the
    end of the 5-byte instruction), `targetPc` the offset of the referenced symbol. -/
def RelocKind.delta : RelocKind → Int → Int → Int
  | .x86_plt32, sitePc, targetPc => targetPc - (sitePc + 5)
  | .x86_pc32, sitePc, targetPc => targetPc - (sitePc + 5)
  | .aarch64_call26, sitePc, targetPc => targetPc / 4 - sitePc / 4
  | .aarch64_condbr19, sitePc, targetPc => targetPc / 4 - sitePc / 4
  | .riscv_jal, sitePc, targetPc => targetPc - sitePc
  | .riscv_branch, sitePc, targetPc => targetPc - sitePc

/-- Two's-complement residue of `v` in `[0, 2^bits)`. -/
def maskBits (bits : Nat) (v : Int) : Int := v % (2 ^ bits : Int)

/-- Little-endian `n`-byte two's-complement encoding of `v`. -/
def leBytes (n : Nat) (v : Int) : List UInt8 :=
  let residue := (maskBits (8 * n) v).toNat
  List.ofFn fun (i : Fin n) => UInt8.ofNat ((residue >>> (8 * i.val)) % 256)

/-- Little-endian encoding of a 32-bit word. -/
def wordBytes (w : UInt32) : List UInt8 := leBytes 4 (Int.ofNat w.toNat)

/-- A64 `BL imm26` word for a call at `sitePc` targeting `targetPc` (word-aligned). -/
def encodeBl (sitePc targetPc : Int) : UInt32 :=
  UInt32.ofNat ((0x94000000 : Nat) + (maskBits 26 (RelocKind.delta .aarch64_call26 sitePc targetPc)).toNat)

/-- A64 `B.cond imm19` word; `cond` is the 4-bit condition code (`0` = EQ, `1` = NE). -/
def encodeBCond (cond : Nat) (sitePc targetPc : Int) : UInt32 :=
  UInt32.ofNat ((0x54000000 : Nat) + (maskBits 19 (RelocKind.delta .aarch64_condbr19 sitePc targetPc)).toNat * 32
    + cond % 16)

/-- A64 `CBZ Xt, imm19` word for a branch at `sitePc` targeting `targetPc`. -/
def encodeCbz (rt : Nat) (sitePc targetPc : Int) : UInt32 :=
  UInt32.ofNat ((0xB4000000 : Nat) + (maskBits 19 (RelocKind.delta .aarch64_condbr19 sitePc targetPc)).toNat * 32
    + rt % 32)

/-- A64 `CBNZ Xt, imm19` word for a branch at `sitePc` targeting `targetPc`. -/
def encodeCbnz (rt : Nat) (sitePc targetPc : Int) : UInt32 :=
  UInt32.ofNat ((0xB5000000 : Nat) + (maskBits 19 (RelocKind.delta .aarch64_condbr19 sitePc targetPc)).toNat * 32
    + rt % 32)

/-- A64 `CMP Xn, Xm` word (`SUBS XZR, Xn, Xm`). -/
def encodeCmp (rn rm : Nat) : UInt32 :=
  UInt32.ofNat ((0xEB00001F : Nat) + (rn % 32) * 32 + (rm % 32) * 65536)

/-- A64 `MOVZ Xd, #imm16` word (16-bit immediate, `hw = 0`). -/
def encodeMovz (rd : Nat) (imm : Nat) : UInt32 :=
  UInt32.ofNat ((0xD2800000 : Nat) + (imm % 65536) * 32 + rd % 32)

/-- A64 `RET` word (`RET X30`). -/
def encodeRet : UInt32 := 0xD65F03C0

/-- RV32 `JAL rd, offset` J-type word (`21-bit` signed offset, `opcode 0x6F`). -/
def encodeJal (rd : Nat) (offset : Int) : UInt32 :=
  let d := maskBits 21 offset
  let imm20 := (d / 2 ^ 20) % 2
  let imm10_1 := (d / 2 ^ 1) % 2 ^ 10
  let imm11 := (d / 2 ^ 11) % 2
  let imm19_12 := (d / 2 ^ 12) % 2 ^ 8
  UInt32.ofNat ((imm20 * 2 ^ 31 + imm10_1 * 2 ^ 21 + imm11 * 2 ^ 20 + imm19_12 * 2 ^ 12
    + (rd % 32) * 2 ^ 7 + 0x6F).toNat)

/-- RV32 `BEQ`/`BNE` B-type word (`funct3 = 0` for `BEQ`, `1` for `BNE`, `opcode 0x63`). -/
def encodeBranch (funct3 rs1 rs2 : Nat) (offset : Int) : UInt32 :=
  let d := maskBits 13 offset
  let imm12 := (d / 2 ^ 12) % 2
  let imm10_5 := (d / 2 ^ 5) % 64
  let imm4_1 := (d / 2 ^ 1) % 16
  let imm11 := (d / 2 ^ 11) % 2
  UInt32.ofNat ((imm12 * 2 ^ 31 + imm10_5 * 2 ^ 25 + (rs2 % 32) * 2 ^ 20 + (rs1 % 32) * 2 ^ 15
    + (funct3 % 8) * 2 ^ 12 + imm4_1 * 2 ^ 8 + imm11 * 2 ^ 7 + 0x63).toNat)

/-- RV32 `ADDI rd, rs1, imm` I-type word (`opcode 0x13`). -/
def encodeAddi (rd rs1 : Nat) (imm : Int) : UInt32 :=
  UInt32.ofNat ((maskBits 12 imm).toNat * 2 ^ 20 + (rs1 % 32) * 2 ^ 15 + (rd % 32) * 2 ^ 7 + 0x13)

/-- RV32 `JALR rd, rs1, imm` I-type word (`opcode 0x67`). -/
def encodeJalr (rd rs1 : Nat) (imm : Int) : UInt32 :=
  UInt32.ofNat ((maskBits 12 imm).toNat * 2 ^ 20 + (rs1 % 32) * 2 ^ 15 + (rd % 32) * 2 ^ 7 + 0x67)

/-- RV32 `ADDI rd, x0, imm` (`li` pseudo-instruction). -/
def encodeLi (rd : Nat) (imm : Int) : UInt32 := encodeAddi rd 0 imm

/-- Relocation-field bytes for a site of `kind` at `sitePc` targeting `targetPc`.
    For the x86 kinds `sitePc` is the offset of the `E8`/`E9` instruction itself, so
    both `x86_pc32` and `x86_plt32` encode a displacement relative to the end of the
    5-byte instruction. -/
def relocField (kind : RelocKind) (sitePc targetPc : Int) : List UInt8 :=
  match kind with
  | .x86_plt32 => leBytes 4 (RelocKind.delta .x86_plt32 sitePc targetPc)
  | .x86_pc32 => leBytes 4 (RelocKind.delta .x86_pc32 sitePc targetPc)
  | .aarch64_call26 => wordBytes (encodeBl sitePc targetPc)
  | .aarch64_condbr19 =>
      wordBytes (encodeBCond 0 sitePc targetPc)
  | .riscv_jal => wordBytes (encodeJal 1 (RelocKind.delta .riscv_jal sitePc targetPc))
  | .riscv_branch => wordBytes (encodeBranch 0 10 11 (RelocKind.delta .riscv_branch sitePc targetPc))

/-- Apply a symbolic relocation to a skeleton: concatenate the unrelocated prefix bytes
    with the encoded relocation field for `kind` and then the suffix. -/
def applyReloc (kind : RelocKind) (pre post : List UInt8) (sitePc targetPc : Int) :
    List UInt8 :=
  pre ++ relocField kind sitePc targetPc ++ post

/-! ## Decoded ARM64 A64 stepper -/

/-- Leaf harness: Nat registers, equality flag, PC and an external return sentinel. -/
structure A64State where
  x : Nat → Nat
  zf : Bool
  pc : Nat
  exitPc : Nat

/-- Decoded A64 control-flow & scalar instructions exercised by the CFG TV images. -/
inductive A64Inst where
  | bl (disp : Int)
  | bCond (cond : Nat) (disp : Int)
  | cbz (rt : Nat) (disp : Int)
  | cbnz (rt : Nat) (disp : Int)
  | cmp (rn rm : Nat)
  | movz (rd : Nat) (imm : Nat)
  | ret
  deriving DecidableEq, Repr

/-- Sign-extend an `w`-bit two's-complement word held in a `UInt32` to `Int`. -/
def signExtend (w : Nat) (v : UInt32) : Int :=
  let u := v.toNat % 2 ^ w
  if u < 2 ^ (w - 1) then Int.ofNat u else Int.ofNat u - Int.ofNat (2 ^ w)

/-- Decode a single A64 word at `pc` into `(inst, nextPc)`; `pc` must be word-aligned. -/
def decodeA64 (word : UInt32) (pc : Nat) : Option (A64Inst × Nat) :=
  let top6 := word.toNat / 2 ^ 26
  if top6 = 0x25 then
    let imm26 := word.toNat % 2 ^ 26
    let disp := signExtend 26 (UInt32.ofNat imm26)
    some (A64Inst.bl disp, pc + 4)
  else if word.toNat / 2 ^ 24 = 0x54 then
    let cond := word.toNat % 32 -- also reject bit 4 (BC.cond)
    let imm19 := word.toNat / 32 % 2 ^ 19
    if cond ≤ 1 then some (A64Inst.bCond cond (signExtend 19 (UInt32.ofNat imm19)), pc + 4)
    else none
  else if word.toNat / 2 ^ 24 = 0xB4 then
    let rt := word.toNat % 32
    let imm19 := word.toNat / 32 % 2 ^ 19
    some (A64Inst.cbz rt (signExtend 19 (UInt32.ofNat imm19)), pc + 4)
  else if word.toNat / 2 ^ 24 = 0xB5 then
    let rt := word.toNat % 32
    let imm19 := word.toNat / 32 % 2 ^ 19
    some (A64Inst.cbnz rt (signExtend 19 (UInt32.ofNat imm19)), pc + 4)
  else if word.toNat / 2 ^ 21 = 0x758 ∧ word.toNat / 1024 % 64 = 0 ∧ word.toNat % 32 = 31 then
    some (A64Inst.cmp (word.toNat / 32 % 32) (word.toNat / 65536 % 32), pc + 4)
  else if word.toNat / 2 ^ 23 = 0x1A5 then
    let hw := word.toNat / 2 ^ 21 % 4
    some (A64Inst.movz (word.toNat % 32) ((word.toNat / 32 % 65536) <<< (hw * 16)), pc + 4)
  else if word.toNat = 0xD65F03C0 then
    some (A64Inst.ret, pc + 4)
  else none

/-- Fetch the word at `pc` from a little-endian byte image. -/
def fetchWord (bytes : List UInt8) (pc : Nat) : Option UInt32 :=
  match bytes.drop pc with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    some (UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216))
  | _ => none

/-- Decode the A64 instruction at `pc` of the little-endian image `bytes`. -/
def decodeA64At (bytes : List UInt8) (pc : Nat) : Option (A64Inst × Nat) :=
  if pc % 4 ≠ 0 then none
  else (fetchWord bytes pc).bind (fun w => decodeA64 w pc)

/-- Resolve a word-scaled displacement relative to `pc`. -/
def a64Target (pc : Nat) (disp : Int) : Option Nat :=
  let t := Int.ofNat pc + 4 * disp
  if t < 0 then none else some t.toNat

/-- RET follows X30. A return to the harness sentinel finishes the trace. -/
def runA64 (bytes : List UInt8) : Nat → A64State → Option (Nat → Nat)
  | 0, _ => none
  | fuel + 1, s =>
    match decodeA64At bytes s.pc with
    | none => none
    | some (inst, nextPc) =>
      match inst with
      | A64Inst.ret =>
        if s.x 30 == s.exitPc then some s.x
        else runA64 bytes fuel { s with pc := s.x 30 }
      | A64Inst.bl disp =>
        match a64Target s.pc disp with
        | none => none
        | some target =>
          runA64 bytes fuel { s with pc := target, x := fun r => if r == 30 then nextPc else s.x r }
      | A64Inst.bCond cond disp =>
        if cond == 0 then
          if s.zf then
            match a64Target s.pc disp with
            | none => none
            | some target => runA64 bytes fuel { s with pc := target }
          else runA64 bytes fuel { s with pc := nextPc }
        else if cond == 1 then
          if !s.zf then
            match a64Target s.pc disp with
            | none => none
            | some target => runA64 bytes fuel { s with pc := target }
          else runA64 bytes fuel { s with pc := nextPc }
        else none
      | A64Inst.cbz rt disp =>
        if s.x rt == 0 then
          match a64Target s.pc disp with
          | none => none
          | some target => runA64 bytes fuel { s with pc := target }
        else runA64 bytes fuel { s with pc := nextPc }
      | A64Inst.cbnz rt disp =>
        if s.x rt != 0 then
          match a64Target s.pc disp with
          | none => none
          | some target => runA64 bytes fuel { s with pc := target }
        else runA64 bytes fuel { s with pc := nextPc }
      | A64Inst.cmp rn rm =>
        runA64 bytes fuel { s with pc := nextPc, zf := s.x rn == s.x rm }
      | A64Inst.movz rd imm =>
        runA64 bytes fuel { s with pc := nextPc, x := fun r => if r == rd && r != 31 then imm else s.x r }

/-- Leaf entry uses an external sentinel; call probes stop on return to the continuation. -/
def initA64 (x1 x2 x3 x4 : Nat) (exitPc : Nat := 2 ^ 32) : A64State :=
  { x := fun r => match r with | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 30 => 2 ^ 32 | _ => 0
    zf := false
    pc := 0
    exitPc := exitPc }

end LeanNative.Semantics.MultiIsaReloc
