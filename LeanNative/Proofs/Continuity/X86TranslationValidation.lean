import LeanNative.Semantics.X86Machine
import LeanNative.Proofs.Continuity.SipRoundSlice

namespace LeanNative.Proofs.Continuity

open LeanNative.Semantics.X86Machine
open LeanNative.Backend.TargetIR
open LeanNative.Backend.ExtAttrs

set_option linter.unusedSimpArgs false

/-! ## Genuine x86-64 `.text` byte streams for the four scalar `SipRound.lean` functions -/

/-- Exact 19 `.text` bytes emitted for `<l_sipRoundV0>` on x86-64 Linux `-O3` (`lto = off`):
    `lea (%rdi,%rsi,1),%rax; rol $0xd,%rsi; xor %rax,%rsi; rol $0x20,%rax; add %rsi,%rax; ret`. -/
def x86SipRoundV0Bytes : List UInt8 :=
  [0x48, 0x8d, 0x04, 0x37,
   0x48, 0xc1, 0xc6, 0x0d,
   0x48, 0x31, 0xc6,
   0x48, 0xc1, 0xc0, 0x20,
   0x48, 0x01, 0xf0,
   0xc3]

/-- Exact 13 `.text` bytes emitted for `<l_rotl32Chacha>` on x86-64 Linux `-O3` (`lto = off`):
    `mov %esi,%ecx; mov %edi,%eax; rol %cl,%eax; test $0x1f,%cl; cmove %edi,%eax; ret`. -/
def x86Rotl32ChachaBytes : List UInt8 :=
  [0x89, 0xf1,
   0x89, 0xf8,
   0xd3, 0xc0,
   0xf6, 0xc1, 0x1f,
   0x0f, 0x44, 0xc7,
   0xc3]

/-- 44-byte two-function linked `.text` image: `<_lean_main>` (15 bytes: `cmp %rsi,%rdi; je +6;
    call rel32 +5; ret; mov %rdi,%rax; ret`) followed by `<l_sipRoundV1>` at offset 15
    (`je +6` jumps to offset 11, the early-return `mov %rdi,%rax; ret`; `call +5` resolves to
    offset 15, the `l_sipRoundV1` entry). -/
def x86LinkedCallerAndSipRoundV1Bytes : List UInt8 :=
  ([0x48, 0x39, 0xf7,
    0x74, 0x06,
    0xe8, 0x05, 0x00, 0x00, 0x00,
    0xc3,
    0x48, 0x89, 0xf8,
    0xc3] ++ x86SipRoundV1Bytes)

/-- 44-byte two-function linked `.text` image with `<l_sipRoundV1>` placed BEFORE the caller,
    exercising backward `jne rel8` (`-11` = `0xf5`) and negative `call rel32` (`-34` = `0xdeffffff`):
    * `[0..29)`: `<l_sipRoundV1>` (29 bytes)
    * `29`: `call rel32 -34` (`e8 de ff ff ff`, nextPc = 34, target = 0)
    * `34`: `ret` (`c3`)
    * `35` (entry): `cmp %rsi,%rdi` (`48 39 f7`, nextPc = 38)
    * `38`: `jne rel8 -11` (`75 f5`, nextPc = 40, target = 29 when `v0 != v1`)
    * `40`: `mov %rdi,%rax` (`48 89 f8`, nextPc = 43)
    * `43`: `ret` (`c3`). -/
def x86BackwardCallAndBranchBytes : List UInt8 :=
  (x86SipRoundV1Bytes ++
    [0xe8, 0xde, 0xff, 0xff, 0xff,
     0xc3,
     0x48, 0x39, 0xf7,
     0x75, 0xf5,
     0x48, 0x89, 0xf8,
     0xc3])

/-- 6-byte underflowing-PC image: `call rel32 -10` (`e8 f6 ff ff ff`) at `pc = 0` (`5 + (-10) = -5 < 0`). -/
def x86UnderflowCallBytes : List UInt8 :=
  [0xe8, 0xf6, 0xff, 0xff, 0xff, 0xc3]

/-- 3-byte underflowing-PC image: `jne rel8 -5` (`75 fb`) at `pc = 0` (`2 + (-5) = -3 < 0`, `zf = false`). -/
def x86UnderflowJneBytes : List UInt8 :=
  [0x75, 0xfb, 0xc3]

/-! ## Pure-kernel helper lemmas -/

/-- Two's-complement `truncate 8` low-byte mask test for a 64-bit value. -/
private theorem trunc8_mask_zero_iff (v : BitVec 64) :
    ((v.truncate 8) &&& (BitVec.ofNat 8 63) == 0#8) =
      ((v &&& (BitVec.ofNat 64 63)) == 0#64) := by
  have h1 : ((v.truncate 8) &&& (BitVec.ofNat 8 63)).toNat = v.toNat % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    show (v.toNat % 256) &&& 63 = v.toNat % 64
    rw [Nat.and_two_pow_sub_one_eq_mod (n := 6)]
    exact Nat.mod_mul_right_mod v.toNat 64 4
  have h2 : (v &&& (BitVec.ofNat 64 63)).toNat = v.toNat % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    show v.toNat &&& 63 = v.toNat % 64
    rw [Nat.and_two_pow_sub_one_eq_mod (n := 6)]
  have h0_8 : (0#8 : BitVec 8).toNat = 0 := rfl
  have h0_64 : (0#64 : BitVec 64).toNat = 0 := rfl
  have heq : ((v.truncate 8) &&& (BitVec.ofNat 8 63)) = 0#8 ↔
      (v &&& (BitVec.ofNat 64 63)) = 0#64 := by
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [h2, ← h1, h, h0_8]; rfl
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [h1, ← h2, h, h0_64]; rfl
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, heq]

/-- Two's-complement `truncate 8` low-byte mask test for a 32-bit value. -/
private theorem trunc8_mask31_zero_iff (v : BitVec 32) :
    ((v.truncate 8) &&& (BitVec.ofNat 8 31) == 0#8) =
      ((v &&& (BitVec.ofNat 32 31)) == 0#32) := by
  have h1 : ((v.truncate 8) &&& (BitVec.ofNat 8 31)).toNat = v.toNat % 32 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    show (v.toNat % 256) &&& 31 = v.toNat % 32
    rw [Nat.and_two_pow_sub_one_eq_mod (n := 5)]
    exact Nat.mod_mul_right_mod v.toNat 32 8
  have h2 : (v &&& (BitVec.ofNat 32 31)).toNat = v.toNat % 32 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    show v.toNat &&& 31 = v.toNat % 32
    rw [Nat.and_two_pow_sub_one_eq_mod (n := 5)]
  have h0_8 : (0#8 : BitVec 8).toNat = 0 := rfl
  have h0_32 : (0#32 : BitVec 32).toNat = 0 := rfl
  have heq : ((v.truncate 8) &&& (BitVec.ofNat 8 31)) = 0#8 ↔
      (v &&& (BitVec.ofNat 32 31)) = 0#32 := by
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [h2, ← h1, h, h0_8]; rfl
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [h1, ← h2, h, h0_32]; rfl
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, heq]

/-- BitVec-level form of `rotl32ChachaSpec`. -/
private theorem rotl32ChachaSpec_bitvec (x r : UInt32) :
    (rotl32ChachaSpec x r).toBitVec =
      if (r.toBitVec &&& 31#32) == 0#32 then x.toBitVec
      else (x.toBitVec <<< ((r.toBitVec &&& 31#32) &&& 31#32)) |||
           (x.toBitVec >>> ((32#32 - (r.toBitVec &&& 31#32)) &&& 31#32)) := by
  unfold rotl32ChachaSpec
  dsimp only
  have u32_mod32_eq_and31 (a : BitVec 32) : a % 32 = a &&& 31#32 := by
    apply BitVec.eq_of_toNat_eq
    change a.toNat % 32 = a.toNat &&& (2 ^ 5 - 1)
    exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 5).symm
  have hbeq : ((r &&& 31) == 0) = ((r.toBitVec &&& 31#32) == 0#32) := by
    cases h1 : ((r &&& 31) == 0) <;> cases h2 : ((r.toBitVec &&& 31#32) == 0#32)
    · rfl
    · exfalso
      have h1' : r &&& 31 ≠ 0 := beq_eq_false_iff_ne.mp h1
      have h2' : r.toBitVec &&& 31#32 = 0#32 := beq_iff_eq.mp h2
      apply h1'
      apply UInt32.eq_of_toBitVec_eq
      simpa [UInt32.toBitVec_and] using h2'
    · exfalso
      have h1' : r &&& 31 = 0 := beq_iff_eq.mp h1
      have h2' : r.toBitVec &&& 31#32 ≠ 0#32 := beq_eq_false_iff_ne.mp h2
      apply h2'
      have := congrArg UInt32.toBitVec h1'
      simpa [UInt32.toBitVec_and] using this
    · rfl
  rw [hbeq]
  have hrot : ((x <<< (r &&& 31)) ||| (x >>> (32 - (r &&& 31)))).toBitVec =
      (x.toBitVec <<< ((r.toBitVec &&& 31#32) &&& 31#32)) |||
      (x.toBitVec >>> ((32#32 - (r.toBitVec &&& 31#32)) &&& 31#32)) := by
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
      UInt32.toBitVec_and, UInt32.toBitVec_sub, u32_mod32_eq_and31]
    rfl
  cases ((r.toBitVec &&& 31#32) == 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte, hrot]
  · simp only [↓reduceIte]

@[simp] private theorem ite_state_pc (c : Prop) [Decidable c] (s1 s2 : X86State) :
    (if c then s1 else s2).pc = if c then s1.pc else s2.pc := by split <;> rfl
@[simp] private theorem ite_state_callStack (c : Prop) [Decidable c] (s1 s2 : X86State) :
    (if c then s1 else s2).callStack = if c then s1.callStack else s2.callStack := by split <;> rfl
@[simp] private theorem ite_state_zf (c : Prop) [Decidable c] (s1 s2 : X86State) :
    (if c then s1 else s2).zf = if c then s1.zf else s2.zf := by split <;> rfl
@[simp] private theorem ite_state_regs (c : Prop) [Decidable c] (s1 s2 : X86State) :
    (if c then s1 else s2).regs = if c then s1.regs else s2.regs := by split <;> rfl
@[simp] private theorem ite_apply_Reg (c : Prop) [Decidable c] (f g : Reg → BitVec 64) (r : Reg) :
    (if c then f else g) r = if c then f r else g r := by split <;> rfl

private theorem zeroExtend_truncate32 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  simp
  omega

private theorem zeroExtend_truncate8 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 8 = v.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  simp


/-! ## Individual-instruction decode facts (`rfl`) -/

private theorem dec_v0_0 :
    decodeX86At x86SipRoundV0Bytes 0 = some (X86Instr.leaSib true .rax .rdi .rsi, 4) := rfl
private theorem dec_v0_4 :
    decodeX86At x86SipRoundV0Bytes 4 = some (X86Instr.rolImm true .rsi 0x0d, 8) := rfl
private theorem dec_v0_8 :
    decodeX86At x86SipRoundV0Bytes 8 = some (X86Instr.xorRM true .rsi .rax, 11) := rfl
private theorem dec_v0_11 :
    decodeX86At x86SipRoundV0Bytes 11 = some (X86Instr.rolImm true .rax 0x20, 15) := rfl
private theorem dec_v0_15 :
    decodeX86At x86SipRoundV0Bytes 15 = some (X86Instr.addRM true .rax .rsi, 18) := rfl
private theorem dec_v0_18 :
    decodeX86At x86SipRoundV0Bytes 18 = some (X86Instr.ret, 19) := rfl

private theorem dec_r32_0 :
    decodeX86At x86Rotl32ChachaBytes 0 = some (X86Instr.movRM false .rcx .rsi, 2) := rfl
private theorem dec_r32_2 :
    decodeX86At x86Rotl32ChachaBytes 2 = some (X86Instr.movRM false .rax .rdi, 4) := rfl
private theorem dec_r32_4 :
    decodeX86At x86Rotl32ChachaBytes 4 = some (X86Instr.rolCl false .rax, 6) := rfl
private theorem dec_r32_6 :
    decodeX86At x86Rotl32ChachaBytes 6 = some (X86Instr.testImm8 .rcx 0x1f, 9) := rfl
private theorem dec_r32_9 :
    decodeX86At x86Rotl32ChachaBytes 9 = some (X86Instr.cmove false .rax .rdi, 12) := rfl
private theorem dec_r32_12 :
    decodeX86At x86Rotl32ChachaBytes 12 = some (X86Instr.ret, 13) := rfl

private theorem dec_link_0 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 0 =
      some (X86Instr.cmpRM true .rdi .rsi, 3) := rfl
private theorem dec_link_3 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 3 =
      some (X86Instr.jeRel8 6, 5) := rfl
private theorem dec_link_5 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 5 =
      some (X86Instr.callRel32 5, 10) := rfl
private theorem dec_link_10 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 10 =
      some (X86Instr.ret, 11) := rfl
private theorem dec_link_11 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 11 =
      some (X86Instr.movRM true .rax .rdi, 14) := rfl
private theorem dec_link_14 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 14 =
      some (X86Instr.ret, 15) := rfl

private theorem dec_v1_0 :
    decodeX86At x86SipRoundV1Bytes 0 = some (X86Instr.leaSib true .rcx .rdi .rsi, 4) := rfl
private theorem dec_v1_4 :
    decodeX86At x86SipRoundV1Bytes 4 = some (X86Instr.movRM true .rax .rsi, 7) := rfl
private theorem dec_v1_7 :
    decodeX86At x86SipRoundV1Bytes 7 = some (X86Instr.rolImm true .rax 0x0d, 11) := rfl
private theorem dec_v1_11 :
    decodeX86At x86SipRoundV1Bytes 11 = some (X86Instr.xorRM true .rax .rcx, 14) := rfl
private theorem dec_v1_14 :
    decodeX86At x86SipRoundV1Bytes 14 = some (X86Instr.rolImm true .rcx 0x20, 18) := rfl
private theorem dec_v1_18 :
    decodeX86At x86SipRoundV1Bytes 18 = some (X86Instr.addRM true .rcx .rax, 21) := rfl
private theorem dec_v1_21 :
    decodeX86At x86SipRoundV1Bytes 21 = some (X86Instr.rolImm true .rax 0x11, 25) := rfl
private theorem dec_v1_25 :
    decodeX86At x86SipRoundV1Bytes 25 = some (X86Instr.xorRM true .rax .rcx, 28) := rfl
private theorem dec_v1_28 :
    decodeX86At x86SipRoundV1Bytes 28 = some (X86Instr.ret, 29) := rfl


/-- **Theorem 1:** the variable-length byte decoder + fuel-bounded evaluator executes the
    `<l_rotl64Sip>` `.text` image (`x86Rotl64SipBytes`, 17 bytes) to `(rotl64SipSpec x r).toBitVec`
    for every `x r : UInt64`. -/
theorem x86_rotl64Sip_tv_correct (x r : UInt64) :
    execX86TwoArg64 x86Rotl64SipBytes 16 0 x.toBitVec r.toBitVec =
      some (rotl64SipSpec x r).toBitVec := by
  have d0 : decodeX86At x86Rotl64SipBytes 0 = some (X86Instr.movRM true .rcx .rsi, 3) := rfl
  have d3 : decodeX86At x86Rotl64SipBytes 3 = some (X86Instr.movRM true .rax .rdi, 6) := rfl
  have d6 : decodeX86At x86Rotl64SipBytes 6 = some (X86Instr.rolCl true .rax, 9) := rfl
  have d9 : decodeX86At x86Rotl64SipBytes 9 = some (X86Instr.testImm8 .rcx 0x3f, 12) := rfl
  have d12 : decodeX86At x86Rotl64SipBytes 12 = some (X86Instr.cmove true .rax .rdi, 16) := rfl
  have d16 : decodeX86At x86Rotl64SipBytes 16 = some (X86Instr.ret, 17) := rfl
  unfold execX86TwoArg64
  show runFuel x86Rotl64SipBytes 16 (initState 0 x.toBitVec r.toBitVec) = _
  unfold runFuel initState
  simp only [d0, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [d3, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [d6, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [d9, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [d12, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [d16, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  simp only [x86Rotl64Sip, x86Rol64, read64, Bool.false_eq_true, ite_false, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs, ite_self]
  simp only [ite_apply_Reg]
  have hiff : ((BitVec.truncate 8 r.toBitVec &&& BitVec.ofNat 8 (UInt8.toNat 63)) == 0#8) =
      ((r.toBitVec &&& 63#64) == 0#64) := trunc8_mask_zero_iff r.toBitVec
  rw [hiff]
  rw [rotl64SipSpec_bitvec]
  cases h : ((r.toBitVec &&& 63#64) == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : (64#64 - (r.toBitVec &&& 63#64)) &&& 63#64 = 64#64 - (r.toBitVec &&& 63#64) := by
      have hnz : (r.toBitVec &&& 63#64).toNat ≠ 0 := by
        intro hz
        have : r.toBitVec &&& 63#64 = 0#64 := BitVec.eq_of_toNat_eq hz
        rw [this] at h
        exact absurd h (by decide)
      have hle : (r.toBitVec &&& 63#64).toNat ≤ 63 := by
        rw [BitVec.toNat_and]
        exact Nat.and_le_right
      apply BitVec.eq_of_toNat_eq
      have hlt64 : (64#64 - (r.toBitVec &&& 63#64)).toNat < 64 := by
        rw [BitVec.toNat_sub_of_le (by show (r.toBitVec &&& 63#64).toNat ≤ 64; omega)]
        change 64 - (r.toBitVec &&& 63#64).toNat < 64
        omega
      change (64#64 - (r.toBitVec &&& 63#64)).toNat &&& (2 ^ 6 - 1) =
        (64#64 - (r.toBitVec &&& 63#64)).toNat
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt hlt64
    have hs : (r.toBitVec &&& 63#64) &&& 63#64 = r.toBitVec &&& 63#64 := by
      rw [BitVec.and_assoc, BitVec.and_self]
    rw [hsub, hs]
    unfold rol64
    simp only [h, Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]


/-- **Theorem 2:** the byte decoder + evaluator executes the 19-byte `<l_sipRoundV0>` `.text`
    image (`x86SipRoundV0Bytes`) to `(sipRoundV0Spec v0 v1).toBitVec` for every `v0 v1 : UInt64`. -/
theorem x86_sipRoundV0_tv_correct (v0 v1 : UInt64) :
    execX86TwoArg64 x86SipRoundV0Bytes 16 0 v0.toBitVec v1.toBitVec =
      some (sipRoundV0Spec v0 v1).toBitVec := by
  have h13 : (rotl64SipSpec v1 13).toBitVec = x86Rol64 v1.toBitVec 0xd#64 := by
    rw [← x86Rotl64Sip_correct v1 13]; rfl
  have h32 : (rotl64SipSpec (v0 + v1) 32).toBitVec = x86Rol64 (v0.toBitVec + v1.toBitVec) 0x20#64 := by
    rw [← x86Rotl64Sip_correct (v0 + v1) 32, UInt64.toBitVec_add]; rfl
  unfold execX86TwoArg64
  show runFuel x86SipRoundV0Bytes 16 (initState 0 v0.toBitVec v1.toBitVec) = _
  unfold runFuel initState
  simp only [dec_v0_0, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v0_4, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v0_8, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v0_11, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v0_15, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v0_18, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  unfold sipRoundV0Spec
  dsimp only
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_xor, h32, h13, x86Rol64, rol64]
  rfl


/-- **Theorem 3:** the byte decoder + evaluator executes the 29-byte `<l_sipRoundV1>` `.text`
    image (`x86SipRoundV1Bytes`) to `(sipRoundV1Spec v0 v1).toBitVec` for every `v0 v1 : UInt64`. -/
theorem x86_sipRoundV1_tv_correct (v0 v1 : UInt64) :
    execX86TwoArg64 x86SipRoundV1Bytes 16 0 v0.toBitVec v1.toBitVec =
      some (sipRoundV1Spec v0 v1).toBitVec := by
  have h13 : (rotl64SipSpec v1 13).toBitVec = x86Rol64 v1.toBitVec 0xd#64 := by
    rw [← x86Rotl64Sip_correct v1 13]; rfl
  have h32 : (rotl64SipSpec (v0 + v1) 32).toBitVec = x86Rol64 (v0.toBitVec + v1.toBitVec) 0x20#64 := by
    rw [← x86Rotl64Sip_correct (v0 + v1) 32, UInt64.toBitVec_add]; rfl
  have h17 : (rotl64SipSpec (rotl64SipSpec v1 13 ^^^ (v0 + v1)) 17).toBitVec =
      x86Rol64 (x86Rol64 v1.toBitVec 0xd#64 ^^^ (v0.toBitVec + v1.toBitVec)) 0x11#64 := by
    rw [← x86Rotl64Sip_correct _ 17, UInt64.toBitVec_xor, h13, UInt64.toBitVec_add]; rfl
  unfold execX86TwoArg64
  show runFuel x86SipRoundV1Bytes 16 (initState 0 v0.toBitVec v1.toBitVec) = _
  unfold runFuel initState
  simp only [dec_v1_0, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v1_4, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v1_7, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v1_11, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v1_14, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v1_18, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v1_21, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v1_25, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_v1_28, stepInstr, branchTarget, write64, read64, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  unfold sipRoundV1Spec
  dsimp only
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_add, h17, h32, h13, x86Rol64, rol64]
  rfl


/-- **Theorem 4:** the byte decoder + 32-bit entry evaluator executes the 13-byte
    `<l_rotl32Chacha>` `.text` image (`x86Rotl32ChachaBytes`) to
    `(rotl32ChachaSpec x r).toBitVec` for every `x r : UInt32`. -/
theorem x86_rotl32Chacha_tv_correct (x r : UInt32) :
    execX86TwoArg32 x86Rotl32ChachaBytes 16 0 x.toBitVec r.toBitVec =
      some (rotl32ChachaSpec x r).toBitVec := by
  unfold execX86TwoArg32 execX86TwoArg64
  show (runFuel x86Rotl32ChachaBytes 16
      (initState 0 (x.toBitVec.zeroExtend 64) (r.toBitVec.zeroExtend 64))).map (·.truncate 32) = _
  unfold runFuel initState
  simp only [dec_r32_0, stepInstr, branchTarget, write64, write32, read64, read32, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_r32_2, stepInstr, branchTarget, write64, write32, read64, read32, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_r32_4, stepInstr, branchTarget, write64, write32, read64, read32, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_r32_6, stepInstr, branchTarget, write64, write32, read64, read32, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_r32_9, stepInstr, branchTarget, write64, write32, read64, read32, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  rw [runFuel]
  simp only [dec_r32_12, stepInstr, branchTarget, write64, write32, read64, read32, setReg, decide_true, ite_true, Bool.false_eq_true, ite_false]
  simp only [read64, read32, Bool.false_eq_true, ite_false, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs, ite_self]
  simp only [ite_apply_Reg]
  have h31 : BitVec.ofNat 8 (UInt8.toNat 31) = 31#8 := rfl
  simp only [h31]
  rw [zeroExtend_truncate32 x.toBitVec, zeroExtend_truncate32 r.toBitVec]
  simp only [zeroExtend_truncate8 x.toBitVec, zeroExtend_truncate8 r.toBitVec]
  rw [trunc8_mask31_zero_iff r.toBitVec]
  rw [rotl32ChachaSpec_bitvec]
  simp only [Option.map_some]
  rw [zeroExtend_truncate32]
  cases h : ((r.toBitVec &&& 31#32) == 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rw [zeroExtend_truncate32]
    have hs : (r.toBitVec &&& 31#32) &&& 31#32 = r.toBitVec &&& 31#32 := by
      rw [BitVec.and_assoc, BitVec.and_self]
    have hsub : (32#32 - (r.toBitVec &&& 31#32)) &&& 31#32 = 32#32 - (r.toBitVec &&& 31#32) := by
      have hnz : (r.toBitVec &&& 31#32).toNat ≠ 0 := by
        intro hz
        have : r.toBitVec &&& 31#32 = 0#32 := BitVec.eq_of_toNat_eq hz
        rw [this] at h
        exact absurd h (by decide)
      have hle : (r.toBitVec &&& 31#32).toNat ≤ 31 := by
        rw [BitVec.toNat_and]
        exact Nat.and_le_right
      apply BitVec.eq_of_toNat_eq
      have hlt32 : (32#32 - (r.toBitVec &&& 31#32)).toNat < 32 := by
        rw [BitVec.toNat_sub_of_le (by show (r.toBitVec &&& 31#32).toNat ≤ 32; omega)]
        change 32 - (r.toBitVec &&& 31#32).toNat < 32
        omega
      change (32#32 - (r.toBitVec &&& 31#32)).toNat &&& (2 ^ 5 - 1) =
        (32#32 - (r.toBitVec &&& 31#32)).toNat
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt hlt32
    rw [hs, hsub]
    unfold rol32
    simp only [zeroExtend_truncate32, h, Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, Option.some.injEq]
    rw [zeroExtend_truncate32]


/-- **Theorem 5:** composes the parsed `.lnir.ll` `LeanNative.Backend.LLVMAst.execFn` semantics of
    `l_sipRoundV1` (`sipRoundV1_emitted_llvm_correct`) with the x86-64 ELF `.text`
    byte-decoder translation validation (`x86_sipRoundV1_tv_correct`). -/
theorem x86_sipRoundV1_llvm_to_elf_bytes_correct (v0 v1 : UInt64) :
    ∃ (llText : String) (llEmit : LeanNative.Backend.LLVMAst.LLVMModule) (fnEmit : LeanNative.Backend.LLVMAst.LLVMFn) (k₀ : Nat),
      emitModuleLLVMExtAttr?
        (selected sipRoundPath sipRoundRawModule [] .x86_64) .x86_64 = some llText ∧
      LeanNative.Backend.LLVMAst.parseModule llText = some llEmit ∧
      llEmit.fns.find? (·.name == "l_sipRoundV1") = some fnEmit ∧
      (∀ k, k₀ ≤ k →
        LeanNative.Backend.LLVMAst.execFn llEmit fnEmit [.bits .i64 v0.toBitVec, .bits .i64 v1.toBitVec] (k + 1) =
          .returned (some (.bits .i64 (sipRoundV1Spec v0 v1).toBitVec))) ∧
      execX86TwoArg64 x86SipRoundV1Bytes 16 0 v0.toBitVec v1.toBitVec =
        some (sipRoundV1Spec v0 v1).toBitVec := by
  obtain ⟨llText, _llSel, llEmit, fnEmit, N, hEmit, _hlSel, hParse, _hSafe, hfn, hk⟩ :=
    LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct v0 v1
  exact ⟨llText, llEmit, fnEmit, N, hEmit, hParse, hfn, fun k hle => hk k hle,
    x86_sipRoundV1_tv_correct v0 v1⟩

private theorem dec_link_15 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 15 =
      some (X86Instr.leaSib true .rcx .rdi .rsi, 19) := rfl
private theorem dec_link_19 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 19 =
      some (X86Instr.movRM true .rax .rsi, 22) := rfl
private theorem dec_link_22 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 22 =
      some (X86Instr.rolImm true .rax 0x0d, 26) := rfl
private theorem dec_link_26 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 26 =
      some (X86Instr.xorRM true .rax .rcx, 29) := rfl
private theorem dec_link_29 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 29 =
      some (X86Instr.rolImm true .rcx 0x20, 33) := rfl
private theorem dec_link_33 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 33 =
      some (X86Instr.addRM true .rcx .rax, 36) := rfl
private theorem dec_link_36 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 36 =
      some (X86Instr.rolImm true .rax 0x11, 40) := rfl
private theorem dec_link_40 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 40 =
      some (X86Instr.xorRM true .rax .rcx, 43) := rfl
private theorem dec_link_43 :
    decodeX86At x86LinkedCallerAndSipRoundV1Bytes 43 =
      some (X86Instr.ret, 44) := rfl

/-- **Theorem 6:** the linked `<caller>` `.text` image (`cmp rdi,rsi; je +6; call +5;
    ret; mov rax,rdi; ret` followed by `<l_sipRoundV1>`) evaluates to `v0` when the two
    arguments are equal and otherwise to `sipRoundV1Spec v0 v1`, exercising the
    decoder's `jeRel8`, `callRel32`, `ret`, and `cmpRM` `zf` semantics end to end. -/
theorem x86_linked_call_and_branch_tv_correct (v0 v1 : UInt64) :
    execX86TwoArg64 x86LinkedCallerAndSipRoundV1Bytes 32 0 v0.toBitVec v1.toBitVec =
      some (if v0 == v1 then v0.toBitVec else (sipRoundV1Spec v0 v1).toBitVec) := by
  have hEq : (v0.toBitVec == v1.toBitVec) = (v0 == v1) := rfl
  have h13 : (rotl64SipSpec v1 13).toBitVec = x86Rol64 v1.toBitVec 0xd#64 := by
    rw [← x86Rotl64Sip_correct v1 13]; rfl
  have h32 : (rotl64SipSpec (v0 + v1) 32).toBitVec = x86Rol64 (v0.toBitVec + v1.toBitVec) 0x20#64 := by
    rw [← x86Rotl64Sip_correct (v0 + v1) 32, UInt64.toBitVec_add]; rfl
  have h17 : (rotl64SipSpec (rotl64SipSpec v1 13 ^^^ (v0 + v1)) 17).toBitVec =
      x86Rol64 (x86Rol64 v1.toBitVec 0xd#64 ^^^ (v0.toBitVec + v1.toBitVec)) 0x11#64 := by
    rw [← x86Rotl64Sip_correct _ 17, UInt64.toBitVec_xor, h13, UInt64.toBitVec_add]; rfl
  unfold execX86TwoArg64
  show runFuel x86LinkedCallerAndSipRoundV1Bytes 32 (initState 0 v0.toBitVec v1.toBitVec) = _
  unfold runFuel
  simp only [initState, dec_link_0, stepInstr, branchTarget, read64, decide_true, ite_true,
    Bool.false_eq_true, ite_false, hEq]
  rw [runFuel]
  by_cases h : v0 == v1
  · have hb : resolveRelPc 5 (6 : Int8).toInt = some 11 := by decide
    simp only [dec_link_3, stepInstr, branchTarget, hb, h, ite_true, ite_false, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg, read64,
      Bool.false_eq_true]
    rw [runFuel]
    simp only [dec_link_11, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false, h]
    rw [runFuel]
    simp only [dec_link_14, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs,
      ite_self, ite_apply_Reg, Bool.false_eq_true, ite_false, read64, h, ite_true]
  · have hn : (v0 == v1) = false := by simp [h]
    have hc15 : resolveRelPc 10 (5 : Int32).toInt = some 15 := by decide
    simp only [dec_link_3, stepInstr, branchTarget, h, ite_true, ite_false, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg, read64,
      Bool.false_eq_true, not_true_eq_false, hn]
    rw [runFuel]
    simp only [dec_link_5, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs,
      ite_self, ite_apply_Reg, Bool.false_eq_true, ite_false, hc15]
    rw [runFuel]
    simp only [dec_link_15, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_link_19, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_link_22, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_link_26, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_link_29, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_link_33, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_link_36, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_link_40, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_link_43, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs,
      ite_self, ite_apply_Reg, Bool.false_eq_true, ite_false, read64]
    rw [runFuel]
    simp only [dec_link_10, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs,
      ite_self, ite_apply_Reg, Bool.false_eq_true, ite_false]
    simp only [read64]
    unfold sipRoundV1Spec
    dsimp only
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_add, h17, h32, h13, x86Rol64, rol64]
    rfl

/-- **Theorem 7:** corrupting the `call rel32` displacement of the linked `.text` image
    (`0x05 → 0x09`, targeting `<l_sipRoundV1>`'s `mov` instead of its `lea` prologue)
    makes the evaluated result differ from `sipRoundV1Spec 1 2` on `(1, 2)`. -/
theorem x86_bad_reloc_mutant_refuted :
    execX86TwoArg64 (x86LinkedCallerAndSipRoundV1Bytes.set 6 0x09) 32 0
      (1 : UInt64).toBitVec (2 : UInt64).toBitVec ≠
      some (sipRoundV1Spec 1 2).toBitVec := by
  decide +kernel

/-- **Theorem 8:** flipping the `cmov` condition code in `<l_rotl32Chacha>` (`0x44 → 0x45`,
    `cmove → cmovne`) makes the evaluated result differ from `rotl32ChachaSpec 1 1`. -/
theorem x86_flip_cmov_mutant_refuted :
    execX86TwoArg32 (x86Rotl32ChachaBytes.set 10 0x45) 16 0
      (1 : UInt32).toBitVec (1 : UInt32).toBitVec ≠
      some (rotl32ChachaSpec 1 1).toBitVec := by
  decide +kernel

private theorem dec_back_0 :
    decodeX86At x86BackwardCallAndBranchBytes 0 =
      some (X86Instr.leaSib true .rcx .rdi .rsi, 4) := rfl
private theorem dec_back_4 :
    decodeX86At x86BackwardCallAndBranchBytes 4 =
      some (X86Instr.movRM true .rax .rsi, 7) := rfl
private theorem dec_back_7 :
    decodeX86At x86BackwardCallAndBranchBytes 7 =
      some (X86Instr.rolImm true .rax 0x0d, 11) := rfl
private theorem dec_back_11 :
    decodeX86At x86BackwardCallAndBranchBytes 11 =
      some (X86Instr.xorRM true .rax .rcx, 14) := rfl
private theorem dec_back_14 :
    decodeX86At x86BackwardCallAndBranchBytes 14 =
      some (X86Instr.rolImm true .rcx 0x20, 18) := rfl
private theorem dec_back_18 :
    decodeX86At x86BackwardCallAndBranchBytes 18 =
      some (X86Instr.addRM true .rcx .rax, 21) := rfl
private theorem dec_back_21 :
    decodeX86At x86BackwardCallAndBranchBytes 21 =
      some (X86Instr.rolImm true .rax 0x11, 25) := rfl
private theorem dec_back_25 :
    decodeX86At x86BackwardCallAndBranchBytes 25 =
      some (X86Instr.xorRM true .rax .rcx, 28) := rfl
private theorem dec_back_28 :
    decodeX86At x86BackwardCallAndBranchBytes 28 =
      some (X86Instr.ret, 29) := rfl
private theorem dec_back_29 :
    decodeX86At x86BackwardCallAndBranchBytes 29 =
      some (X86Instr.callRel32 (-34), 34) := rfl
private theorem dec_back_34 :
    decodeX86At x86BackwardCallAndBranchBytes 34 =
      some (X86Instr.ret, 35) := rfl
private theorem dec_back_35 :
    decodeX86At x86BackwardCallAndBranchBytes 35 =
      some (X86Instr.cmpRM true .rdi .rsi, 38) := rfl
private theorem dec_back_38 :
    decodeX86At x86BackwardCallAndBranchBytes 38 =
      some (X86Instr.jneRel8 (-11), 40) := rfl
private theorem dec_back_40 :
    decodeX86At x86BackwardCallAndBranchBytes 40 =
      some (X86Instr.movRM true .rax .rdi, 43) := rfl
private theorem dec_back_43 :
    decodeX86At x86BackwardCallAndBranchBytes 43 =
      some (X86Instr.ret, 44) := rfl

/-- **Theorem 9:** a linked `.text` image whose caller precedes `<l_sipRoundV1>` in execution
    order via a backward `jne rel8` (`-11`) and a negative `call rel32` (`-34`) executes
    faithfully to completion for every `v0 v1 : UInt64`, returning `v0` when `v0 == v1` and
    `sipRoundV1Spec v0 v1` otherwise. -/
theorem x86_backward_call_and_branch_tv_correct (v0 v1 : UInt64) :
    execX86TwoArg64 x86BackwardCallAndBranchBytes 32 35 v0.toBitVec v1.toBitVec =
      some (if v0 == v1 then v0.toBitVec else (sipRoundV1Spec v0 v1).toBitVec) := by
  have hEq : (v0.toBitVec == v1.toBitVec) = (v0 == v1) := rfl
  have h13 : (rotl64SipSpec v1 13).toBitVec = x86Rol64 v1.toBitVec 0xd#64 := by
    rw [← x86Rotl64Sip_correct v1 13]; rfl
  have h32 : (rotl64SipSpec (v0 + v1) 32).toBitVec = x86Rol64 (v0.toBitVec + v1.toBitVec) 0x20#64 := by
    rw [← x86Rotl64Sip_correct (v0 + v1) 32, UInt64.toBitVec_add]; rfl
  have h17 : (rotl64SipSpec (rotl64SipSpec v1 13 ^^^ (v0 + v1)) 17).toBitVec =
      x86Rol64 (x86Rol64 v1.toBitVec 0xd#64 ^^^ (v0.toBitVec + v1.toBitVec)) 0x11#64 := by
    rw [← x86Rotl64Sip_correct _ 17, UInt64.toBitVec_xor, h13, UInt64.toBitVec_add]; rfl
  unfold execX86TwoArg64
  show runFuel x86BackwardCallAndBranchBytes 32 (initState 35 v0.toBitVec v1.toBitVec) = _
  unfold runFuel
  simp only [initState, dec_back_35, stepInstr, branchTarget, read64, decide_true, ite_true,
    Bool.false_eq_true, ite_false, hEq]
  rw [runFuel]
  by_cases h : v0 == v1
  · simp only [dec_back_38, stepInstr, branchTarget, h, Bool.not_true, ite_true, ite_false,
      ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      read64, Bool.false_eq_true]
    rw [runFuel]
    simp only [dec_back_40, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false, h]
    rw [runFuel]
    simp only [dec_back_43, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs,
      ite_self, ite_apply_Reg, Bool.false_eq_true, ite_false, read64, h, ite_true]
  · have hn : (v0 == v1) = false := by simp [h]
    have hb29 : resolveRelPc 40 (-11 : Int8).toInt = some 29 := by decide
    have hc0 : resolveRelPc 34 (-34 : Int32).toInt = some 0 := by decide
    simp only [dec_back_38, stepInstr, branchTarget, hn, Bool.not_false, hb29, h, ite_true,
      ite_false, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs, ite_self,
      ite_apply_Reg, read64, Bool.false_eq_true]
    rw [runFuel]
    simp only [dec_back_29, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs,
      ite_self, ite_apply_Reg, Bool.false_eq_true, ite_false, hc0]
    rw [runFuel]
    simp only [dec_back_0, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_back_4, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_back_7, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_back_11, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_back_14, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_back_18, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_back_21, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_back_25, stepInstr, branchTarget, write64, read64, setReg, ite_state_pc,
      ite_state_callStack, ite_state_zf, ite_state_regs, ite_self, ite_apply_Reg,
      Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [dec_back_28, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs,
      ite_self, ite_apply_Reg, Bool.false_eq_true, ite_false, read64]
    rw [runFuel]
    simp only [dec_back_34, ite_state_pc, ite_state_callStack, ite_state_zf, ite_state_regs,
      ite_self, ite_apply_Reg, Bool.false_eq_true, ite_false]
    simp only [read64]
    unfold sipRoundV1Spec
    dsimp only
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_add, h17, h32, h13, x86Rol64, rol64]
    rfl

/-- **Theorem 10:** an underflowing negative target PC (`Int.ofNat nextPc + disp.toInt < 0`)
    on either `call rel32` or `jne rel8` faults (`none`) instead of clamping to `pc = 0`. -/
theorem x86_underflow_target_pc_faults (v0 v1 : UInt64) :
    execX86TwoArg64 x86UnderflowCallBytes 16 0 v0.toBitVec v1.toBitVec = none ∧
    execX86TwoArg64 x86UnderflowJneBytes 16 0 v0.toBitVec v1.toBitVec = none := by
  have dc : decodeX86At x86UnderflowCallBytes 0 = some (X86Instr.callRel32 (-10), 5) := rfl
  have dj : decodeX86At x86UnderflowJneBytes 0 = some (X86Instr.jneRel8 (-5), 2) := rfl
  have hrc : resolveRelPc 5 (-10 : Int32).toInt = none := by decide
  have hrj : resolveRelPc 2 (-5 : Int8).toInt = none := by decide
  constructor
  · unfold execX86TwoArg64
    show runFuel x86UnderflowCallBytes 16 (initState 0 v0.toBitVec v1.toBitVec) = none
    unfold runFuel initState
    simp only [dc, hrc]
  · unfold execX86TwoArg64
    show runFuel x86UnderflowJneBytes 16 (initState 0 v0.toBitVec v1.toBitVec) = none
    unfold runFuel initState
    simp only [dj, stepInstr, branchTarget, Bool.not_false, ite_true, hrj]

end LeanNative.Proofs.Continuity
