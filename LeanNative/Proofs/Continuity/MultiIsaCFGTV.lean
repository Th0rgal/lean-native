import LeanNative.Semantics.MultiIsaReloc
import LeanNative.Semantics.RV32Memory
import LeanNative.Semantics.X86Machine

namespace LeanNative.Proofs.Continuity.MultiIsaCFGTV

open LeanNative.Semantics.MultiIsaReloc
open LeanNative.RV32Leaf
open LeanNative.RV32Memory
open LeanNative.Semantics.X86Machine

/-! ## Symbolic relocation applicator across all six `RelocKind` classes -/

theorem reloc_field_x86_plt32 (site target : Int) :
    relocField .x86_plt32 site target = leBytes 4 (target - (site + 5)) := rfl

theorem reloc_field_x86_pc32 (site target : Int) :
    relocField .x86_pc32 site target = leBytes 4 (target - (site + 5)) := rfl

theorem reloc_field_aarch64_call26 (site target : Int) :
    relocField .aarch64_call26 site target = wordBytes (encodeBl site target) := rfl

theorem reloc_field_aarch64_condbr19 (site target : Int) :
    relocField .aarch64_condbr19 site target = wordBytes (encodeBCond 0 site target) := rfl

theorem reloc_field_riscv_jal (site target : Int) :
    relocField .riscv_jal site target = wordBytes (encodeJal 1 (target - site)) := rfl

theorem reloc_field_riscv_branch (site target : Int) :
    relocField .riscv_branch site target = wordBytes (encodeBranch 0 10 11 (target - site)) := rfl

/-- The applicator is load-bearing: for every one of the six relocation classes, moving the
    target by one field-delta unit changes the relocated bytes. -/
theorem reloc_applicator_off_by_delta :
    applyReloc .x86_plt32 [] [] 0 6 ≠ applyReloc .x86_plt32 [] [] 0 7 ∧
    applyReloc .x86_pc32 [] [] 0 6 ≠ applyReloc .x86_pc32 [] [] 0 7 ∧
    applyReloc .aarch64_call26 [] [] 0 8 ≠ applyReloc .aarch64_call26 [] [] 0 12 ∧
    applyReloc .aarch64_condbr19 [] [] 4 16 ≠ applyReloc .aarch64_condbr19 [] [] 4 12 ∧
    applyReloc .riscv_jal [] [] 0 12 ≠ applyReloc .riscv_jal [] [] 0 8 ∧
    applyReloc .riscv_branch [] [] 0 16 ≠ applyReloc .riscv_branch [] [] 0 20 := by
  decide

/-- Independent backward-field pins with actual instruction prefixes and suffixes. -/
theorem reloc_backward_images :
    relocField .x86_plt32 10 0 = [0xf1, 0xff, 0xff, 0xff] ∧
    applyReloc .x86_plt32 [0xc3, 0xe8] [0xc3] 1 0 = [0xc3,0xe8,0xfa,0xff,0xff,0xff,0xc3] ∧
    applyReloc .x86_pc32 [0xc3, 0xe9] [0xcc] 1 0 = [0xc3,0xe9,0xfa,0xff,0xff,0xff,0xcc] ∧
    applyReloc .aarch64_call26 (wordBytes encodeRet) [0] 4 0 =
      [0xc0,3,0x5f,0xd6,0xff,0xff,0xff,0x97,0] ∧
    applyReloc .aarch64_condbr19 (wordBytes encodeRet) [0] 4 0 =
      [0xc0,3,0x5f,0xd6,0xe0,0xff,0xff,0x54,0] ∧
    applyReloc .riscv_jal (wordBytes 0x8067) [0] 4 0 = [0x67,0x80,0,0,0xef,0xf0,0xdf,0xff,0] ∧
    applyReloc .riscv_branch (wordBytes 0x8067) [0] 4 0 = [0x67,0x80,0,0,0xe3,0x0e,0xb5,0xfe,0] := by
  decide +kernel

theorem reloc_backward_mutants_refuted :
    relocField .x86_plt32 10 0 ≠ leBytes 4 (Int.ofNat ((-15 : Int).toNat)) ∧
    relocField .x86_pc32 10 0 ≠ leBytes 4 (-10) ∧
    relocField .aarch64_call26 4 0 ≠ relocField .aarch64_call26 4 4 ∧
    relocField .aarch64_condbr19 4 0 ≠ relocField .aarch64_condbr19 4 4 ∧
    relocField .riscv_jal 4 0 ≠ relocField .riscv_jal 4 4 ∧
    relocField .riscv_branch 4 0 ≠ relocField .riscv_branch 4 4 := by decide +kernel

/-- BNE selects the unequal arm at 16. The equal arm preserves both inputs until
    BEQ at 8 selects LI 2 at 24. Both arms return through JALR at 28. -/
def rvBlocks (first : Int) (second : List UInt8) (joinOffset : Int) : List UInt8 :=
  wordBytes (encodeBranch 1 10 11 first)
  ++ wordBytes (encodeLi 12 2)
  ++ second
  ++ wordBytes (encodeJal 0 16)
  ++ wordBytes (encodeLi 10 3)
  ++ wordBytes (encodeJal 0 joinOffset)
  ++ wordBytes (encodeAddi 10 12 0)
  ++ wordBytes (encodeJalr 0 1 0)

def rvImg := rvBlocks 16 (applyReloc .riscv_branch [] [] 8 24) 8

def fetchA : Fetch := LeanNative.RV32Scalar.image 0 rvImg

def st (a b ra : UInt32) : State :=
  ⟨0, fun r => if r = (10 : LeanNative.RV32Leaf.Reg) then a else if r = (11 : LeanNative.RV32Leaf.Reg) then b else if r = (1 : LeanNative.RV32Leaf.Reg) then ra else 0⟩

theorem rv_dec_0 : fetchInst fetchA 0 = some (.equality false false 10 11 16) := by decide +kernel
theorem rv_dec_4 : fetchInst fetchA 4 = some (.immediate 12 0 2) := by decide +kernel
theorem rv_dec_8 : fetchInst fetchA 8 = some (.equality false true 10 11 16) := by decide +kernel
theorem rv_dec_12 : fetchInst fetchA 12 = some (.jal 0 16) := by decide +kernel
theorem rv_dec_16 : fetchInst fetchA 16 = some (.immediate 10 0 3) := by decide +kernel
theorem rv_dec_20 : fetchInst fetchA 20 = some (.jal 0 8) := by decide +kernel
theorem rv_dec_24 : fetchInst fetchA 24 = some (.immediate 10 12 0) := by decide +kernel
theorem rv_dec_28 : fetchInst fetchA 28 = some (.jalr 0 1 0) := by decide +kernel

theorem rv_rd10 (a b ra : UInt32) : (st a b ra).read 10 = a := by
  show (if (10 : LeanNative.RV32Leaf.Reg) = 0 then 0 else _) = a; simp [st]
theorem rv_rd11 (a b ra : UInt32) : (st a b ra).read 11 = b := by
  show (if (11 : LeanNative.RV32Leaf.Reg) = 0 then 0 else _) = b; simp [st]

theorem rv_eq_nt (s : State) (a b : LeanNative.RV32Leaf.Reg) (off : UInt32)
    (h : decide (s.read a = s.read b) = false) :
    execute s (.equality false false a b off) = ({ s with pc := s.pc + off } : State) := by
  have hne : ¬ (s.read a = s.read b) := of_decide_eq_false h
  dsimp only [LeanNative.RV32Leaf.execute]
  simp only [hne, decide_false]
  rfl

theorem rv_eq_t (s : State) (a b : LeanNative.RV32Leaf.Reg) (off : UInt32)
    (h : decide (s.read a = s.read b) = true) :
    execute s (.equality false true a b off) = ({ s with pc := s.pc + off } : State) := by
  have he : s.read a = s.read b := of_decide_eq_true h
  dsimp only [LeanNative.RV32Leaf.execute]
  simp only [he, decide_true]
  rfl

theorem rv_imm (s : State) (dst src : LeanNative.RV32Leaf.Reg) (immv : UInt32) :
    execute s (.immediate dst src immv) =
      ({ s with regs := (s.write dst (s.read src + immv)).regs, pc := s.pc + 4 } : State) := rfl

theorem rv_jal (s : State) (rd1 : LeanNative.RV32Leaf.Reg) (off : UInt32) :
    execute s (.jal rd1 off) =
      ({ s with regs := (s.write rd1 (s.pc + 4)).regs, pc := s.pc + off } : State) := rfl

theorem rv_jalr (s : State) (rd1 rs : LeanNative.RV32Leaf.Reg) (immv : UInt32) :
    execute s (.jalr rd1 rs immv) =
      ({ s with regs := (s.write rd1 (s.pc + 4)).regs, pc := (s.read rs + immv) &&& 0xfffffffe } : State) := rfl

theorem rv_write0 (s : State) (v : UInt32) : s.write 0 v = s := by
  show ({ s with regs := fun reg => if reg ≠ 0 ∧ reg = 0 then v else s.regs reg } : State) = s
  congr 1; funext r; simp

/-- All eight instruction boundaries, including the inverted-branch fallback. -/
theorem rv_cfg_decodes :
    fetchInst fetchA 0 = some (.equality false false 10 11 16) ∧
    fetchInst fetchA 4 = some (.immediate 12 0 2) ∧
    fetchInst fetchA 8 = some (.equality false true 10 11 16) ∧
    fetchInst fetchA 12 = some (.jal 0 16) ∧
    fetchInst fetchA 16 = some (.immediate 10 0 3) ∧
    fetchInst fetchA 20 = some (.jal 0 8) ∧
    fetchInst fetchA 24 = some (.immediate 10 12 0) ∧
    fetchInst fetchA 28 = some (.jalr 0 1 0) :=
  ⟨rv_dec_0, rv_dec_4, rv_dec_8, rv_dec_12, rv_dec_16, rv_dec_20, rv_dec_24, rv_dec_28⟩

/-- Inverted-branch mutant: the second branch `BEQ x10,x11,+16` is flipped to
    `BNE x10,x11,+16` (condition inverted, same offset). -/
def rvInvBranchImg : List UInt8 :=
  rvBlocks 16 (wordBytes (encodeBranch 1 10 11 16)) 8

theorem rv_inv_branch_dec_8 :
    fetchInst (LeanNative.RV32Scalar.image 0 rvInvBranchImg) 8 =
      some (.equality false false 10 11 16) := by decide +kernel

theorem rv_inv_branch_mutant_refuted :
    fetchInst (LeanNative.RV32Scalar.image 0 rvInvBranchImg) 8 =
      some (.equality false false 10 11 16) ∧
    fetchInst (LeanNative.RV32Scalar.image 0 rvInvBranchImg) 8 ≠ fetchInst fetchA 8 := by
  refine ⟨rv_inv_branch_dec_8, ?_⟩
  rw [rv_inv_branch_dec_8, rv_dec_8]; decide

/-- The CFG's first block is `BNE x10,x11,+16`; it takes the target when the operands
    differ. -/
theorem rv_bne_taken (a b ra : UInt32) (h : ¬ a = b) :
    execute (st a b ra) (.equality false false 10 11 16) = ({ st a b ra with pc := 16 } : State) := by
  have hne : decide ((st a b ra).read 10 = (st a b ra).read 11) = false := by
    rw [rv_rd10, rv_rd11]; exact decide_eq_false h
  rw [rv_eq_nt _ _ _ _ hne]; rfl

/-- The second branch `BEQ x10,x11,+16` takes its target when the operands compare
    equal, and falls through by 4 otherwise. -/
theorem rv_beq_taken (s : State) (h : decide (s.read 10 = s.read 11) = true) :
    execute s (.equality false true 10 11 16) = ({ s with pc := s.pc + 16 } : State) := by
  rw [rv_eq_t _ _ _ _ h]

theorem rv_beq_fallthrough (s : State) (h : decide (s.read 10 = s.read 11) = false) :
    execute s (.equality false true 10 11 16) = ({ s with pc := s.pc + 4 } : State) := by
  have hne : ¬ (s.read 10 = s.read 11) := of_decide_eq_false h
  dsimp only [LeanNative.RV32Leaf.execute]
  simp only [hne, decide_false]
  rfl

/-- The unequal arm jumps from 20 to 28 without writing a link. -/
theorem rv_jal_epilogue (s : State) :
    execute s (.jal 0 8) = ({ s with pc := s.pc + 8 } : State) := by
  rw [rv_jal, rv_write0]

/-- Corrupting the `JAL` offset (`+8 → +4`) changes the landed `pc`: the symbolic
    branch displacement is load-bearing for the control-flow join. -/
theorem rv_jal_target_split (s : State) :
    execute s (.jal 0 8) = ({ s with pc := s.pc + 8 } : State) ∧
    execute s (.jal 0 4) = ({ s with pc := s.pc + 4 } : State) := by
  constructor <;> rw [rv_jal, rv_write0]

/-- The `JALR ra` epilogue returns to `ra &&& 0xfffffffe` and records the link. -/
theorem rv_jalr_return (s : State) :
    execute s (.jalr 0 1 0) = ({ s with regs := (s.write 0 (s.pc + 4)).regs, pc := (s.read 1 + 0) &&& 0xfffffffe } : State) := by
  rw [rv_jalr]

/-- The filled-image branch offset is wrong if corrupted (`+16 → +20`): the decoder
    do not land on the `LI x10,3` arm. -/
theorem rv_bad_branch_decodes :
    fetchInst fetchA 0 ≠ some (.equality false false 10 11 20) := by
  rw [rv_dec_0]; decide

/-- A separate relocated call writes ra, unlike the CFG's non-linking jumps. -/
def rvCallImg := applyReloc .riscv_jal [] (wordBytes 0x13 ++ wordBytes 0x8067) 0 8

theorem rv_call_decodes :
    fetchInst (LeanNative.RV32Scalar.image 0 rvCallImg) 0 = some (.jal 1 8) ∧
    (LeanNative.RV32Leaf.run (LeanNative.RV32Scalar.image 0 rvCallImg) 2 (st 0 0 0)).map
      (fun s => (s.pc, s.read 1)) = some (4, 4) := by decide +kernel

theorem rv_bad_jal_reloc :
    applyReloc .riscv_jal [] (wordBytes 0x13 ++ wordBytes 0x8067) 0 4 ≠ rvCallImg := by decide

def rvBadBranchImg : List UInt8 :=
  rvBlocks 20 (applyReloc .riscv_branch [] [] 8 24) 8

def rvBadJalImg : List UInt8 :=
  rvBlocks 16 (applyReloc .riscv_branch [] [] 8 24) 4

theorem rv_bad_branch_dec_0 :
    fetchInst (LeanNative.RV32Scalar.image 0 rvBadBranchImg) 0 =
      some (.equality false false 10 11 20) := by decide +kernel

theorem rv_bad_branch_mutant_refuted :
    fetchInst (LeanNative.RV32Scalar.image 0 rvBadBranchImg) 0 =
      some (.equality false false 10 11 20) ∧
    fetchInst (LeanNative.RV32Scalar.image 0 rvBadBranchImg) 0 ≠
      fetchInst fetchA 0 := by
  refine ⟨rv_bad_branch_dec_0, ?_⟩
  rw [rv_bad_branch_dec_0, rv_dec_0]; decide

theorem rv_bad_jal_dec_20 :
    fetchInst (LeanNative.RV32Scalar.image 0 rvBadJalImg) 20 = some (.jal 0 4) := by
  decide +kernel

theorem rv_bad_jal_mutant_refuted :
    fetchInst (LeanNative.RV32Scalar.image 0 rvBadJalImg) 20 = some (.jal 0 4) ∧
    fetchInst (LeanNative.RV32Scalar.image 0 rvBadJalImg) 20 ≠ fetchInst fetchA 20 := by
  refine ⟨rv_bad_jal_dec_20, ?_⟩
  rw [rv_bad_jal_dec_20, rv_dec_20]; decide

def rvResult (img : List UInt8) (fuel : Nat) (x y ra : UInt32) :=
  (LeanNative.RV32Leaf.run (LeanNative.RV32Scalar.image 0 img) fuel (st x y ra)).map
    (fun s => (s.pc, s.read 10))

theorem rv_img_exec (x y ra : UInt32) :
    rvResult rvImg (if x = y then 5 else 4) x y ra =
      some (ra &&& 0xfffffffe, if x = y then 2 else 3) := by
  unfold rvResult
  by_cases h : x = y
  · subst y
    simp only [ite_true]
    rw [LeanNative.RV32Leaf.run_next (inst := .equality false false 10 11 16) (by exact rv_dec_0)]
    simp only [execute, rv_rd10, rv_rd11, decide_true]
    rw [LeanNative.RV32Leaf.run_next (inst := .immediate 12 0 2) (by exact rv_dec_4),
      LeanNative.RV32Leaf.run_next (inst := .equality false true 10 11 16) (by exact rv_dec_8),
      rv_beq_taken _ (by change decide (x = x) = true; simp),
      LeanNative.RV32Leaf.run_next (inst := .immediate 10 12 0) (by exact rv_dec_24),
      LeanNative.RV32Leaf.run_next (inst := .jalr 0 1 0) (by exact rv_dec_28)]
    change some ((ra + 0) &&& 0xfffffffe, (2 : UInt32)) = _
    simp
  · simp only [h, ite_false]
    rw [LeanNative.RV32Leaf.run_next (inst := .equality false false 10 11 16) (by exact rv_dec_0),
      rv_bne_taken _ _ _ h,
      LeanNative.RV32Leaf.run_next (inst := .immediate 10 0 3) (by exact rv_dec_16),
      LeanNative.RV32Leaf.run_next (inst := .jal 0 8) (by exact rv_dec_20), rv_jal_epilogue,
      LeanNative.RV32Leaf.run_next (inst := .jalr 0 1 0) (by exact rv_dec_28)]
    change some ((ra + 0) &&& 0xfffffffe, (3 : UInt32)) = _
    simp

theorem rv_inv_branch_exec_mutant_refuted :
    rvResult rvInvBranchImg 5 7 7 64 = some (64, 7) ∧
    rvResult rvInvBranchImg 5 7 7 64 ≠ rvResult rvImg 5 7 7 64 := by decide +kernel

theorem rv_bad_jal_exec_mutant_refuted :
    rvResult rvBadJalImg 5 7 8 64 = some (64, 0) ∧
    rvResult rvBadJalImg 5 7 8 64 ≠ rvResult rvImg 4 7 8 64 := by decide +kernel

/-! ## ARM64 A64 CFG diamond (`CMP` + relocated `B.cond` + `MOVZ` + `RET`) -/

/-- Entry `0`: `cmp x1, x2`; `4`: `b.eq +3` (`b.eq` at `4` targeting `16`);
    `8`: `movz x0, #3`; `12`: `ret`; `16`: `movz x0, #7`; `20`: `ret`. -/
def a64DiamondImg : List UInt8 :=
  wordBytes (encodeCmp 1 2)
  ++ applyReloc .aarch64_condbr19 [] [] 4 16
  ++ wordBytes (encodeMovz 0 3)
  ++ wordBytes encodeRet
  ++ wordBytes (encodeMovz 0 7)
  ++ wordBytes encodeRet

theorem a64_dec_0 : decodeA64At a64DiamondImg 0 = some (.cmp 1 2, 4) := by decide +kernel
theorem a64_dec_4 : decodeA64At a64DiamondImg 4 = some (.bCond 0 3, 8) := by decide +kernel
theorem a64_dec_8 : decodeA64At a64DiamondImg 8 = some (.movz 0 3, 12) := by decide +kernel
theorem a64_dec_12 : decodeA64At a64DiamondImg 12 = some (.ret, 16) := by decide +kernel
theorem a64_dec_16 : decodeA64At a64DiamondImg 16 = some (.movz 0 7, 20) := by decide +kernel
theorem a64_dec_20 : decodeA64At a64DiamondImg 20 = some (.ret, 24) := by decide +kernel

theorem a64_target_zero : a64Target 4 3 = some 16 := by decide
theorem a64_target_one : a64Target 4 1 = some 8 := by decide

theorem a64_leaf_boundaries :
    decodeA64 0xd2e00020 0 = some (.movz 0 (1 <<< 48), 4) ∧
    decodeA64 (encodeBCond 2 0 8) 0 = none ∧
    (runA64 (wordBytes (encodeMovz 30 0) ++ wordBytes encodeRet) 4
      (initA64 0 0 0 0)).map (fun f => f 0) = none := by decide +kernel

/-- The relocated `b.eq` diamond is direction-correct: equal arguments take the branch to
    `movz x0, #7`, unequal arguments fall through to `movz x0, #3`. -/
theorem a64_diamond_witness (x1 x2 : Nat) :
    (runA64 a64DiamondImg 8 (initA64 x1 x2 0 0)).map (fun f => f 0) =
      some (if x1 == x2 then 7 else 3) := by
  by_cases h : x1 = x2
  · subst h
    have hbeq : (x1 == x1) = true := by simp
    simp only [hbeq, ite_true]
    unfold runA64
    simp only [initA64, a64_dec_0]
    unfold runA64
    simp only [a64_dec_4, hbeq, ite_true]
    unfold runA64
    simp only [a64_target_zero]
    unfold runA64
    simp only [a64_dec_16]
    unfold runA64
    simp only [a64_dec_20]
    rfl
  · have hbeq : (x1 == x2) = false := by simp [h]
    simp only [hbeq, Bool.false_eq_true, ite_false]
    unfold runA64
    simp only [initA64, a64_dec_0]
    unfold runA64
    simp only [a64_dec_4, hbeq, Bool.false_eq_true, ite_false]
    unfold runA64
    simp only [a64_dec_8]
    unfold runA64
    simp only [a64_dec_12]
    rfl

/-! ## ARM64 A64 relocated direct call (`BL` + `RET`) -/

/-- `0`: `bl +2` (relocated to callee at `8`); `4`: caller continuation `ret`; `8`: `movz 0, #9`;
    `12`: `ret`. -/
def a64CallImg : List UInt8 :=
  applyReloc .aarch64_call26 [] [] 0 8 ++ wordBytes encodeRet
  ++ wordBytes (encodeMovz 0 9) ++ wordBytes encodeRet

theorem a64_call_dec_0 : decodeA64At a64CallImg 0 = some (.bl 2, 4) := by decide +kernel
theorem a64_call_dec_4 : decodeA64At a64CallImg 4 = some (.ret, 8) := by decide +kernel
theorem a64_call_dec_8 : decodeA64At a64CallImg 8 = some (.movz 0 9, 12) := by decide +kernel
theorem a64_call_dec_12 : decodeA64At a64CallImg 12 = some (.ret, 16) := by decide +kernel

theorem a64_call_target : a64Target 0 2 = some 8 := by decide

theorem a64_call_witness :
    (runA64 a64CallImg 3 (initA64 0 0 0 0 4)).map (fun f => (f 0, f 30)) = some (9, 4) := by
  decide +kernel

/-- Inverted-branch mutant: `b.eq` (`cond = 0`) flipped to `b.ne` (`cond = 1`), same target
    `16`.  Equal arguments now fall through to `movz x0, #3` instead of taking the branch. -/
def a64InvBranchImg : List UInt8 :=
  wordBytes (encodeCmp 1 2)
  ++ wordBytes (encodeBCond 1 4 16)
  ++ wordBytes (encodeMovz 0 3)
  ++ wordBytes encodeRet
  ++ wordBytes (encodeMovz 0 7)
  ++ wordBytes encodeRet

theorem a64_inv_branch_dec_4 :
    decodeA64At a64InvBranchImg 4 = some (.bCond 1 3, 8) := by decide +kernel

theorem a64_inv_branch_witness :
    (runA64 a64InvBranchImg 8 (initA64 5 5 0 0)).map (fun f => f 0) = some 3 := by
  decide +kernel

theorem a64_inv_branch_mutant_refuted :
    (runA64 a64InvBranchImg 8 (initA64 5 5 0 0)).map (fun f => f 0) ≠
      (runA64 a64DiamondImg 8 (initA64 5 5 0 0)).map (fun f => f 0) := by
  decide +kernel

/-! ## ARM64 A64 `CBZ`/`CBNZ` conditional CFG stepper -/

/-- `0`: `cbz x1, +4` (targets `16`); `4`: `cbnz x2, +3` (targets `16`); `8`: `movz 0, #3`;
    `12`: `ret`; `16`: `movz 0, #7`; `20`: `ret`.  The branch is taken when `x1 = 0` or
    `x2 ≠ 0`. -/
def a64CbzImg : List UInt8 :=
  wordBytes (encodeCbz 1 0 16) ++ wordBytes (encodeCbnz 2 4 16)
  ++ wordBytes (encodeMovz 0 3) ++ wordBytes encodeRet
  ++ wordBytes (encodeMovz 0 7) ++ wordBytes encodeRet

theorem a64_cbz_dec_0 : decodeA64At a64CbzImg 0 = some (.cbz 1 4, 4) := by decide +kernel
theorem a64_cbz_dec_4 : decodeA64At a64CbzImg 4 = some (.cbnz 2 3, 8) := by decide +kernel
theorem a64_cbz_dec_8 : decodeA64At a64CbzImg 8 = some (.movz 0 3, 12) := by decide +kernel
theorem a64_cbz_dec_12 : decodeA64At a64CbzImg 12 = some (.ret, 16) := by decide +kernel
theorem a64_cbz_dec_16 : decodeA64At a64CbzImg 16 = some (.movz 0 7, 20) := by decide +kernel
theorem a64_cbz_dec_20 : decodeA64At a64CbzImg 20 = some (.ret, 24) := by decide +kernel

theorem a64_cbz_target_zero : a64Target 0 4 = some 16 := by decide
theorem a64_cbnz_target_four : a64Target 4 3 = some 16 := by decide

theorem a64_cbz_cbnz_witness (x1 x2 : Nat) :
    (runA64 a64CbzImg 8 (initA64 x1 x2 0 0)).map (fun f => f 0) =
      some (if x1 == 0 ∨ x2 != 0 then 7 else 3) := by
  by_cases h1 : x1 = 0
  · have hb : (x1 == 0) = true := by simp [h1]
    simp only [hb, true_or, ite_true]
    unfold runA64
    simp only [initA64, a64_cbz_dec_0, hb, ite_true, a64_cbz_target_zero]
    unfold runA64
    simp only [a64_cbz_dec_16]
    unfold runA64
    simp only [a64_cbz_dec_20]
    rfl
  · have hb : (x1 == 0) = false := by simp [h1]
    by_cases h2 : x2 = 0
    · have hc : (x2 != 0) = false := by simp [h2]
      simp only [hb, hc, or_self, Bool.false_eq_true, ite_false]
      unfold runA64
      simp only [initA64, a64_cbz_dec_0, hb, Bool.false_eq_true, ite_false]
      unfold runA64
      simp only [a64_cbz_dec_4, hc, Bool.false_eq_true, ite_false]
      unfold runA64
      simp only [a64_cbz_dec_8]
      unfold runA64
      simp only [a64_cbz_dec_12]
      rfl
    · have hc : (x2 != 0) = true := by simp [h2]
      simp only [hb, hc, or_true, ite_true]
      unfold runA64
      simp only [initA64, a64_cbz_dec_0, hb, Bool.false_eq_true, ite_false]
      unfold runA64
      simp only [a64_cbz_dec_4, hc, ite_true, a64_cbnz_target_four]
      unfold runA64
      simp only [a64_cbz_dec_16]
      unfold runA64
      simp only [a64_cbz_dec_20]
      rfl

/-! ## ARM64 A64 negative mutant: bad branch displacement refuted -/

def a64BadBranchImg : List UInt8 :=
  wordBytes (encodeCmp 1 2)
  ++ wordBytes (encodeBCond 0 4 12)
  ++ wordBytes (encodeMovz 0 3)
  ++ wordBytes encodeRet
  ++ wordBytes (encodeMovz 0 7)
  ++ wordBytes encodeRet

theorem a64_bad_branch_witness :
    (runA64 a64BadBranchImg 8 (initA64 5 5 0 0)).map (fun f => f 0) = some 0 := by
  decide +kernel

theorem a64_bad_branch_mutant_refuted :
    (runA64 a64BadBranchImg 8 (initA64 5 5 0 0)).map (fun f => f 0) ≠
      (runA64 a64DiamondImg 8 (initA64 5 5 0 0)).map (fun f => f 0) := by
  decide +kernel

/-! ## ARM64 A64 negative mutant: bad `BL` relocation patch refuted -/

/-- The `BL` at `0` is patched to target offset `4` (the caller continuation `ret`) instead of
    the callee at `8`, so it returns to the continuation without running `movz 0, #9`. -/
def a64BadCallImg : List UInt8 :=
  applyReloc .aarch64_call26 [] [] 0 4 ++ wordBytes encodeRet
  ++ wordBytes (encodeMovz 0 9) ++ wordBytes encodeRet

theorem a64_bad_call_dec_0 : decodeA64At a64BadCallImg 0 = some (.bl 1, 4) := by decide +kernel
theorem a64_bad_call_dec_4 : decodeA64At a64BadCallImg 4 = some (.ret, 8) := by decide +kernel
theorem a64_bad_call_dec_8 : decodeA64At a64BadCallImg 8 = some (.movz 0 9, 12) := by decide +kernel

theorem a64_bad_call_witness :
    (runA64 a64BadCallImg 3 (initA64 0 0 0 0 4)).map (fun f => f 0) = some 0 := by
  decide +kernel

theorem a64_bad_call_mutant_refuted :
    (runA64 a64BadCallImg 3 (initA64 0 0 0 0 4)).map (fun f => f 0) ≠
      (runA64 a64CallImg 3 (initA64 0 0 0 0 4)).map (fun f => f 0) := by
  decide +kernel

/-! ## x86-64 relocated direct call + diamond branch witnesses -/

/-- `0`: `call rel32 +1` (relocated to `6`); `5`: `ret` (return landing pad); `6`: `mov rax, rdi`;
    `9`: `ret`. -/
def x86CallImg : List UInt8 :=
  applyReloc .x86_plt32 [0xE8] [0xC3, 0x48, 0x89, 0xF8, 0xC3] 0 6

theorem x86_call_dec_0 :
    decodeX86At x86CallImg 0 = some (X86Instr.callRel32 1, 5) := by decide +kernel
theorem x86_call_dec_5 :
    decodeX86At x86CallImg 5 = some (X86Instr.ret, 6) := by decide +kernel
theorem x86_call_dec_6 :
    decodeX86At x86CallImg 6 = some (X86Instr.movRM true .rax .rdi, 9) := by decide +kernel
theorem x86_call_dec_9 :
    decodeX86At x86CallImg 9 = some (X86Instr.ret, 10) := by decide +kernel

theorem x86_call_witness (x : BitVec 64) :
    execX86TwoArg64 x86CallImg 16 0 x 0#64 = some x := by
  have hres : resolveRelPc 5 (1 : Int32).toInt = some 6 := by decide
  unfold execX86TwoArg64
  show runFuel x86CallImg 16 (initState 0 x 0#64) = some x
  unfold runFuel
  simp only [initState, x86_call_dec_0, hres]
  rw [runFuel]
  simp only [x86_call_dec_6, stepInstr, branchTarget, write64, read64, setReg]
  rw [runFuel]
  simp only [x86_call_dec_9]
  rw [runFuel]
  simp only [x86_call_dec_5, read64]

/-- `0`: `cmp rdi, rsi`; `3`: `je +3` (targets `8`); `5`: `mov rax, rdi`; `8`: `ret`. -/
def x86BranchImg : List UInt8 :=
  [0x48, 0x39, 0xF7, 0x74, 0x03, 0x48, 0x89, 0xF8, 0xC3]

theorem x86_branch_dec_0 :
    decodeX86At x86BranchImg 0 = some (X86Instr.cmpRM true .rdi .rsi, 3) := by decide +kernel
theorem x86_branch_dec_3 :
    decodeX86At x86BranchImg 3 = some (X86Instr.jeRel8 3, 5) := by decide +kernel
theorem x86_branch_dec_5 :
    decodeX86At x86BranchImg 5 = some (X86Instr.movRM true .rax .rdi, 8) := by decide +kernel
theorem x86_branch_dec_8 :
    decodeX86At x86BranchImg 8 = some (X86Instr.ret, 9) := by decide +kernel

theorem x86_branch_witness (x y : BitVec 64) :
    execX86TwoArg64 x86BranchImg 16 0 x y = some (if x == y then 0#64 else x) := by
  have hres : resolveRelPc 5 (3 : Int8).toInt = some 8 := by decide
  unfold execX86TwoArg64
  show runFuel x86BranchImg 16 (initState 0 x y) = some (if x == y then 0#64 else x)
  unfold runFuel
  simp only [initState, x86_branch_dec_0, stepInstr, read64, branchTarget]
  rw [runFuel]
  simp only [x86_branch_dec_3, branchTarget, stepInstr]
  by_cases h : x == y
  · simp only [h, ite_true, hres]
    rw [runFuel]
    simp only [x86_branch_dec_8, read64]
  · simp only [h, Bool.false_eq_true, ite_false]
    rw [runFuel]
    simp only [x86_branch_dec_5, stepInstr, branchTarget, read64, write64, setReg]
    rw [runFuel]
    simp only [x86_branch_dec_8, read64]

/-! ## x86-64 negative mutants: bad branch displacement and bad relocation patch -/

/-- The `je rel8` displacement is patched from `+3` to `+1`; the equal-argument run then lands
    on the un-rexed `mov eax, edi` at offset `6`, so the return value differs (`x.truncate 32`). -/
def x86BadBranchImg : List UInt8 :=
  [0x48, 0x39, 0xF7, 0x74, 0x01, 0x48, 0x89, 0xF8, 0xC3]

theorem x86_bad_branch_dec_3 :
    decodeX86At x86BadBranchImg 3 = some (X86Instr.jeRel8 1, 5) := by decide +kernel
theorem x86_bad_branch_dec_6 :
    decodeX86At x86BadBranchImg 6 = some (X86Instr.movRM false .rax .rdi, 8) := by
  decide +kernel

theorem x86_bad_branch_witness :
    execX86TwoArg64 x86BadBranchImg 16 0 5#64 5#64 = some 5#64 := by
  decide +kernel

theorem x86_bad_branch_mutant_refuted :
    execX86TwoArg64 x86BadBranchImg 16 0 5#64 5#64 ≠
      execX86TwoArg64 x86BranchImg 16 0 5#64 5#64 := by
  decide +kernel

/-- The `call rel32` relocation is patched to target offset `8` (inside `mov rax, rdi`)
    instead of `6`, so execution lands on an invalid opcode stream and the argument is never
    copied into `rax`. -/
def x86BadCallImg : List UInt8 :=
  [0xE8] ++ relocField .x86_plt32 0 8 ++ [0xC3, 0x48, 0x89, 0xF8, 0xC3]

theorem x86_bad_call_witness :
    execX86TwoArg64 x86BadCallImg 16 0 5#64 0#64 = none := by
  decide +kernel

theorem x86_bad_call_mutant_refuted :
    execX86TwoArg64 x86BadCallImg 16 0 5#64 0#64 ≠
      execX86TwoArg64 x86CallImg 16 0 5#64 0#64 := by
  decide +kernel

/-- Inverted-branch mutant: `je` (`0x74`) flipped to `jne` (`0x75`), same target.  Equal
    arguments now fall through instead of taking the branch. -/
def x86InvBranchImg : List UInt8 :=
  [0x48, 0x39, 0xF7, 0x75, 0x03, 0x48, 0x89, 0xF8, 0xC3]

theorem x86_inv_branch_dec_3 :
    decodeX86At x86InvBranchImg 3 = some (X86Instr.jneRel8 3, 5) := by decide +kernel

theorem x86_inv_branch_witness :
    execX86TwoArg64 x86InvBranchImg 16 0 5#64 5#64 = some 5#64 := by
  decide +kernel

theorem x86_inv_branch_mutant_refuted :
    execX86TwoArg64 x86InvBranchImg 16 0 5#64 5#64 ≠
      execX86TwoArg64 x86BranchImg 16 0 5#64 5#64 := by
  decide +kernel

end LeanNative.Proofs.Continuity.MultiIsaCFGTV
