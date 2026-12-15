import LeanNative.Semantics.RV32SymStore

set_option autoImplicit false

namespace LeanNative.RV32Anf

open RV32Leaf RV32Memory

private theorem shamt_and_31 (shamt : Fin 32) : UInt32.ofNat shamt.val &&& 31 = UInt32.ofNat shamt.val := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
  have h1 : (UInt32.ofNat shamt.val).toBitVec.getLsbD i = Nat.testBit shamt.val i := by
    change (BitVec.ofNat 32 shamt.val).getLsbD i = _; rw [BitVec.getLsbD_ofNat]; simp [hi]
  by_cases h5 : i < 5
  · have h31 : (31 : UInt32).toBitVec.getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h31, Bool.and_true]
  · have hpow : 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)
    have hlt : shamt.val < 2 ^ i := Nat.lt_of_lt_of_le shamt.isLt hpow
    rw [h1, Nat.testBit_lt_two_pow hlt]; rfl

def stepInst (s : SymState) (inst : Inst) : Option SymState :=
  match inst with
  | .alu op dst src1 src2 =>
    match SymWord.evalOp? op (s.readReg src1) (s.readReg src2) with
    | some v => some { s with pc := s.pc + 4, regs := s.writeReg dst v }
    | none => none
  | .compact op dst src1 src2 =>
    match SymWord.evalOp? op (s.readReg src1) (s.readReg src2) with
    | some v => some { s with pc := s.pc + 2, regs := s.writeReg dst v }
    | none => none
  | .li dst imm => some { s with pc := s.pc + 2, regs := s.writeReg dst (.const imm) }
  | .auipc dst imm => some { s with pc := s.pc + 4, regs := s.writeReg dst (.const (s.pc + imm)) }
  | .jal dst offset => some { s with pc := s.pc + offset, regs := s.writeReg dst (.const (s.pc + 4)) }
  | .jalr dst src imm =>
    match s.readReg src with
    | .const v => some { s with pc := (v + imm) &&& 0xfffffffe, regs := s.writeReg dst (.const (s.pc + 4)) }
    | _ => none
  | .addi dst imm =>
    match SymWord.evalOp? .add (s.readReg dst) (.const imm) with
    | some v => some { s with pc := s.pc + 2, regs := s.writeReg dst v }
    | none => none
  | .immediate dst src imm =>
    match SymWord.evalOp? .add (s.readReg src) (.const imm) with
    | some v => some { s with pc := s.pc + 4, regs := s.writeReg dst v }
    | none => none
  | .srli dst src shamt =>
    match SymWord.evalOp? .srl (s.readReg src) (.const (UInt32.ofNat shamt.val)) with
    | some v => some { s with pc := s.pc + 4, regs := s.writeReg dst v }
    | none => none
  | .slli dst src shamt =>
    match SymWord.evalOp? .sll (s.readReg src) (.const (UInt32.ofNat shamt.val)) with
    | some v => some { s with pc := s.pc + 4, regs := s.writeReg dst v }
    | none => none
  | .cshift left dst shamt =>
    match SymWord.evalOp? (if left then .sll else .srl) (s.readReg dst) (.const (UInt32.ofNat shamt.val)) with
    | some v => some { s with pc := s.pc + 2, regs := s.writeReg dst v }
    | none => none
  | .aluImm op dst src imm =>
    match SymWord.evalOp? op (s.readReg src) (.const imm) with
    | some v => some { s with pc := s.pc + 4, regs := s.writeReg dst v }
    | none => none
  | .candi dst imm =>
    match SymWord.evalOp? .and (s.readReg dst) (.const imm) with
    | some v => some { s with pc := s.pc + 2, regs := s.writeReg dst v }
    | none => none
  | .jump offset => some { s with pc := s.pc + offset }
  | .equality compressed onEqual src1 src2 offset =>
    match s.readReg src1, s.readReg src2 with
    | .const a, .const b =>
      let taken := decide (a = b) == onEqual
      some { s with pc := s.pc + (if taken then offset else if compressed then 2 else 4) }
    | _, _ => none
  | .signedBranch onLess src1 src2 offset =>
    match s.readReg src1, s.readReg src2 with
    | .const a, .const b =>
      let taken := decide (a.toInt32 < b.toInt32) == onLess
      some { s with pc := s.pc + (if taken then offset else 4) }
    | _, _ => none
  | .branch onLess src1 src2 offset =>
    match s.readReg src1, s.readReg src2 with
    | .const a, .const b =>
      let taken := decide (a < b) == onLess
      some { s with pc := s.pc + (if taken then offset else 4) }
    | _, _ => none
  | .jr src =>
    match s.readReg src with
    | .const v => some { s with pc := v &&& 0xfffffffe }
    | _ => none

theorem stepInst_sound {lay : SymLayout} {env : Nat → Bool} {sav : Nat → UInt32}
    {s s' : SymState} {m : Machine} {inst : Inst}
    (hm : s.Matches lay env sav m) (h : stepInst s inst = some s') :
    s'.Matches lay env sav ⟨execute m.cpu inst, m.data⟩ := by
  have hpc := hm.pcEq
  cases inst with
  | alu op dst src1 src2 =>
    unfold stepInst at h; cases hv : SymWord.evalOp? op (s.readReg src1) (s.readReg src2) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h
      have hev := SymWord.eval_evalOp? env sav op hv
      simpa only [execute, hpc, hm.regsEq src1, hm.regsEq src2, ← hev] using hm.writeReg_matches dst v (s.pc + 4)
  | compact op dst src1 src2 =>
    unfold stepInst at h; cases hv : SymWord.evalOp? op (s.readReg src1) (s.readReg src2) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h
      have hev := SymWord.eval_evalOp? env sav op hv
      simpa only [execute, hpc, hm.regsEq src1, hm.regsEq src2, ← hev] using hm.writeReg_matches dst v (s.pc + 2)
  | li dst imm =>
    cases h; simpa only [execute, SymWord.eval, hpc] using hm.writeReg_matches dst (.const imm) (s.pc + 2)
  | auipc dst imm =>
    cases h; simpa only [execute, SymWord.eval, hpc] using hm.writeReg_matches dst (.const (s.pc + imm)) (s.pc + 4)
  | jal dst offset =>
    cases h; simpa only [execute, SymWord.eval, hpc] using hm.writeReg_matches dst (.const (s.pc + 4)) (s.pc + offset)
  | jalr dst src imm =>
    unfold stepInst at h; cases hr : s.readReg src <;> simp [hr] at h
    subst h; have hsr := hm.regsEq src; rw [hr] at hsr
    simpa only [execute, SymWord.eval, hpc, hsr] using hm.writeReg_matches dst (.const (s.pc + 4)) ((_ + imm) &&& 0xfffffffe)
  | addi dst imm =>
    unfold stepInst at h; cases hv : SymWord.evalOp? .add (s.readReg dst) (.const imm) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h
      have hev : v.eval env sav = (s.readReg dst).eval env sav + imm := SymWord.eval_evalOp? env sav .add hv
      simpa only [execute, hpc, hm.regsEq dst, ← hev] using hm.writeReg_matches dst v (s.pc + 2)
  | immediate dst src imm =>
    unfold stepInst at h; cases hv : SymWord.evalOp? .add (s.readReg src) (.const imm) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h
      have hev : v.eval env sav = (s.readReg src).eval env sav + imm := SymWord.eval_evalOp? env sav .add hv
      simpa only [execute, hpc, hm.regsEq src, ← hev] using hm.writeReg_matches dst v (s.pc + 4)
  | srli dst src shamt =>
    unfold stepInst at h; cases hv : SymWord.evalOp? .srl (s.readReg src) (.const (UInt32.ofNat shamt.val)) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h
      have hev := SymWord.eval_evalOp? env sav .srl hv
      rw [show (SymWord.const (UInt32.ofNat shamt.val)).eval env sav = UInt32.ofNat shamt.val from rfl,
          Op.eval, shamt_and_31] at hev
      simpa only [execute, hpc, hm.regsEq src, ← hev] using hm.writeReg_matches dst v (s.pc + 4)
  | slli dst src shamt =>
    unfold stepInst at h; cases hv : SymWord.evalOp? .sll (s.readReg src) (.const (UInt32.ofNat shamt.val)) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h
      have hev := SymWord.eval_evalOp? env sav .sll hv
      rw [show (SymWord.const (UInt32.ofNat shamt.val)).eval env sav = UInt32.ofNat shamt.val from rfl,
          Op.eval, shamt_and_31] at hev
      simpa only [execute, hpc, hm.regsEq src, ← hev] using hm.writeReg_matches dst v (s.pc + 4)
  | cshift left dst shamt =>
    unfold stepInst at h
    cases hv : SymWord.evalOp? (if left then .sll else .srl) (s.readReg dst) (.const (UInt32.ofNat shamt.val)) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h; cases left
      · have hev := SymWord.eval_evalOp? env sav .srl (by simpa using hv)
        rw [show (SymWord.const (UInt32.ofNat shamt.val)).eval env sav = UInt32.ofNat shamt.val from rfl,
            Op.eval, shamt_and_31] at hev
        simpa only [execute, Bool.false_eq_true, ite_false, hpc, hm.regsEq dst, ← hev] using
          hm.writeReg_matches dst v (s.pc + 2)
      · have hev := SymWord.eval_evalOp? env sav .sll (by simpa using hv)
        rw [show (SymWord.const (UInt32.ofNat shamt.val)).eval env sav = UInt32.ofNat shamt.val from rfl,
            Op.eval, shamt_and_31] at hev
        simpa only [execute, ite_true, hpc, hm.regsEq dst, ← hev] using
          hm.writeReg_matches dst v (s.pc + 2)
  | aluImm op dst src imm =>
    unfold stepInst at h; cases hv : SymWord.evalOp? op (s.readReg src) (.const imm) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h
      have hev : v.eval env sav = op.eval ((s.readReg src).eval env sav) imm := SymWord.eval_evalOp? env sav op hv
      simpa only [execute, hpc, hm.regsEq src, ← hev] using hm.writeReg_matches dst v (s.pc + 4)
  | candi dst imm =>
    unfold stepInst at h; cases hv : SymWord.evalOp? .and (s.readReg dst) (.const imm) with
    | none => simp [hv] at h
    | some v =>
      simp only [hv, Option.some.injEq] at h; subst h
      have hev : v.eval env sav = ((s.readReg dst).eval env sav) &&& imm := SymWord.eval_evalOp? env sav .and hv
      simpa only [execute, hpc, hm.regsEq dst, ← hev] using hm.writeReg_matches dst v (s.pc + 2)
  | jump offset =>
    cases h; exact ⟨hm.regsFull, hm.stackFull, hm.arenaFull, by simp [execute, hpc], hm.regsEq, hm.stackEq, hm.arenaEq⟩
  | equality compressed onEqual src1 src2 offset =>
    unfold stepInst at h; cases h1 : s.readReg src1 <;> cases h2 : s.readReg src2 <;> simp [h1, h2] at h
    subst h; have r1 := hm.regsEq src1; have r2 := hm.regsEq src2; rw [h1] at r1; rw [h2] at r2
    exact ⟨hm.regsFull, hm.stackFull, hm.arenaFull, by simp [execute, hpc, r1, r2, SymWord.eval],
      hm.regsEq, hm.stackEq, hm.arenaEq⟩
  | signedBranch onLess src1 src2 offset =>
    unfold stepInst at h; cases h1 : s.readReg src1 <;> cases h2 : s.readReg src2 <;> simp [h1, h2] at h
    subst h; have r1 := hm.regsEq src1; have r2 := hm.regsEq src2; rw [h1] at r1; rw [h2] at r2
    exact ⟨hm.regsFull, hm.stackFull, hm.arenaFull, by simp [execute, hpc, r1, r2, SymWord.eval],
      hm.regsEq, hm.stackEq, hm.arenaEq⟩
  | branch onLess src1 src2 offset =>
    unfold stepInst at h; cases h1 : s.readReg src1 <;> cases h2 : s.readReg src2 <;> simp [h1, h2] at h
    subst h; have r1 := hm.regsEq src1; have r2 := hm.regsEq src2; rw [h1] at r1; rw [h2] at r2
    exact ⟨hm.regsFull, hm.stackFull, hm.arenaFull, by simp [execute, hpc, r1, r2, SymWord.eval],
      hm.regsEq, hm.stackEq, hm.arenaEq⟩
  | jr src =>
    unfold stepInst at h; cases h1 : s.readReg src <;> simp [h1] at h
    subst h; have r1 := hm.regsEq src; rw [h1] at r1
    exact ⟨hm.regsFull, hm.stackFull, hm.arenaFull, by simp [execute, r1, SymWord.eval],
      hm.regsEq, hm.stackEq, hm.arenaEq⟩

end LeanNative.RV32Anf
