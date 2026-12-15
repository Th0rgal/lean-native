import SignerStep

set_option autoImplicit false

namespace LeanNative.RV32Sail.SignerSail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem
open RV32Leaf RV32Scalar RV32Memory RV32Permissions

private theorem ofNat6_shamt (s : BitVec 6) (lt : s.toNat < 32) :
    BitVec.ofNat 6 (⟨s.toNat, lt⟩ : Fin 32).val = s := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide))

def checkBase32Inst (code : Fetch) (pc : UInt32) (sailInst : instruction) : Bool :=
  match sailInst with
  | .RTYPE (rs2, rs1, rd, op) =>
    match op with
    | .ADD => decide (fetchInst code pc = some (.alu .add (regOf rd) (regOf rs1) (regOf rs2)))
    | .SUB => decide (fetchInst code pc = some (.alu .sub (regOf rd) (regOf rs1) (regOf rs2)))
    | .SLTU => decide (fetchInst code pc = some (.alu .sltu (regOf rd) (regOf rs1) (regOf rs2)))
    | .XOR => decide (fetchInst code pc = some (.alu .xor (regOf rd) (regOf rs1) (regOf rs2)))
    | .OR => decide (fetchInst code pc = some (.alu .or (regOf rd) (regOf rs1) (regOf rs2)))
    | .AND => decide (fetchInst code pc = some (.alu .and (regOf rd) (regOf rs1) (regOf rs2)))
    | .SLL => decide (fetchInst code pc = some (.alu .sll (regOf rd) (regOf rs1) (regOf rs2)))
    | .SRL => decide (fetchInst code pc = some (.alu .srl (regOf rd) (regOf rs1) (regOf rs2)))
    | _ => false
  | .MUL (rs2, rs1, rd, mulOp) =>
    match mulOp with
    | { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } =>
      decide (fetchInst code pc = some (.alu .mul (regOf rd) (regOf rs1) (regOf rs2)))
    | { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned } =>
      decide (fetchInst code pc = some (.alu .mulhu (regOf rd) (regOf rs1) (regOf rs2)))
    | _ => false
  | .ITYPE (imm, rs1, rd, op) =>
    match op with
    | .ADDI => decide (fetchInst code pc = some (.immediate (regOf rd) (regOf rs1) (immWord imm)))
    | .SLTIU => decide (fetchInst code pc = some (.aluImm .sltu (regOf rd) (regOf rs1) (immWord imm)))
    | .ANDI => decide (fetchInst code pc = some (.aluImm .and (regOf rd) (regOf rs1) (immWord imm)))
    | .ORI => decide (fetchInst code pc = some (.aluImm .or (regOf rd) (regOf rs1) (immWord imm)))
    | .XORI => decide (fetchInst code pc = some (.aluImm .xor (regOf rd) (regOf rs1) (immWord imm)))
    | _ => false
  | .SHIFTIOP (shamt, rs1, rd, op) =>
    if h : shamt.toNat < 32 then
      match op with
      | .SLLI => decide (fetchInst code pc = some (.slli (regOf rd) (regOf rs1) ⟨shamt.toNat, h⟩))
      | .SRLI => decide (fetchInst code pc = some (.srli (regOf rd) (regOf rs1) ⟨shamt.toNat, h⟩))
      | _ => false
    else false
  | .UTYPE (imm, rd, op) =>
    match op with
    | .LUI => decide (fetchInst code pc = some (.immediate (regOf rd) 0 (upperWord imm)))
    | .AUIPC => decide (fetchInst code pc = some (.auipc (regOf rd) (upperWord imm)))
  | .BTYPE (imm, rs2, rs1, op) =>
    decide (imm.toNat % 2 = 0 ∧ fetchInst code pc = some (btypeInst false op (regOf rs1) (regOf rs2) (btypeOffset imm)))
  | .JAL (imm, rd) =>
    decide (imm.toNat % 2 = 0 ∧ fetchInst code pc = some (.jal (regOf rd) (jalOffset imm)))
  | .JALR (imm, rs1, rd) =>
    decide (fetchInst code pc = some (.jalr (regOf rd) (regOf rs1) (immWord imm)))
  | .LOAD (imm, rs1, rd, uns, w) =>
    if uns && decide (w = 1) then
      decide (fetchInst code pc = none ∧ storeAt code pc = none ∧ stackAt code pc = none ∧
        loadAt code pc = some ⟨regOf rs1, regOf rd, immWord imm⟩)
    else if !uns && decide (w = 4) then
      decide (fetchInst code pc = none ∧ storeAt code pc = none ∧ stackAt code pc = none ∧
        loadAt code pc = none ∧ wordAt code pc = some ⟨false, regOf rs1, regOf rd, immWord imm⟩)
    else false
  | .STORE (imm, rs2, rs1, w) =>
    if decide (w = 1) then
      decide (fetchInst code pc = none ∧ storeAt code pc = some ⟨regOf rs1, regOf rs2, immWord imm⟩)
    else if decide (w = 4) then
      decide (fetchInst code pc = none ∧ storeAt code pc = none ∧ stackAt code pc = none ∧
        loadAt code pc = none ∧ wordAt code pc = some ⟨true, regOf rs1, regOf rs2, immWord imm⟩)
    else false
  | _ => false

theorem checkBase32Inst_sound {code : Fetch} {pc : UInt32} {sailInst : instruction}
    (ok : checkBase32Inst code pc sailInst = true) :
    (∃ inst, fetchInst code pc = some inst ∧ MapsBase inst sailInst) ∨ MapsMemBase code pc sailInst := by
  cases sailInst with
  | RTYPE args =>
    rcases args with ⟨rs2, rs1, rd, op⟩
    cases op with
    | ADD => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.alu .add⟩
    | SUB => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.alu .sub⟩
    | SLTU => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.alu .sltu⟩
    | XOR => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.alu .xor⟩
    | OR => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.alu .or⟩
    | AND => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.alu .and⟩
    | SLL => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.alu .sll⟩
    | SRL => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.alu .srl⟩
    | _ => simp [checkBase32Inst] at ok
  | MUL args =>
    rcases args with ⟨rs2, rs1, rd, ⟨part, s1, s2⟩⟩
    cases part <;> cases s1 <;> cases s2 <;> simp [checkBase32Inst] at ok
    · exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.mul .mulhu⟩
    · exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.mul .mul⟩
  | ITYPE args =>
    rcases args with ⟨imm, rs1, rd, op⟩
    cases op with
    | ADDI => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1]; exact MapsBase.imm .addi⟩
    | SLTIU => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1]; exact MapsBase.imm .sltiu⟩
    | ANDI => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1]; exact MapsBase.imm .andi⟩
    | ORI => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1]; exact MapsBase.imm .ori⟩
    | XORI => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1]; exact MapsBase.imm .xori⟩
    | _ => simp [checkBase32Inst] at ok
  | SHIFTIOP args =>
    rcases args with ⟨shamt, rs1, rd, op⟩
    simp only [checkBase32Inst] at ok
    split at ok
    · rename_i lt
      cases op with
      | SLLI =>
        rw [decide_eq_true_eq] at ok
        have hm := MapsBase.slli (dst := regOf rd) (src := regOf rs1) (shamt := ⟨shamt.toNat, lt⟩)
        rw [index_regOf, index_regOf, ofNat6_shamt shamt lt] at hm
        exact .inl ⟨_, ok, hm⟩
      | SRLI =>
        rw [decide_eq_true_eq] at ok
        have hm := MapsBase.srli (dst := regOf rd) (src := regOf rs1) (shamt := ⟨shamt.toNat, lt⟩)
        rw [index_regOf, index_regOf, ofNat6_shamt shamt lt] at hm
        exact .inl ⟨_, ok, hm⟩
      | _ => cases ok
    · cases ok
  | UTYPE args =>
    rcases args with ⟨imm, rd, op⟩
    cases op with
    | LUI => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd]; exact MapsBase.upper .lui⟩
    | AUIPC => rw [checkBase32Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd]; exact MapsBase.upper .auipc⟩
  | BTYPE args =>
    rcases args with ⟨imm, rs2, rs1, op⟩
    rw [checkBase32Inst, decide_eq_true_eq] at ok
    exact .inl ⟨_, ok.2, by rw [← index_regOf rs1, ← index_regOf rs2]; exact MapsBase.btype ok.1⟩
  | JAL args =>
    rcases args with ⟨imm, rd⟩
    rw [checkBase32Inst, decide_eq_true_eq] at ok
    exact .inl ⟨_, ok.2, by rw [← index_regOf rd]; exact MapsBase.jal ok.1⟩
  | JALR args =>
    rcases args with ⟨imm, rs1, rd⟩
    rw [checkBase32Inst, decide_eq_true_eq] at ok
    exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs1]; exact MapsBase.jalr⟩
  | LOAD args =>
    rcases args with ⟨imm, rs1, rd, uns, w⟩
    unfold checkBase32Inst at ok
    cases uns with
    | true =>
      cases h1 : decide (w = 1) with
      | false => simp [h1] at ok
      | true =>
        have hw := of_decide_eq_true h1; subst hw
        simp only [Bool.true_and, ↓reduceIte, decide_eq_true_eq] at ok
        refine .inr ?_; rw [← index_regOf rd, ← index_regOf rs1]; exact MapsMemBase.lbu ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
    | false =>
      cases h4 : decide (w = 4) with
      | false => simp [h4] at ok
      | true =>
        have hw := of_decide_eq_true h4; subst hw
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, decide_eq_true_eq] at ok
        refine .inr ?_; rw [← index_regOf rd, ← index_regOf rs1]; exact MapsMemBase.lw ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
  | STORE args =>
    rcases args with ⟨imm, rs2, rs1, w⟩
    unfold checkBase32Inst at ok
    cases h1 : decide (w = 1) with
    | true =>
      have hw := of_decide_eq_true h1; subst hw
      simp only [↓reduceIte, decide_eq_true_eq] at ok
      refine .inr ?_; rw [← index_regOf rs2, ← index_regOf rs1]; exact MapsMemBase.sb ok.1 ok.2
    | false =>
      cases h4 : decide (w = 4) with
      | false => simp [h1, h4] at ok
      | true =>
        have hw := of_decide_eq_true h4; subst hw
        simp only [h1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at ok
        refine .inr ?_; rw [← index_regOf rs2, ← index_regOf rs1]; exact MapsMemBase.sw ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
  | _ => simp [checkBase32Inst] at ok

def checkRvc16Inst (code : Fetch) (pc : UInt32) (cInst : instruction) : Bool :=
  match cInst with
  | .C_ADDI (imm, rd) =>
    decide (fetchInst code pc = some (.addi (regOf rd) (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 12) imm)))))
  | .C_LI (imm, rd) =>
    decide (fetchInst code pc = some (.li (regOf rd) (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 12) imm)))))
  | .C_ADDI16SP imm =>
    decide (fetchInst code pc = some (.addi 2 (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 12) (imm +++ 0x0#4))))))
  | .C_LUI (imm, rd) =>
    decide (fetchInst code pc = some (.li (regOf rd) (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 20) imm +++ 0x000#12)))))
  | .C_SRLI (shamt, rsd) =>
    if h : shamt.toNat < 32 then decide (fetchInst code pc = some (.cshift false (Bare.creg rsd) ⟨shamt.toNat, h⟩)) else false
  | .C_SLLI (shamt, rsd) =>
    if h : shamt.toNat < 32 then decide (fetchInst code pc = some (.cshift true (regOf rsd) ⟨shamt.toNat, h⟩)) else false
  | .C_ANDI (imm, rsd) =>
    decide (fetchInst code pc = some (.candi (Bare.creg rsd) (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 12) imm)))))
  | .C_SUB (rsd, rs2) => decide (fetchInst code pc = some (.compact .sub (Bare.creg rsd) (Bare.creg rsd) (Bare.creg rs2)))
  | .C_XOR (rsd, rs2) => decide (fetchInst code pc = some (.compact .xor (Bare.creg rsd) (Bare.creg rsd) (Bare.creg rs2)))
  | .C_OR (rsd, rs2) => decide (fetchInst code pc = some (.compact .or (Bare.creg rsd) (Bare.creg rsd) (Bare.creg rs2)))
  | .C_AND (rsd, rs2) => decide (fetchInst code pc = some (.compact .and (Bare.creg rsd) (Bare.creg rsd) (Bare.creg rs2)))
  | .C_MV (rd, rs2) => decide (fetchInst code pc = some (.compact .add (regOf rd) 0 (regOf rs2)))
  | .C_ADD (rsd, rs2) => decide (fetchInst code pc = some (.compact .add (regOf rsd) (regOf rsd) (regOf rs2)))
  | .C_JR rs1 => decide (fetchInst code pc = some (.jr (regOf rs1)))
  | .C_J imm =>
    decide (fetchInst code pc = some (.jump (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 21) (imm +++ 0#1))))))
  | .C_BEQZ (imm, rs) =>
    decide (fetchInst code pc = some (.equality true true (Bare.creg rs) 0
      (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 13) (imm +++ 0#1))))))
  | .C_BNEZ (imm, rs) =>
    decide (fetchInst code pc = some (.equality true false (Bare.creg rs) 0
      (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 13) (imm +++ 0#1))))))
  | .C_LWSP (uimm, rd) =>
    decide (fetchInst code pc = none ∧ storeAt code pc = none ∧
      stackAt code pc = some ⟨false, regOf rd, immWord (zero_extend (m := 12) (uimm +++ 0b00#2))⟩)
  | .C_SWSP (uimm, rs2) =>
    decide (fetchInst code pc = none ∧ storeAt code pc = none ∧
      stackAt code pc = some ⟨true, regOf rs2, immWord (zero_extend (m := 12) (uimm +++ 0b00#2))⟩)
  | .C_LW (uimm, rs1, rd) =>
    decide (fetchInst code pc = none ∧ storeAt code pc = none ∧ stackAt code pc = none ∧
      loadAt code pc = none ∧ wordAt code pc = none ∧
      compactAt code pc = some ⟨Bare.creg rs1, Bare.creg rd, immWord (zero_extend (m := 12) (uimm +++ 0b00#2))⟩)
  | _ => false

theorem checkRvc16Inst_sound {code : Fetch} {pc : UInt32} {cInst : instruction}
    (ok : checkRvc16Inst code pc cInst = true) :
    (∃ inst, fetchInst code pc = some inst ∧ Bare.MapsRvc inst cInst) ∨ MapsStackRvc code pc cInst := by
  cases cInst with
  | C_ADDI args => rcases args with ⟨imm, rd⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd]; exact Bare.MapsRvc.addi⟩
  | C_LI args => rcases args with ⟨imm, rd⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd]; exact Bare.MapsRvc.li⟩
  | C_ADDI16SP imm => rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.addi16sp⟩
  | C_LUI args => rcases args with ⟨imm, rd⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd]; exact Bare.MapsRvc.lui⟩
  | C_SRLI args =>
    rcases args with ⟨shamt, rsd⟩; simp only [checkRvc16Inst] at ok; split at ok
    · rename_i lt; rw [decide_eq_true_eq] at ok
      have hm := Bare.MapsRvc.srli (dst := rsd) (shamt := ⟨shamt.toNat, lt⟩)
      rw [ofNat6_shamt shamt lt] at hm; exact .inl ⟨_, ok, hm⟩
    · cases ok
  | C_SLLI args =>
    rcases args with ⟨shamt, rsd⟩; simp only [checkRvc16Inst] at ok; split at ok
    · rename_i lt; rw [decide_eq_true_eq] at ok
      have hm := Bare.MapsRvc.slli (dst := regOf rsd) (shamt := ⟨shamt.toNat, lt⟩)
      rw [index_regOf, ofNat6_shamt shamt lt] at hm; exact .inl ⟨_, ok, hm⟩
    · cases ok
  | C_ANDI args => rcases args with ⟨imm, rsd⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.candi⟩
  | C_SUB args => rcases args with ⟨rsd, rs2⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.sub⟩
  | C_XOR args => rcases args with ⟨rsd, rs2⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.xor⟩
  | C_OR args => rcases args with ⟨rsd, rs2⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.or⟩
  | C_AND args => rcases args with ⟨rsd, rs2⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.and⟩
  | C_MV args => rcases args with ⟨rd, rs2⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rd, ← index_regOf rs2]; exact Bare.MapsRvc.mv⟩
  | C_ADD args => rcases args with ⟨rsd, rs2⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rsd, ← index_regOf rs2]; exact Bare.MapsRvc.add⟩
  | C_JR rs1 => rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, by rw [← index_regOf rs1]; exact Bare.MapsRvc.jr⟩
  | C_J imm => rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.j⟩
  | C_BEQZ args => rcases args with ⟨imm, rs⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.beqz⟩
  | C_BNEZ args => rcases args with ⟨imm, rs⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inl ⟨_, ok, Bare.MapsRvc.bnez⟩
  | C_LWSP args => rcases args with ⟨uimm, rd⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inr (by rw [← index_regOf rd]; exact MapsStackRvc.lwsp ok.1 ok.2.1 ok.2.2)
  | C_SWSP args => rcases args with ⟨uimm, rs2⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inr (by rw [← index_regOf rs2]; exact MapsStackRvc.swsp ok.1 ok.2.1 ok.2.2)
  | C_LW args => rcases args with ⟨uimm, rs1, rd⟩; rw [checkRvc16Inst, decide_eq_true_eq] at ok; exact .inr (MapsStackRvc.clw ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2)
  | _ => simp [checkRvc16Inst] at ok

noncomputable def checkAt (napot : BitVec 32) (code : Fetch) (pc : UInt32) : Bool :=
  match code pc, code (pc + 1) with
  | some b0, some b1 =>
    let half := b1.toBitVec ++ b0.toBitVec
    if decide (pc.toNat % 2 = 0 ∧ StrictPmp.lower napot ≤ pc.toNat) then
      if Scheduler.base half true then
        match code (pc + 2), code (pc + 3) with
        | some b2, some b3 =>
          let word := b3.toBitVec ++ b2.toBitVec ++ half
          if decide (pc.toNat + 4 ≤ StrictPmp.upper napot) then
            match sailDecode32 word with
            | some inst => checkBase32Inst code pc inst
            | none => false
          else false
        | _, _ => false
      else
        let padOk := if decide (pc.toNat % 4 = 0) then
            decide (pc.toNat + 4 ≤ StrictPmp.upper napot) && (code (pc + 2)).isSome && (code (pc + 3)).isSome
          else true
        if decide (pc.toNat + 2 ≤ StrictPmp.upper napot) && padOk then
          match sailDecode16 half with
          | some cInst => checkRvc16Inst code pc cInst
          | none => false
        else false
    else false
  | _, _ => false

theorem checkAt_sound {napot : BitVec 32} {code : Fetch} {pc : UInt32}
    (ok : checkAt napot code pc = true) : CoveredAt napot code pc := by
  unfold checkAt at ok
  cases h0 : code pc <;> rw [h0] at ok; · cases ok
  rename_i b0; cases h1 : code (pc + 1) <;> rw [h1] at ok; · cases ok
  rename_i b1; dsimp only at ok
  cases hPre : decide (pc.toNat % 2 = 0 ∧ StrictPmp.lower napot ≤ pc.toNat) <;> rw [hPre] at ok; · cases ok
  simp only [↓reduceIte] at ok; have ⟨hEven, hLo⟩ := of_decide_eq_true hPre
  cases hTag : Scheduler.base (b1.toBitVec ++ b0.toBitVec) true <;> rw [hTag] at ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at ok
    cases hHi : decide (pc.toNat + 2 ≤ StrictPmp.upper napot) <;> rw [hHi] at ok; · simp at ok
    simp only [Bool.true_and] at ok
    cases hPad : (if decide (pc.toNat % 4 = 0) = true then
        decide (pc.toNat + 4 ≤ StrictPmp.upper napot) && (code (pc + 2)).isSome && (code (pc + 3)).isSome
        else true) <;> rw [hPad] at ok; · simp at ok
    simp only [↓reduceIte] at ok
    cases hDec : sailDecode16 (b1.toBitVec ++ b0.toBitVec) <;> rw [hDec] at ok; · cases ok
    rename_i cInst
    have hWide : pc.toNat % 4 = 0 → pc.toNat + 4 ≤ StrictPmp.upper napot ∧
        ∃ b2 b3 : UInt8, code (pc + 2) = some b2 ∧ code (pc + 3) = some b3 := by
      intro h4; rw [decide_eq_true h4] at hPad
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hPad
      cases hc2 : code (pc + 2) <;> rw [hc2] at hPad; · cases hPad.1.2
      cases hc3 : code (pc + 3) <;> rw [hc3] at hPad; · cases hPad.2
      exact ⟨hPad.1.1, _, _, rfl, rfl⟩
    exact .inr ⟨hEven, hLo, of_decide_eq_true hHi, b0, b1, ⟨h0, h1, trivial⟩, hWide, hTag,
      cInst, checkRvc16Inst_sound ok, decodeCompressed_tail _ cInst (pureOpt_eq_some hDec)⟩
  · simp only [↓reduceIte] at ok
    cases h2 : code (pc + 2) <;> rw [h2] at ok; · cases ok
    rename_i b2; cases h3 : code (pc + 3) <;> rw [h3] at ok; · cases ok
    rename_i b3; dsimp only at ok
    cases hHi : decide (pc.toNat + 4 ≤ StrictPmp.upper napot) <;> rw [hHi] at ok; · cases ok
    simp only [↓reduceIte] at ok
    cases hDec : sailDecode32 (b3.toBitVec ++ b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec)) <;> rw [hDec] at ok; · cases ok
    rename_i sInst
    have hLoad : Loaded code pc [b0, b1, b2, b3] := by
      simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd]; exact ⟨h0, h1, h2, h3, trivial⟩
    have hSail := decodePrefix37_tail _ sInst (pureOpt_eq_some hDec)
    have hWord : b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec =
        b3.toBitVec ++ b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec) :=
      BitVec.append_assoc (x₁ := b3.toBitVec ++ b2.toBitVec) (x₂ := b1.toBitVec) (x₃ := b0.toBitVec)
    exact .inl ⟨hEven, hLo, of_decide_eq_true hHi, b0, b1, b2, b3, hLoad, hTag,
      sInst, checkBase32Inst_sound ok, fun tail => by rw [hWord]; exact hSail tail⟩

end LeanNative.RV32Sail.SignerSail
